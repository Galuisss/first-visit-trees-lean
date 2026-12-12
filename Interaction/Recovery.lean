import Interaction.Dialogue

namespace Interaction

variable {n q : Nat} {P Q : Test} {l : List Nat}

def Code.nodes : Code → Nat
  | .idx _ | .use => 1
  | .bind _ a => a.nodes + 1
  | .ap a b => a.nodes + b.nodes + 1

def mass (i : Board) (l : List Nat) := (l.map fun q => (i q).nodes).sum

def rest (l : List Nat) (q : Nat) := l.filter (· != q)

theorem mem_rest {r} : r ∈ rest l q ↔ r ∈ l ∧ r ≠ q := by simp [rest]

theorem Support.child (s : Support P l) (n q : Nat) (a : Answer) :
    Support (Interaction.child P n q a) (a.fresh n ++ rest l q) := by
  intro i j d
  apply s
  intro r hr
  by_cases e : r = q
  · subst r
    simp only [refineAt,put,ite_true]
    cases a <;> simp [Answer.build]
    · exact d n (by simp [Answer.fresh])
    · exact ⟨d n (by simp [Answer.fresh]), d (n+1) (by simp [Answer.fresh])⟩
  · simp only [refineAt,put,ite_eq_right e]
    exact d r (List.mem_append_right _ (mem_rest.mpr ⟨hr,e⟩))

theorem mass_drop (i : Board) (a : q ∈ l) :
    mass i (rest l q) + (i q).nodes ≤ mass i l := by
  induction l with
  | nil => cases a
  | cons r l ih =>
    by_cases e : r = q
    · subst r
      have sub : mass i (rest l q) ≤ mass i l := by
        clear a ih
        induction l with
        | nil => exact Nat.le_refl _
        | cons r l ih =>
          by_cases e : r = q
          all_goals simp [rest,mass,e] at ih ⊢ <;> omega
      simp [mass,rest] at sub ⊢
      omega
    · have h := ih ((List.mem_cons.mp a).resolve_left (Ne.symm e))
      simp [mass,rest,e] at h ⊢
      omega

theorem answer (n : Nat) (i : Board) (c : Code) :
    ∃ a : Answer, ∃ j : Board, (∀ r, r < n → i r = j r) ∧
      a.build n j = c ∧ mass j (a.fresh n) + 1 = c.nodes := by
  cases c with
  | use => exact ⟨.use,i,fun _ _ => rfl,rfl,rfl⟩
  | idx k => exact ⟨.idx k,i,fun _ _ => rfl,rfl,rfl⟩
  | bind x b =>
    refine ⟨.bind x,put i n b,fun r hr => (ite_eq_right (Nat.ne_of_lt hr)).symm,?_,?_⟩
    all_goals simp [Answer.build,Answer.fresh,put,mass,Code.nodes]
  | ap u v =>
    refine ⟨.ap,put (put i n u) (n+1) v,?_,?_,?_⟩
    · intro r hr
      simp [put,Nat.ne_of_lt hr,show r ≠ n+1 by omega]
    all_goals simp [Answer.build,Answer.fresh,put,mass,Code.nodes]

theorem recover {P Q : Test} {n : Nat} {l : List Nat} (e : tree P n = tree Q n) (p : Support P l) (s : Support Q l)
    (b : ∀ r ∈ l, r < n) (i : Board) : P i ↔ Q i := by
  have root : label P = label Q := Option.some.inj (congrFun e [])
  cases h : label P with
  | leaf bit => exact (label_leaf p h i).trans (label_leaf s (root.symm.trans h) i).symm
  | ask q =>
    have mem := p.contains (label_ask h)
    obtain ⟨a,j,hj,ha,hc⟩ := answer n i (i q)
    have agree : ∀ r ∈ l, i r = refineAt n q a j r := by
      intro r hr
      by_cases eq : r = q
      · subst r; simp [refineAt,put,ha]
      · simp [refineAt,put,eq,hj r (b r hr)]
    have bound : ∀ r ∈ a.fresh n ++ rest l q, r < n+2 := by
      intro r hr
      rcases List.mem_append.mp hr with x|x
      · cases a <;> simp [Answer.fresh] at x <;> omega
      · exact Nat.lt_trans (b _ (mem_rest.mp x).1) (by omega)
    have same : mass j (rest l q) = mass i (rest l q) := by
      unfold mass
      congr 1
      apply List.map_congr_left
      intro r hr
      rw [hj r (b _ (mem_rest.mp hr).1)]
    exact (p i _ agree).trans ((recover (child_eq e a h (root.symm.trans h))
        (p.child n q a) (s.child n q a) bound j).trans (s i _ agree).symm)
termination_by mass i l
decreasing_by
  have sum : mass j (a.fresh n ++ rest l q) = mass j (a.fresh n) + mass j (rest l q) := by
    simp [mass]
  have drop := mass_drop i mem
  omega

theorem full_abstraction (m : Mode) (M N : T) :
    EquivAt m.obs M N ↔ dialogue m M = dialogue m N := by
  rw [many_iff]
  constructor
  · intro h
    have e : run m M = run m N := funext fun i => propext (h (i 0))
    unfold dialogue
    rw [e]
  · intro e c
    have support (t : T) : Support (run m t) [0] := by
      intro i j a
      unfold run
      rw [a 0 (by simp)]
    exact recover e (support M) (support N) (by simp) (fun _ => c)

/-- The term at every finite prefix, including branches that use the same
    response in different environments, is a symbolic family. -/
def Panel (n : Nat) (F : Family) :=
  ∀ θ : Board → Board, (∀ q, q < n → ∀ σ M, Form (fun i => (θ i q).read M σ)) →
    Form (fun i => F (θ i))

theorem Panel.form {F} (h : Panel n F) : Form F := by
  apply h id
  intro q _ σ M
  apply Form.port (q := q)
  intro i c _ hi
  simp [hi]

theorem Panel.answer {F} (h : Panel n F) (q : Nat) (a : Answer) :
    Panel (n+2) (fun i => F (refineAt n q a i)) := by
  intro θ k
  apply h (fun i => refineAt n q a (θ i))
  intro r b σ M
  by_cases eq : r = q
  · subst r
    simp only [refineAt,put,ite_true]
    cases a with
    | use => exact .const _
    | idx => exact .var _
    | bind x => exact .lam (k n (by omega) (enter x σ) M)
    | ap => exact .app (k n (by omega) σ M) (k (n+1) (by omega) σ M)
  · simp only [refineAt,put,ite_eq_right eq]
    exact k r (by omega) σ M

theorem start (M : T) : Panel 1 (fun i => (i 0).read M id) :=
  fun _ h => h 0 (by decide) id M

end Interaction
