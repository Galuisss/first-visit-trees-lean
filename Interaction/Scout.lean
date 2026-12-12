import Interaction.Recovery

namespace Interaction
open T

def beastBody := lam (lam (.var 1 ⬝ .var 1))
def beast := beastBody ⬝ beastBody

theorem beast_closed : beast.Closed := by simp [beast,beastBody,Closed,Scoped]
theorem loop_closed : loop.Closed := Mode.probes .head |>.1
theorem unfold_beast : H beast (lam beast) := by
  have h : H beast ((lam (.var 1 ⬝ .var 1)).inst beastBody) := .root
  have c : beastBody.Closed := beast_closed.left
  simpa [inst,c.ren,beast] using h

theorem beast_stack (l : List T) : Hs (spine beast l) beast := by
  induction l with
  | nil => exact .refl
  | cons a l ih =>
    have e : H (lam beast ⬝ a) beast := by
      simpa only [beast_closed.inst] using (H.root (b := beast) (u := a))
    exact .step ((H.left unfold_beast).spine l) (.step (e.spine l) ih)

theorem beast_infinite : ¬ HA beast := by
  rintro ⟨t,e,h⟩
  induction h with
  | base d => exact d.noLam (CanLam.forward e ⟨_,unfold_beast.red⟩)
  | lam d ih =>
    obtain ⟨_,k,g⟩ := e.head_lam
    cases k with
    | step d r =>
      cases d.det unfold_beast
      have same : ∀ {p q}, Hs (lam p) (lam q) → p = q := by
        intro p q x
        cases x with
        | refl => rfl
        | step a => cases a
      cases same r
      exact ih g

theorem loop_stack (l : List T) : Active AnyArg (spine loop l) := by
  suffices ∀ p, Active AnyArg p → Active AnyArg (spine p l) from this _ (.root loop_root)
  induction l with
  | nil => exact fun _ a => a
  | cons _ _ ih => exact fun _ a => ih _ (.app a trivial)

theorem Active.noWeak {p X} (h : Active X p) : ¬ Weak p := by
  rintro ⟨_,e,a | ⟨_,rfl⟩⟩
  · have d : Active AnyArg p := by
      clear e a
      induction h with
      | root r => exact .root r
      | app _ _ ih => exact .app ih trivial
    exact (d.preserve (fun _ _ => trivial) e).notNeutral a
  · exact h.noLam ⟨_,e⟩

def blank : Board := fun _ => quoteTerm loop
def flag (q : Nat) : Board := put blank q (quoteTerm beast)
def Scout (P : Test) (q : Nat) := ¬ (P blank ↔ P (flag q))

variable {f : Family} {q : Nat}

theorem Visit.scout (h : Visit f q) (r : Nat) :
    (Weak (f (flag r)) ↔ r = q) ∧ ¬ Weak (f blank) := by
  obtain ⟨l,e⟩ := h.stack
  have low (i : Board) (hi : i q = quoteTerm loop) : ¬ Weak (f i) :=
    fun a => (loop_stack _).noWeak ((weak_red (e i _ loop_closed hi).red).mp a)
  refine ⟨⟨fun a => Classical.byContradiction fun ne =>
    low _ (ite_eq_right (Ne.symm ne)) a,?_⟩,low _ rfl⟩
  rintro rfl
  have d := e (flag r) beast beast_closed (ite_eq_left rfl)
  exact ⟨_,(Hs.red (d.trans (beast_stack _))).trans unfold_beast.red,.inr ⟨_,rfl⟩⟩

theorem Deep.scout (h : Deep f q) (r : Nat) :
    (HA (f (flag r)) ↔ r ≠ q) ∧ HA (f blank) := by
  induction h with
  | @visit f q v =>
    obtain ⟨l,e⟩ := v.stack
    have low (i : Board) (hi : i q = quoteTerm loop) : HA (f i) :=
      ⟨_,(e i _ loop_closed hi).red,.base (loop_stack _)⟩
    refine ⟨⟨?_,fun ne => low _ (ite_eq_right (Ne.symm ne))⟩,low _ rfl⟩
    rintro a rfl
    have d := e (flag r) beast beast_closed (ite_eq_left rfl)
    exact beast_infinite ((ha_red (Hs.red (d.trans (beast_stack _)))).mp a)
  | openLam k _ ih =>
    simpa only [ha_red (k _).red,ha_lam] using ih

theorem scout_weak (d : Form f) :
    Scout (fun i => Weak (f i)) q ↔ Visit f q := by
  constructor
  · intro a
    rcases (first_visit d).1 with h|⟨r,v⟩
    · exact (a ⟨h _ _,h _ _⟩).elim
    have e := v.scout q
    have eq : q = r := e.1.mp (Classical.byContradiction fun hn =>
      a ⟨fun x => (e.2 x).elim,fun x => (hn x).elim⟩)
    exact eq.symm ▸ v
  · intro v e
    exact (v.scout q).2 (e.mpr ((v.scout q).1.mpr rfl))

theorem scout_head (d : Form f) :
    Scout (fun i => HA (f i)) q ↔ Deep f q := by
  constructor
  · intro a
    rcases (first_visit d).2.2.2 with h|⟨r,v⟩
    · exact (a ⟨h _ _,h _ _⟩).elim
    have e := v.scout q
    have eq : q = r := Classical.byContradiction fun ne =>
      a ⟨fun _ => e.1.mpr ne,fun _ => e.2⟩
    exact eq.symm ▸ v
  · intro v e
    exact (v.scout q).1.mp (e.mp (v.scout q).2) rfl

open Classical
noncomputable section

def Floors (f : Family) (L : List Family) :=
  ∀ i, Floor (f i) (L.map (fun a => a i))

def tailLabel (X : T → Prop) (f : Family) : Label :=
  if e : ∃ L, Floors f L then
    label (fun i => ∀ a ∈ choose e, Reaches X (a i))
  else .leaf False

theorem fixed_label {P : Test} (h : Fixed P) (i) : label P = .leaf (P i) := by
  have no : ¬ ∃ q, Matters P q := fun ⟨_,m⟩ => m.changes h
  have none : ¬ ∃ q, Drives P q := fun ⟨_,m⟩ => no ⟨_,m.matters⟩
  rw [label,dite_eq_right none,dite_eq_right no]
  exact congrArg Label.leaf (propext ⟨h _ _,h _ _⟩)

theorem tail_correct (X : T → Prop) (d : Form f) (h : Silent f) :
    tailLabel X f = label (fun i => SA X (f i)) := by
  unfold tailLabel
  split
  · rename_i e
    congr 1
    funext i
    have k := (choose_spec e i).test (X := X)
    simp at k
    exact propext k.symm
  · rename_i e
    have no (i) : ¬ SA X (f i) := by
      intro a
      obtain ⟨L,_,v,_⟩ := d.passive h a
      exact e ⟨L,v⟩
    rw [fixed_label (fun i _ a => (no i a).elim) blank]
    simp [no]

def screen : Mode → T → Prop
  | .head => HA
  | _ => Weak

def finish (f : Family) : Mode → Label
  | .active X => tailLabel X f
  | m => .leaf (m.obs (f blank))

def scan (n : Nat) (m : Mode) (f : Family) : Label :=
  if h : ∃ q, q < n ∧ Scout (fun i => screen m (f i)) q then .ask (choose h)
  else finish f m

def Bound (n : Nat) (f : Family) := ∀ i j : Board, (∀ r, r < n → i r = j r) → f i = f j

theorem scan_correct {n} (m : Mode) (d : Form f) (b : Bound n f) :
    scan n m f = label (fun i => m.obs (f i)) := by
  unfold scan
  split
  · rename_i h
    have v := (choose_spec h).2
    cases m with
    | head => exact ((scout_head d).mp v).label_eq.symm
    | _ => exact ((scout_weak d).mp v).label_eq _ |>.symm
  · rename_i h
    have none (q) : ¬ Scout (fun i => screen m (f i)) q := by
      intro s
      by_cases e : q < n
      · exact h ⟨_,e,s⟩
      · apply s
        have he : f blank = f (flag q) := b _ _ (fun r hr =>
          (ite_eq_right (show r ≠ q by omega)).symm)
        simp [he]
    cases m with
    | head =>
      have k : ∀ q, ¬ Deep f q := fun q v => none q ((scout_head d).mpr v)
      exact (fixed_label (P := fun i => HA (f i)) (fun _ j a => d.head k a j) blank).symm
    | strong =>
      have k : Silent f := fun q v => none q ((scout_weak d).mpr v)
      exact (fixed_label (P := fun i => SA AnyArg (f i)) (fun _ j a => d.strong k a j) blank).symm
    | active X =>
      exact tail_correct X d (fun q v => none q ((scout_weak d).mpr v))
    | weak =>
      have k : Silent f := fun q v => none q ((scout_weak d).mpr v)
      exact (fixed_label (P := fun i => Weak (f i)) (fun _ j a => d.weak k a j) blank).symm
    | top =>
      have k : Silent f := fun q v => none q ((scout_weak d).mpr v)
      exact (fixed_label (P := fun i => Top (f i)) (fun _ j a => d.top k a j) blank).symm

def readTree (m : Mode) (n : Nat) (f : Family) : List Answer → Option Label
  | [] => some (scan n m f)
  | a :: w => match scan n m f with
    | .leaf _ => none
    | .ask q => readTree m (n+2) (fun i => f (refineAt n q a i)) w

theorem read_correct {n} (m : Mode) (d : Panel n f) (b : Bound n f) :
    readTree m n f = tree (fun i => m.obs (f i)) n := by
  funext w
  induction w generalizing n f with
  | nil => exact congrArg some (scan_correct m d.form b)
  | cons a w ih =>
    rw [readTree,tree,scan_correct m d.form b]
    cases label (fun i => m.obs (f i)) with
    | leaf => rfl
    | ask q =>
      apply ih (d.answer q a)
      intro i j e
      apply b
      intro r hr
      have x : a.build n i = a.build n j := by
        cases a <;> simp [Answer.build,e n (by omega),e (n+1) (by omega)]
      simp [refineAt,put,x,e r (by omega)]

def response (m : Mode) (M : T) := readTree m 1 (fun i => (i 0).read M id)

theorem response_eq (m : Mode) (M : T) : response m M = dialogue m M :=
  read_correct m (start M) (fun i j e => by simp [e 0 (by decide)])

theorem tlca18 (m : Mode) (M N : T) :
    EquivAt m.obs M N ↔ response m M = response m N := by
  rw [response_eq,response_eq,full_abstraction]

end
end Interaction
