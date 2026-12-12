import Interaction.Residual

namespace Interaction
noncomputable section
open Classical

abbrev Test := Board → Prop

def Matters (P : Test) (q : Nat) :=
  ∃ i j, (∀ r, r ≠ q → i r = j r) ∧ P i ∧ ¬ P j

def put (i : Board) (q : Nat) (a : Code) : Board := fun r => if r = q then a else i r

variable {P Q : Test} {q r n : Nat} {l : List Nat}

theorem Drives.unique (h : Drives P q) (g : Drives P r) : q = r := by
  apply byContradiction; intro ne
  obtain ⟨a,x⟩ := h.1
  obtain ⟨b,y⟩ := g.2
  exact y (put (fun _ => b) q a) (ite_eq_right (Ne.symm ne)) (x _ (ite_eq_left rfl))

theorem Drives.matters (h : Drives P q) : Matters P q := by
  obtain ⟨⟨a,x⟩,⟨b,y⟩⟩ := h
  exact ⟨put (fun _ => b) q a,fun _ => b,fun _ ne => ite_eq_right ne,x _ (ite_eq_left rfl),y _ rfl⟩

theorem Matters.changes (h : Matters P q) : ¬ Fixed P := by
  obtain ⟨_,_,_,x,y⟩ := h
  exact fun e => y (e _ _ x)

def Support (P : Test) (l : List Nat) := ∀ i j : Board, (∀ r ∈ l, i r = j r) → (P i ↔ P j)

theorem Support.contains (h : Support P l) (a : Matters P q) : q ∈ l := by
  obtain ⟨i,j,d,x,y⟩ := a
  apply byContradiction; intro ne
  exact y ((h i j (fun r hr => d r (by rintro rfl; contradiction))).mp x)

theorem Support.change (h : Support P l) (a : ¬ Fixed P) : ∃ q, Matters P q := by
  apply byContradiction; intro none
  apply a
  intro i j x
  suffices aux : ∀ s : List Nat, ∀ u, P u → ∃ v, P v ∧ ∀ r ∈ s, v r = j r by
    obtain ⟨v,y,z⟩ := aux l i x
    exact (h v j z).mp y
  intro s
  induction s with
  | nil => exact fun u y => ⟨u,y,by simp⟩
  | cons q s ih =>
    intro u hu
    obtain ⟨v,y,z⟩ := ih u hu
    refine ⟨put v q (j q),?_,?_⟩
    · apply byContradiction; intro hn
      exact none ⟨q,v,_,fun r ne => (ite_eq_right ne).symm,y,hn⟩
    · intro r hr
      by_cases e : r = q
      · subst r; exact ite_eq_left rfl
      · exact (ite_eq_right e).trans (z _ ((List.mem_cons.mp hr).resolve_left e))

inductive Label
  | leaf (bit : Prop)
  | ask (slot : Nat)

def least (R : Nat → Prop) (h : ∃ q, R q) : Nat :=
  choose (show ∃ q, R q ∧ ∀ r, r < q → ¬ R r from by
    obtain ⟨q,hq⟩ := h
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_cases earlier : ∃ r, r < q ∧ R r
      · obtain ⟨r,b,g⟩ := earlier
        exact ih r b g
      · exact ⟨q,hq,fun r b g => earlier ⟨r,b,g⟩⟩)

theorem least_spec {R : Nat → Prop} (h : ∃ q, R q) :
    R (least R h) ∧ ∀ r, r < least R h → ¬ R r := by
  unfold least
  exact choose_spec (p := fun q => R q ∧ ∀ r, r < q → ¬ R r) _

def label (P : Test) : Label :=
  if h : ∃ q, Drives P q then .ask (choose h)
  else if a : ∃ q, Matters P q then .ask (least _ a)
  else .leaf (P fun _ => .use)

theorem Drives.label_eq (h : Drives P q) : label P = .ask q := by
  have k : ∃ r, Drives P r := ⟨_,h⟩
  rw [label,dite_eq_left k,(choose_spec k).unique h]

theorem Visit.label_eq {f} (h : Visit f q) (m : Mode) :
    label (fun i => m.obs (f i)) = .ask q := (h.drives m).label_eq

theorem Deep.label_eq {f} (h : Deep f q) :
    label (fun i => HA (f i)) = .ask q := h.drives.label_eq

theorem label_ask (e : label P = .ask q) : Matters P q := by
  unfold label at e
  split at e
  · rename_i h; cases e; exact (choose_spec h).matters
  · split at e
    · rename_i h; cases e; exact (least_spec h).1
    · cases e

theorem label_leaf {b} (s : Support P l) (e : label P = .leaf b) (i) : P i ↔ b := by
  unfold label at e
  split at e
  · cases e
  split at e
  · cases e
  · rename_i h
    cases e
    have a : Fixed P := byContradiction fun k => h (s.change k)
    exact ⟨a _ _,a _ _⟩

inductive Answer
  | use
  | idx (j : Nat)
  | bind (x : Nat)
  | ap

def Answer.build (n : Nat) (i : Board) : Answer → Code
  | .use => .use
  | .idx j => .idx j
  | .bind x => .bind x (i n)
  | .ap => .ap (i n) (i (n+1))

def Answer.fresh (n : Nat) : Answer → List Nat
  | .use | .idx _ => []
  | .bind _ => [n]
  | .ap => [n,n+1]

def refineAt (n q : Nat) (a : Answer) (i : Board) := put i q (a.build n i)
def child (P : Test) (n q : Nat) (a : Answer) : Test := fun i => P (refineAt n q a i)

/-- Finite addresses. Two fresh numbers are reserved per answer. -/
def tree (P : Test) (n : Nat) : List Answer → Option Label
  | [] => some (label P)
  | a :: w => match label P with
    | .leaf _ => none
    | .ask q => tree (child P n q a) (n+2) w

def run (m : Mode) (M : T) (i : Board) := m.obs ((i 0).read M id)
def dialogue (m : Mode) (M : T) := tree (run m M) 1

theorem child_eq (e : tree P n = tree Q n) (a : Answer) (h : label P = .ask q)
    (g : label Q = .ask q) : tree (child P n q a) (n+2) = tree (child Q n q a) (n+2) := by
  funext w
  simpa only [tree,h,g] using congrFun e (a :: w)

end
end Interaction
