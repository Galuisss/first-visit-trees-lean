import Interaction.Consequences

namespace Interaction
open T

/-- An ordinary context uses the same binding names in the hole and in
    the fixed subterms. Free names of each fixed subterm start at zero. -/
def Context.named (M : T) (ρ : Nat → Nat) : Context → T
  | .hole => M.ren ρ
  | .bind x C => lam (C.named M (enter x ρ))
  | .left C a => C.named M ρ ⬝ a.ren ρ
  | .right a C => a.ren ρ ⬝ C.named M ρ

def Context.indices (ρ : Nat → Nat) : Context → Context
  | .hole => .hole
  | .bind x C => .bind x (C.indices (enter x ρ))
  | .left C a => .left (C.indices ρ) (a.ren ρ)
  | .right a C => .right (a.ren ρ) (C.indices ρ)

theorem Context.indices_eq (C : Context) (M ρ) :
    (C.indices ρ).fill M ρ = C.named M ρ := by
  induction C generalizing ρ <;> simp_all [named,indices,fill]

def Context.catches (x : Nat) : Context → Prop
  | .hole => False
  | .bind y C => x = y ∨ C.catches x
  | .left C _ | .right _ C => C.catches x

def Context.bound : Context → Nat
  | .hole => 0
  | .bind _ C => C.bound
  | .left C a | .right a C => max C.bound (width a)

/-- Reserve a name τ i for each ambient index. Inner binders must
    preserve these names, including those of shadowed outer binders. -/
structure Reserve (C : Context) (n k : Nat) (τ : Nat → Nat) : Prop where
  room : n ≤ k
  lt : ∀ i, τ i < k
  free : ∀ i, τ i < n → ¬ C.catches (τ i)

def Implements (C D : Context) (n d : Nat) (τ : Nat → Nat) :=
  ∀ (M : T) (σ ρ : Nat → Nat) (s : Nat → T), M.Scoped n →
    (∀ x, x < n → ¬ C.catches x → s (ρ x) = .var (σ x)) →
    (∀ i, i < d → s (ρ (τ i)) = .var i) →
    (D.named M ρ).sub s = C.fill M σ

theorem rename_var (t : T) (f : Nat → Nat) : t.sub (fun i => .var (f i)) = t.ren f := by
  simpa using (t.sub_ren f T.var).symm

theorem fixed_read {a : T} {d : Nat} {τ ρ : Nat → Nat} {s : Nat → T} (h : width a ≤ d)
    (g : ∀ i, i < d → s (ρ (τ i)) = .var i) : ((a.ren τ).ren ρ).sub s = a := by
  rw [ren_ren,sub_ren]
  exact ((scope_width h).sub_congr (r := T.var) g).trans (sub_id _)

def addName (y : Nat) (τ : Nat → Nat) : Nat → Nat
  | 0 => y
  | j+1 => τ j

theorem Context.implement (C : Context) {n k d τ} (b : C.bound ≤ d) (a : Reserve C n k τ) :
    ∃ D, Implements C D n d τ := by
  classical
  induction C generalizing k d τ with
  | hole =>
    refine ⟨.hole,?_⟩
    intro M σ ρ s h g _
    rw [named,fill,sub_ren,← rename_var]
    exact h.sub_congr (fun i hi => g i hi (by simp [catches]))
  | left C t ih =>
    obtain ⟨D,x⟩ := ih (Nat.le_trans (Nat.le_max_left _ _) b) ⟨a.room,a.lt,a.free⟩
    refine ⟨.left D (t.ren τ),?_⟩
    intro M σ ρ s h g z
    rw [named,sub_app,fill,x M σ ρ s h g z,fixed_read (Nat.le_trans (Nat.le_max_right _ _) b) z]
  | right t C ih =>
    obtain ⟨D,x⟩ := ih (Nat.le_trans (Nat.le_max_left _ _) b) ⟨a.room,a.lt,a.free⟩
    refine ⟨.right (t.ren τ) D,?_⟩
    intro M σ ρ s h g z
    rw [named,sub_app,fill,x M σ ρ s h g z,fixed_read (Nat.le_trans (Nat.le_max_right _ _) b) z]
  | bind x C ih =>
    let y := if x < n ∧ ¬ C.catches x then x else k
    have le := a.room
    have disjoint (i) : τ i ≠ y := by
      have lt := a.lt i
      unfold y
      split
      · rename_i hx
        intro e
        exact a.free i (e ▸ hx.1) (Or.inl e)
      · omega
    have next : Reserve C n (k+1) (addName y τ) := by
      constructor
      · omega
      · intro i
        cases i with
        | zero => simp only [addName,y]; split <;> omega
        | succ i => exact Nat.lt_succ_of_lt (a.lt i)
      · intro i
        cases i with
        | zero =>
          simp only [addName,y]
          split
          · rename_i hx; exact fun _ => hx.2
          · omega
        | succ i => exact fun z g => a.free i z (Or.inr g)
    obtain ⟨D,u⟩ := ih (d := d+1) (Nat.le_succ_of_le b) next
    refine ⟨.bind y D,?_⟩
    intro M σ ρ s h g z
    rw [named,sub_lam,fill]
    apply congrArg T.lam
    apply u M (enter x σ) (enter y ρ) (up s) h
    · intro i hi free
      by_cases e : i = x
      · subst i
        simp [enter,y,hi,free]
      · have ne : i ≠ y := by unfold y; split <;> omega
        have eq := g i hi (fun v => v.elim e free)
        simp [enter,e,ne,eq]
    · intro i hi
      cases i with
      | zero => simp [addName,enter]
      | succ i => simp [addName,enter,disjoint i,z i (Nat.lt_of_succ_lt_succ hi)]

def Context.abstractNames (C : Context) : Nat → Context
  | 0 => C
  | n+1 => .bind n (C.abstractNames n)

theorem Context.abstract_eq (C : Context) (n M ρ) :
    (C.abstractNames n).named M ρ = pad n (C.named M (capture n ρ)) := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih => exact congrArg T.lam (ih (enter n ρ))

theorem Context.supply_named (C : Context) (l : List T) (M) :
    (C.supply l).named M id = spine (C.named M id) l := by
  induction l generalizing C with
  | nil => rfl
  | cons t l ih =>
    rw [supply,ih,named,ren_id,spine]

theorem realize (C : Context) (n : Nat) :
    ∃ E : Context, ∀ M, T.Scoped n M → Hs (E.named M id) (C.fill M id) := by
  let d := C.bound
  let k := n+d
  let τ := fun i => n + min i d
  have a : Reserve C n (k+1) τ := by
    unfold τ k
    constructor
    · omega
    · intro i; omega
    · intro i; omega
  obtain ⟨D,h⟩ := C.implement (Nat.le_refl d) a
  let s := fun i => T.var (if i < n then i else if i < k then i-n else i-k)
  refine ⟨(D.abstractNames k).supply (args k s),?_⟩
  intro M u
  rw [Context.supply_named,Context.abstract_eq]
  apply (supply_head _ _ s (by
    right
    intro i hi
    have le : n ≤ i := Nat.le_trans (Nat.le_add_right n d) hi
    simp [s,Nat.not_lt.mpr hi,Nat.not_lt.mpr le])).trans
  have eq := h M id (capture k id) s u (by
    intro x hx _
    have lt : x < k := by unfold k; omega
    simp [s,capture_eq,hx,lt]) (by
    intro i hi
    have eq : τ i = n+i := by simp [τ,Nat.min_eq_left (Nat.le_of_lt hi)]
    have lt : n+i < k := by unfold k; omega
    simp [eq,s,capture_eq,lt,Nat.not_lt.mpr (Nat.le_add_right n i)])
  rw [eq]
  exact .refl

def NamedBelow (P : T → Prop) (M N : T) :=
  ∀ C : Context, P (C.named M id) → P (C.named N id)

def NamedEquiv (P : T → Prop) (M N : T) :=
  ∀ C : Context, P (C.named M id) ↔ P (C.named N id)

variable {P : T → Prop} {M N : T}

theorem named_order (stable : ∀ {t u}, Hs t u → (P t ↔ P u)) :
    NamedBelow P M N ↔ Below P M N := by
  constructor
  · intro h C
    obtain ⟨E,d⟩ := realize C (max (width M) (width N))
    exact fun a => (stable (d N (scope_width (Nat.le_max_right _ _)))).mp
      (h E ((stable (d M (scope_width (Nat.le_max_left _ _)))).mpr a))
  · intro h C
    simpa only [Context.indices_eq] using h (C.indices id)

theorem named_equiv (m : Mode) : NamedEquiv m.obs M N ↔ EquivAt m.obs M N := by
  have h (A B) := named_order (M := A) (N := B) (P := m.obs) m.run
  constructor
  · intro a C
    exact ⟨(h M N).mp (fun E => (a E).mp) C,(h N M).mp (fun E => (a E).mpr) C⟩
  · intro a C
    exact ⟨(h M N).mpr (fun E => (a E).mp) C,(h N M).mpr (fun E => (a E).mpr) C⟩

theorem main (m : Mode) (M N : T) :
    NamedEquiv m.obs M N ↔ response m M = response m N :=
  (named_equiv m).trans (tlca18 m M N)

theorem named_normal {t} (d : Normal t) :
    NamedBelow (fun p => p ≋ t) M N ↔ Below (fun p => Red p t) M N := by
  simp only [NamedBelow,d.target]
  exact named_order (P := fun p => Red p t)
    (fun e => ⟨d.after e.red,fun h => e.red.trans h⟩)

theorem named_stack {A} (a : Hereditary A) :
    (∀ t, A t → NamedBelow (fun p => p ≋ t) M N) ↔ StackOrder A M N := by
  rw [← stack_iff a]
  exact ⟨fun h t d => (named_normal (a.normal d)).mp (h t d),
    fun h t d => (named_normal (a.normal d)).mpr (h t d)⟩

theorem named_identity :
    NamedBelow (fun p => p ≋ ident) M N ↔ StackOrder IdTargets M N :=
  (named_normal (.lam (.var 0))).trans identity_stack

end Interaction
