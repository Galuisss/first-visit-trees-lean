import Interaction.Basic

namespace Interaction

namespace Steps
variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
variable {a b c : α}

theorem single (h : R a b) : Steps R a b := .step h .refl

theorem trans (h : Steps R a b) (g : Steps R b c) : Steps R a c := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

theorem snoc (h : Steps R a b) (g : R b c) : Steps R a c := h.trans (.single g)

theorem map (h : Steps R a b) (f : α → β)
    (hf : ∀ {u v}, R u v → S (f u) (f v)) : Steps S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact .step (hf e) ih

theorem bind {S : α → α → Prop} (h : Steps R a b) (hf : ∀ {u v}, R u v → Steps S u v) : Steps S a b := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact (hf e).trans ih

theorem lift (h : Steps R a b) (f : α → β)
    (hf : ∀ {u v}, R u v → Steps S (f u) (f v)) : Steps S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact (hf e).trans ih
end Steps

@[simp] theorem upRen_zero (f : Nat → Nat) : upRen f 0 = 0 := rfl
@[simp] theorem upRen_succ (f : Nat → Nat) (i : Nat) : upRen f (i+1) = f i + 1 := rfl
@[simp] theorem ext_zero (u : T) (s : Nat → T) : ext u s 0 = u := rfl
@[simp] theorem ext_succ (u : T) (s : Nat → T) (i : Nat) : ext u s (i+1) = s i := rfl
@[simp] theorem up_zero (s : Nat → T) : up s 0 = .var 0 := rfl
@[simp] theorem up_succ (s : Nat → T) (i : Nat) : up s (i+1) = (s i).ren Nat.succ := rfl

namespace T
@[simp] theorem ren_var (i : Nat) (f : Nat → Nat) : (var i).ren f = .var (f i) := rfl
@[simp] theorem ren_lam (b : T) (f : Nat → Nat) : (lam b).ren f = .lam (b.ren (upRen f)) := rfl
@[simp] theorem ren_app (t u : T) (f : Nat → Nat) : (t ⬝ u).ren f = t.ren f ⬝ u.ren f := rfl
@[simp] theorem sub_var (i : Nat) (s : Nat → T) : (var i).sub s = s i := rfl
@[simp] theorem sub_lam (b : T) (s : Nat → T) : (lam b).sub s = .lam (b.sub (up s)) := rfl
@[simp] theorem sub_app (t u : T) (s : Nat → T) : (t ⬝ u).sub s = t.sub s ⬝ u.sub s := rfl
@[simp] theorem ren_id (t : T) : t.ren id = t := by
  induction t with
  | var => rfl
  | lam b ih =>
    have h : upRen id = id := by funext i; cases i <;> rfl
    rw [ren_lam, h, ih]
  | app p q hp hq => rw [ren_app, hp, hq]
@[simp] theorem sub_id (t : T) : t.sub var = t := by
  induction t with
  | var => rfl
  | lam b ih =>
    have h : up var = var := by funext i; cases i <;> rfl
    rw [sub_lam, h, ih]
  | app p q hp hq => rw [sub_app, hp, hq]

theorem ren_ren (t : T) (f g : Nat → Nat) :
    (t.ren f).ren g = t.ren (fun i => g (f i)) := by
  induction t generalizing f g with
  | var => rfl
  | lam b ih =>
    rw [ren_lam, ren_lam, ren_lam, ih]
    have h : (fun i => upRen g (upRen f i)) = upRen (fun i => g (f i)) := by
      funext i
      cases i <;> rfl
    rw [h]
  | app p q hp hq => simp only [ren_app, hp, hq]

theorem sub_ren (t : T) (f : Nat → Nat) (s : Nat → T) :
    (t.ren f).sub s = t.sub (fun i => s (f i)) := by
  induction t generalizing f s with
  | var => rfl
  | lam b ih =>
    rw [ren_lam, sub_lam, sub_lam, ih]
    have h : (fun i => up s (upRen f i)) = up (fun i => s (f i)) := by
      funext i
      cases i <;> rfl
    rw [h]
  | app p q hp hq => simp only [ren_app, sub_app, hp, hq]

theorem ren_sub (t : T) (s : Nat → T) (f : Nat → Nat) :
    (t.sub s).ren f = t.sub (fun i => (s i).ren f) := by
  induction t generalizing s f with
  | var => rfl
  | lam b ih =>
    rw [sub_lam, ren_lam, sub_lam, ih]
    have h : (fun i => (up s i).ren (upRen f)) = up (fun i => (s i).ren f) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp only [up_succ, ren_ren, upRen_succ]
    rw [h]
  | app p q hp hq => simp only [sub_app, ren_app, hp, hq]

theorem sub_sub (t : T) (s r : Nat → T) :
    (t.sub s).sub r = t.sub (fun i => (s i).sub r) := by
  induction t generalizing s r with
  | var => rfl
  | lam b ih =>
    rw [sub_lam, sub_lam, sub_lam, ih]
    have h : (fun i => (up s i).sub (up r)) = up (fun i => (s i).sub r) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp only [up_succ, sub_ren, ren_sub]
    rw [h]
  | app p q hp hq => simp only [sub_app, hp, hq]

theorem ren_inst (b u : T) (f : Nat → Nat) :
    (b.inst u).ren f = (b.ren (upRen f)).inst (u.ren f) := by
  unfold inst
  rw [ren_sub, sub_ren]
  congr 1
  funext i
  cases i <;> rfl

theorem sub_inst (b u : T) (s : Nat → T) :
    (b.inst u).sub s = (b.sub (up s)).inst (u.sub s) := by
  unfold inst
  rw [sub_sub, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [ext_succ, sub_var, up_succ, sub_ren]
    exact (sub_id _).symm

@[simp] theorem inst_ren_succ (t u : T) : (t.ren Nat.succ).inst u = t := by
  unfold inst
  rw [sub_ren]
  exact sub_id _

variable {m n : Nat} {t u : T}

theorem Scoped.mono (h : t.Scoped n) (e : n ≤ m) : t.Scoped m := by
  induction t generalizing n m with
  | var i => exact Nat.lt_of_lt_of_le h e
  | lam _ ih => exact ih h (Nat.succ_le_succ e)
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 e, ih₂ h.2 e⟩
theorem Closed.scoped (h : t.Closed) (n : Nat) : t.Scoped n := by
  exact Scoped.mono h (Nat.zero_le _)

theorem Scoped.ren (h : t.Scoped n) {f : Nat → Nat}
    (e : ∀ i, i < n → f i < m) : (t.ren f).Scoped m := by
  induction t generalizing n m f with
  | var i => exact e i h
  | lam _ ih =>
    apply ih h (f := upRen f) (m := m+1)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (e j (Nat.lt_of_succ_lt_succ hi))
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 e, ih₂ h.2 e⟩

theorem Scoped.sub (h : t.Scoped n) {s : Nat → T}
    (e : ∀ i, i < n → (s i).Scoped m) : (t.sub s).Scoped m := by
  induction t generalizing n m s with
  | var i => exact e i h
  | lam _ ih =>
    apply ih h (s := up s) (m := m+1)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j =>
      exact (e j (Nat.lt_of_succ_lt_succ hi)).ren (f := Nat.succ)
        (fun _ hj => Nat.succ_lt_succ hj)
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 e, ih₂ h.2 e⟩

theorem Scoped.inst (h : t.Scoped (n+1)) (e : u.Scoped n) :
    (t.inst u).Scoped n := by
  apply h.sub (s := ext u T.var)
  intro i hi
  cases i with
  | zero => exact e
  | succ j => exact Nat.lt_of_succ_lt_succ hi

theorem Scoped.sub_congr (h : t.Scoped n) {s r : Nat → T}
    (e : ∀ i, i < n → s i = r i) : t.sub s = t.sub r := by
  induction t generalizing n s r with
  | var i => exact e i h
  | lam _ ih =>
    rw [sub_lam, sub_lam]
    congr 1
    apply ih (n := n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ j => rw [up_succ, up_succ, e j (Nat.lt_of_succ_lt_succ hi)]
  | app _ _ ih₁ ih₂ => rw [sub_app, sub_app, ih₁ h.1 e, ih₂ h.2 e]

theorem Scoped.ren_congr (h : t.Scoped n) {f g : Nat → Nat}
    (e : ∀ i, i < n → f i = g i) : t.ren f = t.ren g := by
  induction t generalizing n f g with
  | var i => exact congrArg T.var (e i h)
  | lam _ ih =>
    rw [ren_lam, ren_lam]
    congr 1
    apply ih (n := n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ j => rw [upRen_succ, upRen_succ, e j (Nat.lt_of_succ_lt_succ hi)]
  | app _ _ ih₁ ih₂ => rw [ren_app, ren_app, ih₁ h.1 e, ih₂ h.2 e]

theorem Closed.sub (h : t.Closed) (s : Nat → T) : t.sub s = t := by
  exact (Scoped.sub_congr h (s := s) (r := T.var) (by simp)).trans (sub_id _)
theorem Closed.ren (h : t.Closed) (f : Nat → Nat) : t.ren f = t := by
  exact (Scoped.ren_congr h (f := f) (g := id) (by simp)).trans (ren_id _)
theorem Closed.inst (h : t.Closed) (u : T) : t.inst u = t := h.sub _
theorem Closed.app (h : t.Closed) (g : u.Closed) : (t ⬝ u).Closed := ⟨h, g⟩
theorem Closed.left (h : (t ⬝ u).Closed) : t.Closed := h.1
theorem Closed.right (h : (t ⬝ u).Closed) : u.Closed := h.2

end T

theorem spine_append (p : T) (l r : List T) : spine p (l ++ r) = spine (spine p l) r := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _
theorem spine_sub (p : T) (args : List T) (s : Nat → T) :
    (spine p args).sub s = spine (p.sub s) (args.map (fun t => t.sub s)) := by
  induction args generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _
theorem spine_ren (p : T) (args : List T) (f : Nat → Nat) :
    (spine p args).ren f = spine (p.ren f) (args.map (fun t => t.ren f)) := by
  induction args generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _
end Interaction
