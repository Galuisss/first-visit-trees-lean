import Interaction.Capture

namespace Interaction

def Plain : Mode → Prop
  | .active _ => False
  | _ => True

def constantBoard (t : T) : Board := fun _ => quoteTerm t

variable {f : Family} {q : Nat} {M N : T}

theorem Visit.compare (v : Visit f q) (m : Mode) (a : M.Closed) (b : N.Closed)
    (h : ∀ l r, m.obs (spine M l) ↔ m.obs (spine N r)) :
    m.obs (f (constantBoard M)) ↔ m.obs (f (constantBoard N)) := by
  obtain ⟨l,g⟩ := v.stack
  rw [m.run (g (constantBoard M) M a rfl),m.run (g (constantBoard N) N b rfl)]
  exact h _ _

theorem Deep.compare (v : Deep f q) (a : M.Closed) (b : N.Closed)
    (h : ∀ l r, HA (spine M l) ↔ HA (spine N r)) :
    HA (f (constantBoard M)) ↔ HA (f (constantBoard N)) := by
  induction v with
  | visit e => exact e.compare .head a b h
  | openLam k _ ih =>
    rw [ha_red (k (constantBoard M)).red,ha_lam,ha_red (k (constantBoard N)).red,ha_lam]
    exact ih

theorem Context.symbolic (C : Context) (σ : Nat → Nat) :
    Form (fun i => C.fill ((i 0).read ident id) σ) := by
  induction C generalizing σ with
  | hole =>
    apply Form.port (q := 0)
    intro i c hc hi
    simp [hi,Context.fill,hc.ren]
  | bind x _ ih => exact .lam (ih (enter x σ))
  | left _ _ ih => exact .app (ih σ) (.const _)
  | right _ _ ih => exact .app (.const _) (ih σ)

theorem uniform_stacks (m : Mode) (plain : Plain m) (a : M.Closed) (b : N.Closed)
    (h : ∀ l r, m.obs (spine M l) ↔ m.obs (spine N r)) :
    response m M = response m N := by
  apply (tlca18 _ _ _).mp
  intro C
  let F : Family := fun i => C.fill ((i 0).read ident id) id
  suffices m.obs (F (constantBoard M)) ↔ m.obs (F (constantBoard N)) by
    simpa only [F,constantBoard,read_quote] using this
  obtain ⟨w,t,s,d⟩ := first_visit (C.symbolic id)
  cases m with
  | active => exact plain.elim
  | head =>
    rcases d with x | ⟨_,v⟩
    · exact ⟨x _ _,x _ _⟩
    · exact v.compare a b h
  | weak => exact w.elim (fun x => ⟨x _ _,x _ _⟩) (fun ⟨_,v⟩ => v.compare .weak a b h)
  | top => exact t.elim (fun x => ⟨x _ _,x _ _⟩) (fun ⟨_,v⟩ => v.compare .top a b h)
  | strong => exact s.elim (fun x => ⟨x _ _,x _ _⟩) (fun ⟨_,v⟩ => v.compare .strong a b h)

theorem loop_top (a : T) (l : List T) : Top (spine (loop ⬝ a) l) := by
  suffices ∀ p, TopForm p → ¬ CanLam p → TopForm (spine p l) from
    ⟨_,.refl,this _ loop_root.noLam (app_not_lam loop_root.noLam)⟩
  induction l with
  | nil => exact fun _ k _ => k
  | cons _ _ ih => exact fun _ _ h => ih _ h (app_not_lam h)

theorem same_four (m : Mode) (plain : Plain m) (a : M.Closed) (b : N.Closed) :
    response m (loop ⬝ M) = response m (loop ⬝ N) := by
  apply uniform_stacks m plain (loop_closed.app a) (loop_closed.app b)
  intro l r
  have left := loop_stack (M :: l)
  have right := loop_stack (N :: r)
  cases m with
  | weak => exact ⟨fun x => (left.noWeak x).elim,fun x => (right.noWeak x).elim⟩
  | top => exact ⟨fun _ => loop_top _ _,fun _ => loop_top _ _⟩
  | strong => exact ⟨fun _ => ⟨_,.refl,right⟩,fun _ => ⟨_,.refl,left⟩⟩
  | head => exact ⟨fun _ => ⟨_,.refl,.base right⟩,fun _ => ⟨_,.refl,.base left⟩⟩
  | active => exact plain.elim

def first := T.lam (.lam (.var 1))

theorem different_fifth :
    response (.active (· = ident)) (loop ⬝ ident) ≠
    response (.active (· = ident)) (loop ⬝ first) := by
  intro e
  have h := (tlca18 _ _ _).mpr e .hole
  simp only [Mode.obs,Context.fill,T.ren_id,channel,Reaches] at h
  obtain ⟨_,r,rfl⟩ := h.mp ⟨_,.refl,rfl⟩
  have n : Normal first := .lam (.lam (.var _))
  cases n.rigid r

end Interaction
