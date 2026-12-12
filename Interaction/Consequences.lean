import Interaction.Arity

namespace Interaction
open T

variable {X : T → Prop} {M N : T}

theorem response_beta (X : T → Prop) :
    (∀ {a b}, Red a b → response (.active X) a = response (.active X) b) ↔
    (∀ {a b}, Red a b → Reaches X a → Reaches X b) := by
  rw [← saturation]
  constructor
  · intro h a b e
    have k := (tlca18 (.active X) a b).mpr (h e) .hole
    simpa only [Context.fill,ren_id,Mode.obs] using k
  · intro h a b e
    exact (tlca18 _ _ _).mp (fun C => h (C.red id e))

theorem normal_beta (normal : ∀ t, X t → Normal t) (e : Red M N) :
    response (.active X) M = response (.active X) N := by
  apply (response_beta X).mpr _ e
  rintro a b r ⟨t,k,x⟩
  exact ⟨_,(normal t x).after r k,x⟩

theorem redex_parameter :
    Red (ident ⬝ ident) ident ∧
    response (.active (· = ident ⬝ ident)) (ident ⬝ ident) ≠
      response (.active (· = ident ⬝ ident)) ident := by
  refine ⟨(delay_step ident).red,fun eq => ?_⟩
  have g := (tlca18 _ _ _).mpr eq (.right loop .hole)
  simp only [Mode.obs,Context.fill,ren_id,channel,Reaches] at g
  obtain ⟨_,r,e⟩ := g.mp ⟨_,.refl,rfl⟩
  subst_vars
  obtain ⟨_,x,_⟩ := Red.lam_inv r
  cases x

theorem frame_of_response (e : response (.active X) M = response (.active X) N) :
    Frame X M N := fun C => ((tlca18 _ _ _).mpr e (.right loop C)).mp

theorem stack_of_response
    (e : response (.active (· = ident)) M = response (.active (· = ident)) N) :
    StackOrder IdTargets M N := frame_identity.mp (frame_of_response e)

/-- The bare bound-variable test cannot be dropped from the identity criterion. -/
def etaVar := lam (.var 1 ⬝ .var 0)

theorem eta_test :
    StackOrder (· = ident) (.var 0) etaVar ∧ ¬ Below (fun p => Red p ident) (.var 0) etaVar := by
  constructor
  · rintro s l _ rfl h
    change Red (spine (lam ((s 0).ren Nat.succ ⬝ .var 0)) l) ident
    cases l with
    | nil =>
      change Red (s 0) ident at h
      exact Red.lam (((h.ren Nat.succ).left (.var 0)).trans (delay_step (.var 0)).red)
    | cons a l =>
      have step := Red.beta ((s 0).ren Nat.succ ⬝ .var 0) a
      have e : ((s 0).ren Nat.succ ⬝ .var 0).inst a = s 0 ⬝ a := by
        change ((s 0).ren Nat.succ).inst a ⬝ a = _
        rw [inst_ren_succ]
      rw [e] at step
      exact (step.spine l).trans h
  · intro h
    have r := identity_stack.mp h T.var [] (.var 0) (.inr rfl) .refl
    simp only [sub_id,spine] at r
    obtain ⟨_,e,_⟩ := Red.lam_inv r
    cases e

end Interaction
