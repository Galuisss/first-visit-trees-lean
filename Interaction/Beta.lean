import Interaction.Observation

namespace Interaction

inductive Beta : T → T → Prop
  | root {b a} : Beta (.lam b ⬝ a) (b.inst a)
  | lam {p q} : Beta p q → Beta (.lam p) (.lam q)
  | left {p q a} : Beta p q → Beta (p ⬝ a) (q ⬝ a)
  | right {p q a} : Beta p q → Beta (a ⬝ p) (a ⬝ q)

variable {p q : T}

theorem Beta.parallel (e : Beta p q) : Par p q := by
  induction e with
  | root => exact .beta (.refl _) (.refl _)
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih

theorem Par.serial (e : Par p q) : Steps Beta p q := by
  have ap {a b c d : T} (x : Steps Beta a b) (y : Steps Beta c d) :
      Steps Beta (a ⬝ c) (b ⬝ d) :=
    (x.map (· ⬝ c) (fun h => .left h)).trans (y.map (b ⬝ ·) fun h => .right h)
  induction e with
  | var => exact .refl
  | lam _ ih => exact ih.map T.lam fun h => .lam h
  | app _ _ x y => exact ap x y
  | beta _ _ x y => exact (ap (x.map T.lam (fun h => .lam h)) y).snoc .root

theorem reduction : Red p q ↔ Steps Beta p q :=
  ⟨fun e => e.bind (fun h => h.serial),fun e => e.map id (fun h => h.parallel)⟩

end Interaction
