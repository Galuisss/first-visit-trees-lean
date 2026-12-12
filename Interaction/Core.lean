import Interaction.CoreWeighted

namespace Interaction

inductive HeadRed : T → T → Prop where
  | var {i} : HeadRed (.var i) (.var i)
  | lam {b b'} : Red b b' → HeadRed (.lam b) (.lam b')
  | app {p p' q q'} : HeadRed p p' → Red q q' → HeadRed (p ⬝ q) (p' ⬝ q')

variable {p p' q q' b b' u u' v t a : T} {i n : Nat}

theorem HeadRed.refl (t : T) : HeadRed t t := by
  induction t with
  | var => exact .var
  | lam => exact .lam .refl
  | app _ _ ih _ => exact .app ih .refl

theorem HeadRed.red (h : HeadRed p q) : Red p q := by
  induction h with
  | var => exact .refl
  | lam e => exact e.lam
  | app _ e ih => exact ih.app e

theorem HeadRed.trans (h : HeadRed p q) (g : HeadRed q t) : HeadRed p t := by
  induction h generalizing t with
  | var =>
    cases g
    exact .var
  | lam h =>
    cases g with
    | lam e => exact .lam (h.trans e)
  | app _ h ih =>
    cases g with
    | app e d => exact .app (ih e) (h.trans d)
theorem HeadRed.pull (h : HeadRed p q) (e : H q t) : ∃ v, H p v ∧ Red v t := by
  induction h generalizing t with
  | var => cases e
  | lam => cases e
  | app hp hq ih =>
    cases e with
    | root =>
      cases hp with
      | lam h => exact ⟨_, .root, h.inst hq⟩
    | left e =>
      obtain ⟨w, h, g⟩ := ih e
      exact ⟨_, .left h, .app g hq⟩

theorem Par.project (h : Par p q) (e : H p t) :
    Par t q ∨ ∃ v, H q v ∧ Par t v := by
  induction e generalizing q with
  | root =>
    cases h with
    | app a b =>
      cases a with
      | lam g => exact .inr ⟨_, .root, g.inst b⟩
    | beta a b => exact .inl (a.inst b)
  | left e ih =>
    cases h with
    | beta => cases e
    | app a b =>
      rcases ih a with d | ⟨w, hw, d⟩
      · exact .inl (.app d b)
      · exact .inr ⟨_, .left hw, .app d b⟩

theorem Red.project (h : Red p q) (e : H p t) :
    Red t q ∨ ∃ v, H q v ∧ Red t v := by
  induction h generalizing t with
  | refl => exact .inr ⟨_, e, .refl⟩
  | step d r ih =>
    rcases d.project e with g | ⟨w, hw, g⟩
    · exact .inl (.step g r)
    · rcases ih hw with f | ⟨z, hz, f⟩
      · exact .inl (.step g f)
      · exact .inr ⟨z, hz, .step g f⟩

theorem HeadPar.headRed (h : HeadPar p q) : HeadRed p q := by
  induction h with
  | var => exact .var
  | lam e => exact .lam e.red
  | app _ e ih => exact .app ih e.red

theorem HeadRed.spine_inv {us : List T} (h : HeadRed t (spine p us)) :
    ∃ q vs, HeadRed q p ∧ t = spine q vs ∧ vs.length = us.length := by
  induction us generalizing p with
  | nil => exact ⟨t, [], h, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨q, vs, d, rfl, hlen⟩ := ih (p := p ⬝ a) h
    cases d with
    | app hp ha => exact ⟨_, _ :: vs, hp, rfl, congrArg Nat.succ hlen⟩

theorem Red.factor (h : Red p q) : ∃ t, Hs p t ∧ HeadRed t q := by
  induction h with
  | refl => exact ⟨_, .refl, .refl _⟩
  | step h _ ih =>
    obtain ⟨_, ha, hb⟩ := ih
    obtain ⟨_, hc, hd⟩ := h.pull ha
    exact ⟨_, hc, hd.headRed.trans hb⟩
theorem Red.head_neutral {us : List T} (h : Red t (Interaction.spine (.var i) us)) :
    ∃ vs, Hs t (Interaction.spine (.var i) vs) ∧ Red (Interaction.spine (.var i) vs) (Interaction.spine (.var i) us) := by
  obtain ⟨w, hw, hh⟩ := h.factor
  obtain ⟨q, vs, d, rfl, _⟩ := hh.spine_inv
  cases d
  exact ⟨_, hw, hh.red⟩
theorem Red.head_lam (h : Red t (.lam b)) : ∃ b', Hs t (.lam b') ∧ Red b' b := by
  obtain ⟨w, hw, hh⟩ := h.factor
  cases hh with
  | lam e => exact ⟨_, hw, e⟩
theorem Red.head_var (h : Red t (.var i)) : Hs t (.var i) := by
  obtain ⟨w, hw, hh⟩ := h.factor
  cases hh
  exact hw

end Interaction
