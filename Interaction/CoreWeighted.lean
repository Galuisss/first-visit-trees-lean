import Interaction.CoreRed

namespace Interaction

/- A parallel substitution pays the cost of its argument at each surviving use.
Consequently removing a head contraction costs at least one unit, even when it
duplicates another parallel contraction. -/
namespace HeadCost

def push (m : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => m
  | i+1 => ρ i

inductive WP : (Nat → Nat) → Nat → T → T → Prop where
  | var {ρ i} : WP ρ (ρ i) (.var i) (.var i)
  | lam {ρ n b b'} : WP (push 0 ρ) n b b' → WP ρ (n+1) (.lam b) (.lam b')
  | app {ρ n m p p' q q'} :
    WP ρ n p p' → WP ρ m q q' → WP ρ (n+m+1) (p ⬝ q) (p' ⬝ q')
  | beta {ρ n m b b' u u'} : WP (push m ρ) n b b' → WP ρ m u u' →
    WP ρ (n+1) (.lam b ⬝ u) (b'.inst u')

variable {ρ τ : Nat → Nat} {p q v t b b' u u' : T} {m n : Nat}

theorem WP.par (h : WP ρ n p q) : Par p q := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂

theorem existsWP (h : Par p q) (ρ : Nat → Nat) : ∃ n, WP ρ n p q := by
  induction h generalizing ρ with
  | var => exact ⟨_, .var⟩
  | lam _ ih =>
    obtain ⟨_, h⟩ := ih (push 0 ρ)
    exact ⟨_, .lam h⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁ ρ
    obtain ⟨_, h₂⟩ := ih₂ ρ
    exact ⟨_, .app h₁ h₂⟩
  | beta _ _ ih₁ ih₂ =>
    obtain ⟨m, h₂⟩ := ih₂ ρ
    obtain ⟨_, h₁⟩ := ih₁ (push m ρ)
    exact ⟨_, .beta h₁ h₂⟩

theorem WP.ren (h : WP ρ n p q) (f : Nat → Nat) (e : ∀ i, ρ i = τ (f i)) :
    WP τ n (p.ren f) (q.ren f) := by
  induction h generalizing τ f with
  | var => rw [e]; exact .var
  | lam _ ih =>
    apply WP.lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | app _ _ ih₁ ih₂ => exact .app (ih₁ _ e) (ih₂ _ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.ren_inst]
    refine .beta (ih₁ _ ?_) (ih₂ _ e)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i

theorem WP.sub (h : WP ρ n p q) {s r : Nat → T}
    (e : ∀ i, WP τ (ρ i) (s i) (r i)) : WP τ n (p.sub s) (q.sub r) := by
  induction h generalizing τ s r with
  | var => exact e _
  | lam _ ih =>
    apply WP.lam
    apply ih
    intro i
    cases i with
    | zero => exact WP.var (i := 0) (ρ := push 0 τ)
    | succ i => exact (e i).ren Nat.succ (fun _ => rfl)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ e) (ih₂ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.sub_inst]
    refine .beta (ih₁ ?_) (ih₂ e)
    intro i
    cases i with
    | zero => exact WP.var (i := 0) (ρ := push _ τ)
    | succ i => exact (e i).ren Nat.succ (fun _ => rfl)

theorem WP.inst (h : WP (push m ρ) n b b') (g : WP ρ m u u') :
    WP ρ n (b.inst u) (b'.inst u') := by
  apply h.sub (s := ext u T.var) (r := ext u' T.var)
  intro i
  cases i
  · exact g
  · exact .var

end HeadCost

inductive HeadPar : T → T → Prop where
  | var {i} : HeadPar (.var i) (.var i)
  | lam {b b'} : Par b b' → HeadPar (.lam b) (.lam b')
  | app {p p' q q'} : HeadPar p p' → Par q q' → HeadPar (p ⬝ q) (p' ⬝ q')

variable {p q t a b u v : T}

theorem HeadPar.pull (h : HeadPar p q) (e : H q t) : ∃ v, H p v ∧ Par v t := by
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

theorem HeadCost.WP.factor {ρ : Nat → Nat} {n : Nat} (h : WP ρ n p q) :
    ∃ t, Hs p t ∧ HeadPar t q := by
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    cases h with
    | var => exact ⟨_, .refl, .var⟩
    | lam h => exact ⟨_, .refl, .lam h.par⟩
    | app h g =>
      obtain ⟨w, hw, hz⟩ := ih _ (by omega) h
      exact ⟨_, hw.left _, .app hz g.par⟩
    | beta h g =>
      obtain ⟨w, hw, hz⟩ := ih _ (by omega) (h.inst g)
      exact ⟨_, .step .root hw, hz⟩

theorem Par.factor (h : Par p q) : ∃ t, Hs p t ∧ HeadPar t q := by
  obtain ⟨n, hn⟩ := HeadCost.existsWP h (fun _ => 0)
  exact hn.factor

theorem Par.pull (h : Par p q) (g : Hs q t) : ∃ v, Hs p v ∧ HeadPar v t := by
  induction g generalizing p with
  | refl => exact h.factor
  | step e _ ih =>
    obtain ⟨_, hs, hp⟩ := h.factor
    obtain ⟨_, he, hv⟩ := hp.pull e
    obtain ⟨_, h₁, h₂⟩ := ih hv
    exact ⟨_, hs.trans (.step he h₁), h₂⟩

end Interaction
