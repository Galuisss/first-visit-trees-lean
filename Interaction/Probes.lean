import Interaction.Observation

namespace Interaction
open T

def ident := lam (.var 0)
def loopBody := lam (.var 0 ⬝ .var 0)
def loop := loopBody ⬝ loopBody

theorem loop_root : Root loop := by
  have one : ∀ {u}, Par loop u → u = loop := by
    intro u h
    have body : ∀ {b}, Par (.var 0 ⬝ .var 0) b → b = .var 0 ⬝ .var 0 := by
      intro b d
      cases d with
      | app a b => cases a; cases b; rfl
    have fixed : ∀ {v}, Par loopBody v → v = loopBody := by
      intro v d
      cases d with
      | lam a => rw [body a]; rfl
    cases h with
    | app a b => rw [fixed a,fixed b]; rfl
    | beta a b => rw [body a,fixed b]; rfl
  intro u h
  generalize e : loop = t at h
  induction h with
  | refl => subst_vars; exact ⟨_,_,.refl⟩
  | step a _ ih => subst_vars; exact ih (one a).symm

theorem channel {X : T → Prop} {a : T} : SA X (loop ⬝ a) ↔ Reaches X a := by
  rw [(Floor.push .refl (Floor.root loop_root) : Floor (loop ⬝ a) [a]).test]
  simp

def pad : Nat → T → T
  | 0,t => t
  | k+1,t => lam (pad k t)

theorem pad_closed {p : T} (c : p.Closed) (k) : (pad k p).Closed := by
  induction k with
  | zero => exact c
  | succ _ ih => exact ih.scoped 1

theorem pad_run {p : T} (c : p.Closed) (l : List T) :
    Hs (spine (pad l.length p) l) p := by
  induction l with
  | nil => exact .refl
  | cons a l ih =>
    have e : H (pad (l.length+1) p ⬝ a) (pad l.length p) := by
      simpa only [pad,(pad_closed c l.length).inst] using
        (H.root (b := pad l.length p) (u := a))
    exact .step (e.spine l) ih

inductive Mode where
  | weak
  | top
  | strong
  | active (X : T → Prop)
  | head

def Mode.obs : Mode → T → Prop
  | .weak => Weak
  | .top => Top
  | .strong => SA AnyArg
  | .active X => SA X
  | .head => HA

theorem Mode.run (m : Mode) {p q : T} (e : Hs p q) : m.obs p ↔ m.obs q := by
  cases m with
  | weak => exact weak_red e.red
  | top => exact top_red e.red
  | strong | active => exact sa_head e
  | head => exact ha_red e.red

def Mode.good : Mode → T
  | .weak | .top => ident
  | .strong | .active _ | .head => loop

def Mode.bad : Mode → T
  | .weak | .top => loop
  | .strong | .active _ | .head => ident

theorem Mode.probes (m : Mode) :
    m.good.Closed ∧ m.bad.Closed ∧ m.obs m.good ∧ ¬ m.obs m.bad := by
  have i : ident.Closed := by simp [ident, Closed, Scoped]
  have o : loop.Closed := by simp [loop, loopBody, Closed, Scoped]
  have no : ∀ X, ¬ SA X ident := by
    rintro X ⟨_,e,d⟩
    exact d.noLam (CanLam.forward e ⟨_,.refl⟩)
  cases m with
  | weak =>
    refine ⟨i,o,⟨_,.refl,.inr ⟨_,rfl⟩⟩,?_⟩
    rintro ⟨_,e,g | ⟨_,rfl⟩⟩
    · exact (Active.root (X := AnyArg) ((root_red e).mp loop_root)).notNeutral g
    · exact loop_root.noLam ⟨_,e⟩
  | top => exact ⟨i,o,⟨_,.refl,by trivial⟩,root_iff.mp loop_root⟩
  | strong => exact ⟨o,i,⟨_,.refl,.root loop_root⟩,no AnyArg⟩
  | active X => exact ⟨o,i,⟨_,.refl,.root loop_root⟩,no X⟩
  | head =>
    refine ⟨o,i,⟨_,.refl,.base (.root loop_root)⟩,?_⟩
    change ¬ HA (lam (.var 0))
    rw [ha_lam,ha_of_noLam (Neutral.var 0).noLam]
    rintro ⟨_,e,h⟩
    rw [e.var_inv] at h
    exact h.notNeutral (.var _)

/-- The parameter can be read by a fixed outer frame. -/
theorem saturation (X : T → Prop) :
    (∀ {a b}, Red a b → (SA X a ↔ SA X b)) ↔
    (∀ {a b}, Red a b → Reaches X a → Reaches X b) := by
  constructor
  · intro stable a b e
    rw [← channel, ← channel]
    exact (stable (e.right loop)).mp
  · intro stable a b e
    have sat (t : T) : SA X t ↔ SA (Reaches X) t := by
      rw [floor_iff,floor_iff]
      have idem (u : T) : Reaches (Reaches X) u ↔ Reaches X u :=
        ⟨fun ⟨_,a,_,b,x⟩ => ⟨_,a.trans b,x⟩, fun h => ⟨_,.refl,h⟩⟩
      simp only [idem]
    rw [sat a,sat b]
    exact Reaches.stable (fun h d => h.preserve (fun g k => stable k g) d) e

end Interaction
