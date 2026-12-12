import Interaction.Capture

namespace Interaction.Infinitary

/-- Possibly infinite de Bruijn trees, observed at finite addresses.
    Left (false) is also the body of an abstraction. -/
inductive Tag
  | var (i : Nat)
  | lam
  | app

abbrev Tree := List Bool → Option Tag

def var (i : Nat) : Tree
  | [] => some (.var i)
  | _ :: _ => none

def lam (x : Tree) : Tree
  | [] => some .lam
  | false :: w => x w
  | true :: _ => none

def app (x y : Tree) : Tree
  | [] => some .app
  | false :: w => x w
  | true :: w => y w

def embed : T → Tree
  | .var i => var i
  | .lam t => lam (embed t)
  | .app a b => app (embed a) (embed b)

abbrev Rel := T → Tree → Prop

/-- One unfolding of coinductive beta reduction from a finite term.
    Each subsequent source is again finite. -/
inductive Layer (R : Rel) : Rel
  | var {t i} : Red t (.var i) → Layer R t (var i)
  | lam {t b x} : Red t (.lam b) → R b x → Layer R t (lam x)
  | app {t a b x y} : Red t (a ⬝ b) → R a x → R b y → Layer R t (app x y)

def Strong (t : T) (x : Tree) :=
  ∃ R : Rel, R t x ∧ ∀ {p y}, R p y → Layer R p y

variable {R S : Rel} {p t u v : T} {x y : Tree}

theorem Layer.mono (h : Layer R t x) (f : ∀ {p y}, R p y → S p y) : Layer S t x := by
  cases h with
  | var a => exact .var a
  | lam a b => exact .lam a (f b)
  | app a b c => exact .app a (f b) (f c)

theorem unfold (h : Strong t x) : Layer Strong t x := by
  obtain ⟨R,g,k⟩ := h
  exact (k g).mono fun a => ⟨R,a,k⟩

theorem fold (h : Layer Strong t x) : Strong t x :=
  ⟨Layer Strong,h,fun g => g.mono unfold⟩

theorem Strong.pre (h : Strong t x) (e : Red p t) : Strong p x := by
  apply fold
  cases unfold h with
  | var a => exact .var (e.trans a)
  | lam a b => exact .lam (e.trans a) b
  | app a b c => exact .app (e.trans a) b c

theorem Strong.app_inv (h : Strong t (app x y)) :
    ∃ a b, Red t (a ⬝ b) ∧ Strong a x ∧ Strong b y := by
  generalize eq : app x y = z at h
  have tag := congrFun eq []
  cases unfold h with
  | var | lam => cases tag
  | @app _ _ _ u v e a b =>
    have left : x = u := funext fun w => congrFun eq (false :: w)
    have right : y = v := funext fun w => congrFun eq (true :: w)
    exact ⟨_,_,e,left.symm ▸ a,right.symm ▸ b⟩

theorem Strong.finite (h : Strong t (embed u)) : Red t u := by
  induction u generalizing t with
  | var i =>
    generalize eq : embed (.var i) = z at h
    have tag := congrFun eq []
    cases unfold h with
    | var e => cases tag; exact e
    | app | lam => cases tag
  | lam b ih =>
    generalize eq : embed (.lam b) = z at h
    have tag := congrFun eq []
    cases unfold h with
    | var | app => cases tag
    | @lam _ _ x e a =>
      have body : embed b = x := funext fun w => congrFun eq (false :: w)
      exact e.trans (ih (body.symm ▸ a)).lam
  | app _ _ left right =>
    obtain ⟨_,_,e,a,b⟩ := h.app_inv
    exact e.trans ((left a).app (right b))

theorem refl (t : T) : Strong t (embed t) := by
  induction t with
  | var => exact fold (.var .refl)
  | lam _ h => exact fold (.lam .refl h)
  | app _ _ h g => exact fold (.app .refl h g)

theorem finite_target : Strong t (embed u) ↔ Red t u :=
  ⟨Strong.finite,fun e => (refl u).pre e⟩

/-- On reachable trees, use the finite-predecessor characterization of
    root activity (Czajka, Lemma 5.22 and Theorem 5.46). -/
def ActiveRoot (x : Tree) := (∃ t, Strong t x) ∧ ∀ t, Strong t x → Root t

inductive Relative (X : Tree → Prop) : Tree → Prop
  | root {x : Tree} : ActiveRoot x → Relative X x
  | app {x y : Tree} : Relative X x → X y → Relative X (app x y)

def pull (X : Tree → Prop) (t : T) := ∃ x, Strong t x ∧ X x
def observe (X : Tree → Prop) := Reaches (pull (Relative X))

variable {X : Tree → Prop}

theorem lower (d : Relative X x) (h : Strong t x) : SA (pull X) t := by
  induction d generalizing t with
  | root a => exact ⟨_,.refl,.root (a.2 _ h)⟩
  | app _ z ih =>
    obtain ⟨_,_,e,a,b⟩ := h.app_inv
    obtain ⟨_,g,k⟩ := ih a
    exact ⟨_,e.trans (g.left _),.app k ⟨_,b,z⟩⟩

theorem lift (d : Active (pull X) t) : pull (Relative X) t := by
  induction d with
  | root a =>
    exact ⟨_,refl _,.root ⟨⟨_,refl _⟩,fun _ h => (root_red h.finite).mpr a⟩⟩
  | app _ z ih =>
    obtain ⟨_,g,k⟩ := ih
    obtain ⟨_,h,r⟩ := z
    exact ⟨_,fold (.app .refl g h),.app k r⟩

theorem bridge : observe X t ↔ SA (pull X) t := by
  constructor
  · rintro ⟨_,e,_,g,d⟩
    exact lower d (g.pre e)
  · exact fun ⟨_,e,d⟩ => ⟨_,e,lift d⟩

theorem finite_parameter (A : T → Prop) :
    observe (fun x => ∃ u, A u ∧ x = embed u) t ↔ SA A t := by
  have equiv : pull (fun x => ∃ u, A u ∧ x = embed u) = Reaches A := by
    funext a
    apply propext
    constructor
    · rintro ⟨_,h,_,g,rfl⟩
      exact ⟨_,h.finite,g⟩
    · exact fun ⟨_,h,g⟩ => ⟨_,finite_target.mpr h,_,g,rfl⟩
  rw [bridge,equiv,floor_iff,floor_iff]
  have idem (a : T) : Reaches (Reaches A) a ↔ Reaches A a :=
    ⟨fun ⟨_,h,_,k,z⟩ => ⟨_,h.trans k,z⟩,fun h => ⟨_,.refl,h⟩⟩
  simp only [idem]

theorem representation (X : Tree → Prop) (M N : T) :
    NamedEquiv (observe X) M N ↔
    response (.active (pull X)) M = response (.active (pull X)) N := by
  rw [← Interaction.main]
  simp only [NamedEquiv,bridge,Mode.obs]

end Interaction.Infinitary
