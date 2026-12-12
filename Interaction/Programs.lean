import Interaction.Probes

namespace Interaction
open T

/-- Literal indices address the ambient binders. A binder names the
    free variable of the inserted term which it captures. -/
inductive Code
  | use
  | idx (i : Nat)
  | bind (x : Nat) (body : Code)
  | ap (fn arg : Code)
deriving DecidableEq

def enter (x : Nat) (σ : Nat → Nat) (i : Nat) := if i = x then 0 else σ i + 1

def Code.read (M : T) (σ : Nat → Nat) : Code → T
  | .use => M.ren σ
  | .idx i => .var i
  | .bind x b => lam (b.read M (enter x σ))
  | .ap a b => a.read M σ ⬝ b.read M σ

def quoteTerm : T → Code
  | .var i => .idx i
  | .lam b => .bind 0 (quoteTerm b)
  | .app p q => .ap (quoteTerm p) (quoteTerm q)

@[simp] theorem read_quote (M t : T) (σ) : (quoteTerm t).read M σ = t := by
  induction t generalizing σ <;> simp_all [quoteTerm,Code.read]

inductive Context
  | hole
  | bind (x : Nat) (body : Context)
  | left (fn : Context) (arg : T)
  | right (fn : T) (arg : Context)

def Context.fill (M : T) (σ : Nat → Nat) : Context → T
  | .hole => M.ren σ
  | .bind x b => lam (b.fill M (enter x σ))
  | .left a b => a.fill M σ ⬝ b
  | .right a b => a ⬝ b.fill M σ

def Context.code : Context → Code
  | .hole => .use
  | .bind x b => .bind x b.code
  | .left a b => .ap a.code (quoteTerm b)
  | .right a b => .ap (quoteTerm a) b.code

@[simp] theorem Context.read (C : Context) (M : T) (σ) :
    C.code.read M σ = C.fill M σ := by
  induction C generalizing σ <;> simp_all [code,Code.read,fill]

def Below (P : T → Prop) (M N : T) :=
  ∀ C : Context, P (C.fill M id) → P (C.fill N id)

def EquivAt (P : T → Prop) (M N : T) :=
  ∀ C : Context, P (C.fill M id) ↔ P (C.fill N id)

variable {P : T → Prop} {M N : T}

/-- The continuation keeps the capture map fixed at the current hole. -/
theorem Below.many (h : Below P M N) (c : Code) (σ : Nat → Nat) (K : T → T)
    (k : ∀ C : Context, ∃ D : Context, ∀ t, K (C.fill t σ) = D.fill t id) :
    P (K (c.read M σ)) → P (K (c.read N σ)) := by
  induction c generalizing σ K with
  | use =>
    obtain ⟨D,d⟩ := k .hole
    change P (K (Context.hole.fill M σ)) → P (K (Context.hole.fill N σ))
    rw [d,d]
    exact h D
  | idx => exact id
  | bind x b ih =>
    exact ih (enter x σ) (fun t => K (lam t)) (fun C => k (.bind x C))
  | ap a b ia ib =>
    exact fun z => ib σ (fun t => K (a.read N σ ⬝ t))
      (fun C => k (.right (a.read N σ) C))
      (ia σ (fun t => K (t ⬝ b.read M σ)) (fun C => k (.left C (b.read M σ))) z)

theorem many_iff : EquivAt P M N ↔ ∀ c : Code, P (c.read M id) ↔ P (c.read N id) := by
  constructor
  · intro h c
    have f : Below P M N := fun C => (h C).mp
    have g : Below P N M := fun C => (h C).mpr
    exact ⟨f.many c id id (fun C => ⟨C,fun _ => rfl⟩),
      g.many c id id (fun C => ⟨C,fun _ => rfl⟩)⟩
  · intro h C
    simpa using h C.code

abbrev Board := Nat → Code
abbrev Family := Board → T

/-- All closed fillings are insensitive to the current environment. -/
def Port (q : Nat) (f : Family) :=
  ∀ (i : Board) (c : T), c.Closed → i q = quoteTerm c → f i = c

inductive Form : Family → Prop
  | port {q f} : Port q f → Form f
  | var (j) : Form (fun _ => .var j)
  | lam {b : Family} : Form b → Form (fun i => .lam (b i))
  | app {p q : Family} : Form p → Form q → Form (fun i => p i ⬝ q i)

variable {f g : Family}

theorem Form.const (t : T) : Form (fun _ => t) := by
  induction t with
  | var => exact .var _
  | app _ _ a b => exact .app a b
  | lam _ a => exact .lam a

theorem Form.ren (e : Form f) (r : Nat → Nat) : Form (fun i => (f i).ren r) := by
  induction e generalizing r with
  | @port q f h =>
    apply Form.port (q := q)
    intro i c hc hi
    simp only [h i c hc hi,hc.ren]
  | var => exact .var _
  | app _ _ a b => exact .app (a r) (b r)
  | lam _ a => exact .lam (a (upRen r))

theorem Form.sub (e : Form f) (s : Nat → Family) (hs : ∀ j, Form (s j)) :
    Form (fun i => (f i).sub (fun j => s j i)) := by
  induction e generalizing s with
  | @port q f h =>
    apply Form.port (q := q)
    intro i c hc hi
    simp only [h i c hc hi,hc.sub]
  | var j => exact hs j
  | app _ _ a b => exact .app (a s hs) (b s hs)
  | @lam b _ a =>
    apply Form.lam (b := fun i => (b i).sub (up (fun j => s j i)))
    apply a (fun j i => up (fun k => s k i) j)
    intro j
    cases j with
    | zero => exact .var _
    | succ j => exact (hs j).ren _

theorem Form.inst (e : Form f) (d : Form g) : Form (fun i => (f i).inst (g i)) := by
  apply e.sub (fun j i => ext (g i) T.var j)
  intro j
  cases j with
  | zero => exact d
  | succ j => exact .var _

end Interaction
