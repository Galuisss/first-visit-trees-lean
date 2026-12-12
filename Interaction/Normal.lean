import Interaction.Programs

namespace Interaction
open T

inductive Normal : T → Prop
  | var (i) : Normal (.var i)
  | lam {b} : Normal b → Normal (.lam b)
  | app {p q} : Neutral p → Normal p → Normal q → Normal (p ⬝ q)

variable {M N p q u v t : T}

theorem Normal.rigid (d : Normal p) (e : Red p q) : q = p := by
  induction d generalizing q with
  | var => exact e.var_inv
  | lam _ ih =>
    obtain ⟨_,rfl,k⟩ := e.lam_inv
    rw [ih k]
  | app a _ _ x y =>
    obtain ⟨_,_,rfl,g,h⟩ := e.app_inv a.noLam
    rw [x g,y h]

theorem Normal.target (d : Normal t) : (p ≋ t) ↔ Red p t := by
  constructor
  · rintro ⟨_,a,b⟩
    exact d.rigid b ▸ a
  · exact Red.eqv

inductive Eval : T → T → Prop
  | var (i) : Eval (.var i) (.var i)
  | lam {b c} : Eval b c → Eval (.lam b) (.lam c)
  | app {p q a b : T} : Neutral a → Eval p a → Eval q b → Eval (p ⬝ q) (a ⬝ b)
  | step {p q a : T} : H p q → Eval q a → Eval p a

theorem Eval.red (e : Eval p t) : Red p t := by
  induction e with
  | var => exact .refl
  | lam _ ih => exact ih.lam
  | app _ _ _ x y => exact x.app y
  | step h _ ih => exact h.red.trans ih

theorem Eval.pre (e : Hs q p) (d : Eval p t) : Eval q t := by
  induction e with
  | refl => exact d
  | step h _ ih => exact .step h (ih d)

theorem Normal.eval (d : Normal t) (e : Red p t) : Eval p t := by
  induction d generalizing p with
  | var => exact .pre e.head_var (.var _)
  | lam _ ih =>
    obtain ⟨_,a,b⟩ := e.head_lam
    exact .pre a (.lam (ih b))
  | app a _ _ x y =>
    obtain ⟨_,b,c⟩ := e.factor
    cases c with
    | app g h => exact .pre b (.app a (x g.red) (y h))

def delay (p : T) := ident ⬝ p
theorem delay_step (p : T) : H (delay p) p := H.root (b := .var 0)

inductive Link (M N : T) : T → T → Prop
  | var (i) : Link M N (.var i) (.var i)
  | lam {b c} : Link M N b c → Link M N (.lam b) (.lam c)
  | app {p q a b : T} : Link M N p a → Link M N q b → Link M N (p ⬝ q) (a ⬝ b)
  | mark {s r : Nat → T} : (∀ i, Link M N (s i) (r i)) →
      Link M N (delay (M.sub s)) (N.sub r)

theorem Link.refl (p : T) : Link M N p p := by
  induction p with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ x y => exact .app x y

theorem Link.ren (h : Link M N p q) (f : Nat → Nat) : Link M N (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ x y => exact .app (x _) (y _)
  | mark _ ih =>
    simp only [delay,ren_app,ren_sub]
    exact .mark (fun i => ih i f)

theorem Link.sub (h : Link M N p q) {s r : Nat → T} (k : ∀ i, Link M N (s i) (r i)) :
    Link M N (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact k _
  | lam _ ih =>
    apply Link.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var _
    | succ j => exact (k j).ren _
  | app _ _ x y => exact .app (x k) (y k)
  | mark _ ih =>
    simp only [delay,sub_app,sub_sub]
    exact .mark (fun i => ih i k)

theorem Link.inst (h : Link M N p q) (k : Link M N u v) : Link M N (p.inst u) (q.inst v) := by
  apply h.sub
  intro i
  cases i with
  | zero => exact k
  | succ => exact .var _

theorem Link.copy (p : T) {s r : Nat → T} (k : ∀ i, Link M N (s i) (r i)) :
    Link M N (p.sub s) (p.sub r) := (Link.refl p).sub k

theorem Link.step (e : H p u) (h : Link M N p q) :
    (∃ v, H q v ∧ Link M N u v) ∨
    (∃ (r : Nat → T) (l : List T), q = spine (N.sub r) l ∧ Link M N u (spine (M.sub r) l)) := by
  induction e generalizing q with
  | root =>
    cases h with
    | app a b => cases a with | lam x => exact .inl ⟨_,.root,x.inst b⟩
    | @mark s r k => exact .inr ⟨r,[],rfl,Link.copy M k⟩
  | left e ih =>
    cases h with
    | app a b =>
      rcases ih a with ⟨_,d,k⟩|⟨r,l,rfl,k⟩
      · exact .inl ⟨_,.left d,.app k b⟩
      · exact .inr ⟨r,l ++ [_],by rw [spine_append]; rfl,
          by rw [spine_append]; exact .app k b⟩
    | mark => cases e

def StackOrder (A : T → Prop) (M N : T) :=
  ∀ (s : Nat → T) (l : List T) (t : T), A t →
    Red (spine (M.sub s) l) t → Red (spine (N.sub s) l) t

structure Hereditary (A : T → Prop) : Prop where
  normal : ∀ {p : T}, A p → Normal p
  body : ∀ {p : T}, A (.lam p) → A p
  parts : ∀ {p q : T}, A (p ⬝ q) → A p ∧ A q

variable {A : T → Prop}

theorem transfer (a : Hereditary A) (s : StackOrder A M N)
    (e : Eval p t) (d : A t) (h : Link M N p q) : Red q t := by
  induction e generalizing q with
  | var => cases h; exact .refl
  | lam _ ih =>
    cases h with
    | lam k => exact (ih (a.body d) k).lam
  | app n x _ ix iy =>
    cases h with
    | app g k => exact (ix (a.parts d).1 g).app (iy (a.parts d).2 k)
    | mark => exact (n.noLam (CanLam.forward x.red ⟨_,.refl⟩)).elim
  | step b _ ih =>
    rcases Link.step b h with ⟨_,g,k⟩|⟨r,l,rfl,k⟩
    · exact g.red.trans (ih d k)
    · exact s r l _ d (ih d k)

theorem Context.link (C : Context) (σ) : Link M N (C.fill (delay M) σ) (C.fill N σ) := by
  induction C generalizing σ with
  | hole =>
    have eq (x : T) : x.sub (fun i => T.var (σ i)) = x.ren σ := by
      simpa using (x.sub_ren σ T.var).symm
    have k := Link.mark (M := M) (N := N) (s := fun i => T.var (σ i))
      (r := fun i => T.var (σ i)) (fun i => .var _)
    rw [eq,eq] at k
    exact k
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem Context.red (C : Context) (σ) (e : Red M N) : Red (C.fill M σ) (C.fill N σ) := by
  induction C generalizing σ with
  | hole => exact e.ren _
  | bind _ _ ih => exact (ih _).lam
  | left _ _ ih => exact (ih _).left _
  | right _ _ ih => exact (ih _).right _

def Exact (A : T → Prop) (M N : T) := ∀ t, A t → Below (fun p => Red p t) M N

theorem stack_sound (a : Hereditary A) (s : StackOrder A M N) : Exact A M N := by
  intro t ht C g
  have e := (C.red id (delay_step M).red).trans g
  exact transfer a s ((a.normal ht).eval e) ht (C.link id)

end Interaction
