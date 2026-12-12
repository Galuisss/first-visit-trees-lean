import Interaction.Core

namespace Interaction
open T
variable {a b c p q r t u v : T}

def Reaches (P : T → Prop) (t : T) := ∃ u, Red t u ∧ P u
def CanLam (t : T) := ∃ b, Red t (.lam b)
def TopForm : T → Prop
  | .app p _ => ¬ CanLam p
  | _ => True
abbrev Top := Reaches TopForm

inductive Neutral : T → Prop
  | var (i) : Neutral (.var i)
  | app {p q : T} : Neutral p → Neutral (p ⬝ q)

def WeakForm (t : T) := Neutral t ∨ ∃ b, t = .lam b
abbrev Weak := Reaches WeakForm

def Root (t : T) := ∀ u, Red t u → ∃ b a, Red u (.lam b ⬝ a)

inductive Active (X : T → Prop) : T → Prop
  | root {p : T} : Root p → Active X p
  | app {p q : T} : Active X p → X q → Active X (p ⬝ q)

abbrev AnyArg : T → Prop := fun _ => True
abbrev SA (X : T → Prop) := Reaches (Active X)
inductive HeadForm : T → Prop
  | base {p : T} : Active AnyArg p → HeadForm p
  | lam {p : T} : HeadForm p → HeadForm (.lam p)
abbrev HA := Reaches HeadForm

theorem Red.app_inv (e : Red (p ⬝ q) t) (h : ¬ CanLam p) :
    ∃ u v, t = u ⬝ v ∧ Red p u ∧ Red q v := by
  generalize he : p ⬝ q = s at e
  induction e generalizing p q with
  | refl => exact ⟨_, _, he.symm, .refl, .refl⟩
  | step g _ ih =>
    subst_vars
    cases g with
    | beta => exact (h ⟨_, .refl⟩).elim
    | app x y =>
      obtain ⟨u,v,rfl,hp,hq⟩ := ih (fun ⟨b,d⟩ => h ⟨b,.step x d⟩) rfl
      exact ⟨_,_,rfl,.step x hp,.step y hq⟩

theorem CanLam.back (e : Red p q) : CanLam q → CanLam p :=
  fun ⟨b,h⟩ => ⟨b,e.trans h⟩

theorem CanLam.forward (e : Red p q) : CanLam p → CanLam q := by
  rintro ⟨b,g⟩
  obtain ⟨_,d,k⟩ := e.join g
  obtain ⟨_,rfl,_⟩ := k.lam_inv
  exact ⟨_,d⟩

theorem app_not_lam (h : ¬ CanLam p) : ¬ CanLam (p ⬝ q) := by
  rintro ⟨b,e⟩
  obtain ⟨_,_,he,_⟩ := e.app_inv h
  cases he

theorem TopForm.preserve (h : TopForm p) (e : Red p q) : TopForm q := by
  cases p with
  | var => rw [e.var_inv]; trivial
  | lam => obtain ⟨_,rfl,_⟩ := e.lam_inv; trivial
  | app =>
    obtain ⟨_,_,rfl,g,_⟩ := e.app_inv h
    exact fun a => h (CanLam.back g a)

theorem Reaches.stable {P : T → Prop} (s : ∀ {x y}, P x → Red x y → P y)
    (e : Red p q) : Reaches P p ↔ Reaches P q := by
  constructor
  · rintro ⟨u,h,hu⟩
    obtain ⟨_,g,k⟩ := e.join h
    exact ⟨_,g,s hu k⟩
  · exact fun ⟨u,h,hu⟩ => ⟨u,e.trans h,hu⟩

theorem top_red (e : Red p q) : Top p ↔ Top q := Reaches.stable TopForm.preserve e

theorem root_iff : Root p ↔ ¬ Top p := by
  constructor
  · rintro h ⟨u,g,k⟩
    obtain ⟨_,_,e⟩ := h u g
    exact k.preserve e ⟨_,.refl⟩
  · intro h u e
    cases u with
    | var | lam => exact (h ⟨_,e,by trivial⟩).elim
    | app u v =>
      have : CanLam u := Classical.byContradiction fun hn => h ⟨_,e,hn⟩
      obtain ⟨b,d⟩ := this
      exact ⟨_,_,d.left v⟩

theorem root_red (e : Red p q) : Root p ↔ Root q := by
  rw [root_iff, root_iff, top_red e]

theorem Root.noLam (h : Root p) : ¬ CanLam p :=
  fun ⟨_,e⟩ => root_iff.mp h ⟨_,e,by trivial⟩

theorem Neutral.noLam (h : Neutral p) : ¬ CanLam p := by
  induction h with
  | var => rintro ⟨_,e⟩; cases e.var_inv
  | app _ ih => exact app_not_lam ih

theorem Neutral.preserve (h : Neutral p) (e : Red p q) : Neutral q := by
  induction h generalizing q with
  | var => rw [e.var_inv]; exact .var _
  | app d ih =>
    obtain ⟨_,_,rfl,g,_⟩ := e.app_inv d.noLam
    exact .app (ih g)

theorem weak_red (e : Red p q) : Weak p ↔ Weak q := by
  apply Reaches.stable _ e
  rintro x y (h | ⟨b,rfl⟩) g
  · exact .inl (h.preserve g)
  · obtain ⟨_,rfl,_⟩ := g.lam_inv
    exact .inr ⟨_,rfl⟩

variable {X : T → Prop}
theorem Active.noLam (h : Active X p) : ¬ CanLam p := by
  induction h with
  | root h => exact h.noLam
  | app _ _ ih => exact app_not_lam ih

theorem Active.notNeutral (h : Active X p) : ¬ Neutral p := by
  induction h with
  | root h =>
    intro g
    obtain ⟨_,_,e⟩ := h _ .refl
    cases g.preserve e with
    | app n => cases n
  | app _ _ ih => intro g; cases g with | app n => exact ih n

theorem Active.preserve (h : Active X p) (stable : ∀ {a b}, X a → Red a b → X b)
    (e : Red p q) : Active X q := by
  induction h generalizing q with
  | root d => exact .root ((root_red e).mp d)
  | app d x ih =>
    obtain ⟨_,_,rfl,g,k⟩ := e.app_inv d.noLam
    exact .app (ih g) (stable x k)

theorem ha_red (e : Red p q) : HA p ↔ HA q := by
  apply Reaches.stable _ e
  intro x y h g
  induction h generalizing y with
  | base d => exact .base (d.preserve (fun _ _ => trivial) g)
  | lam _ ih =>
    obtain ⟨_,rfl,k⟩ := g.lam_inv
    exact .lam (ih k)

theorem ha_lam : HA (.lam p) ↔ HA p := by
  constructor
  · rintro ⟨_,e,g⟩
    obtain ⟨_,rfl,k⟩ := e.lam_inv
    cases g with
    | base d => exact (d.noLam ⟨_,.refl⟩).elim
    | lam d => exact ⟨_,k,d⟩
  · exact fun ⟨_,e,g⟩ => ⟨_,e.lam,.lam g⟩

/-- Outermost (oldest) argument first. -/
inductive Floor : T → List T → Prop
  | root {p : T} : Root p → Floor p []
  | push {t p q : T} {l : List T} : Hs t (p ⬝ q) → Floor p l → Floor t (q :: l)

variable {l m : List T}

theorem Floor.noLam (h : Floor t l) : ¬ CanLam t := by
  induction h with
  | root d => exact d.noLam
  | push e _ ih => exact fun g => app_not_lam ih (CanLam.forward e.red g)

theorem Floor.prepend (h : Floor t l) (e : Hs p t) : Floor p l := by
  cases h with
  | root d => exact .root ((root_red e.red).mpr d)
  | push g f => exact .push (e.trans g) f

theorem Hs.compare (e : Hs p q) (g : Hs p r) : Hs q r ∨ Hs r q := by
  induction e with
  | refl => exact .inl g
  | step a b ih =>
    cases g with
    | refl => exact .inr (.step a b)
    | step d f => cases a.det d; exact ih f

theorem Hs.app_inv (e : Hs (p ⬝ q) t) (h : ¬ CanLam p) :
    ∃ u, t = u ⬝ q ∧ Hs p u := by
  generalize he : p ⬝ q = s at e
  induction e generalizing p with
  | refl => exact ⟨_,he.symm,.refl⟩
  | step g _ ih =>
    subst_vars
    cases g with
    | root => exact (h ⟨_,.refl⟩).elim
    | left d =>
      obtain ⟨_,rfl,k⟩ := ih (fun a => h (CanLam.back d.red a)) rfl
      exact ⟨_,rfl,.step d k⟩

theorem Floor.step (h : Floor t l) (a : H t p) : Floor p l := by
  induction h generalizing p with
  | root d => exact .root ((root_red a.red).mp d)
  | push e f ih =>
    cases e with
    | step b g => cases b.det a; exact .push g f
    | refl =>
      cases a with
      | root => exact (f.noLam ⟨_,.refl⟩).elim
      | left d => exact .push .refl (ih d)

theorem Floor.forward (h : Floor t l) (e : Hs t p) : Floor p l := by
  induction e with
  | refl => exact h
  | step d _ ih => exact ih (h.step d)

theorem Floor.unique (h : Floor t l) (g : Floor t m) : l = m := by
  induction h generalizing m with
  | root d =>
    cases g with
    | root => rfl
    | push e f => exact (root_iff.mp d ⟨_,e.red,f.noLam⟩).elim
  | push e f ih =>
    cases g with
    | root d => exact (root_iff.mp d ⟨_,e.red,f.noLam⟩).elim
    | push a b =>
      rcases e.compare a with d | d
      · obtain ⟨_,eq,k⟩ := d.app_inv f.noLam
        cases eq
        rw [ih (b.prepend k)]
      · obtain ⟨_,eq,k⟩ := d.app_inv b.noLam
        cases eq
        rw [ih (b.forward k)]

theorem floor_iff : SA X t ↔ ∃ l, Floor t l ∧ ∀ a ∈ l, Reaches X a := by
  constructor
  · rintro ⟨_,r,h⟩
    induction h generalizing t with
    | root d => exact ⟨[],.root ((root_red r).mpr d),by simp⟩
    | app _ x ih =>
      obtain ⟨_,e,z⟩ := r.factor
      cases z with
      | app a b =>
        obtain ⟨l,f,g⟩ := ih a.red
        refine ⟨_,.push e f,?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨⟨_,b,x⟩,g⟩
  · rintro ⟨_,f,h⟩
    induction f with
    | root d => exact ⟨_,.refl,.root d⟩
    | push e _ ih =>
      simp only [List.forall_mem_cons] at h
      obtain ⟨_,g,d⟩ := ih h.2
      obtain ⟨_,r,x⟩ := h.1
      exact ⟨_,e.red.trans (g.app r),.app d x⟩

theorem Floor.test (f : Floor t l) : SA X t ↔ ∀ a ∈ l, Reaches X a := by
  rw [floor_iff]
  exact ⟨fun ⟨_,g,h⟩ => g.unique f ▸ h,fun h => ⟨_,f,h⟩⟩

theorem sa_head (e : Hs p q) : SA X p ↔ SA X q := by
  rw [floor_iff,floor_iff]
  exact ⟨fun ⟨_,f,h⟩ => ⟨_,f.forward e,h⟩,fun ⟨_,f,h⟩ => ⟨_,f.prepend e,h⟩⟩

theorem ha_of_noLam (h : ¬ CanLam t) : HA t ↔ SA AnyArg t := by
  constructor
  · rintro ⟨_,e,g⟩
    cases g with
    | base d => exact ⟨_,e,d⟩
    | lam => exact (h ⟨_,e⟩).elim
  · exact fun ⟨_,e,g⟩ => ⟨_,e,.base g⟩

end Interaction
