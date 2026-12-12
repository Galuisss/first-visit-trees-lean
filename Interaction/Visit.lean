import Interaction.Programs

namespace Interaction
open T

abbrev AllHead (f g : Family) := ∀ i, Hs (f i) (g i)

inductive Visit : Family → Nat → Prop
  | here {q f} : Port q f → Visit f q
  | left {q f} (g : Family) : Visit f q → Visit (fun i => f i ⬝ g i) q
  | run {q f g} : AllHead f g → Visit g q → Visit f q

def Drives (P : Board → Prop) (q : Nat) :=
  (∃ a, ∀ i : Board, i q = a → P i) ∧ (∃ b, ∀ i : Board, i q = b → ¬ P i)

variable {f g : Family} {q : Nat} {i : Board} {p : T}

theorem Visit.stack (h : Visit f q) :
    ∃ l : List Family, ∀ i c, T.Closed c → i q = quoteTerm c →
      Hs (f i) (spine c (l.map (fun u => u i))) := by
  induction h with
  | here e =>
    refine ⟨[],fun i c hc hi => ?_⟩
    rw [e i c hc hi]
    exact .refl
  | left g _ ih =>
    obtain ⟨l,e⟩ := ih
    refine ⟨l ++ [g],fun i c hc hi => ?_⟩
    rw [List.map_append,spine_append]
    exact (e i c hc hi).left _
  | run a _ ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨l,fun i c hc hi => (a i).trans (e i c hc hi)⟩

theorem Visit.drives (h : Visit f q) (m : Mode) : Drives (fun i => m.obs (f i)) q := by
  obtain ⟨l,e⟩ := h.stack
  have run (i : Board) (c : T) (hc : c.Closed) (hi : i q = quoteTerm (pad l.length c)) :
      m.obs (f i) ↔ m.obs c := by
    apply m.run
    refine (e i _ (pad_closed hc _) hi).trans ?_
    simpa only [List.length_map] using pad_run hc (l.map (fun u => u i))
  obtain ⟨a,b,x,y⟩ := m.probes
  exact ⟨⟨_,fun i hi => (run i _ a hi).mpr x⟩,⟨_,fun i hi g => y ((run i _ b hi).mp g)⟩⟩

def Silent (f : Family) := ∀ q, ¬ Visit f q

theorem Silent.left (h : Silent (fun i => f i ⬝ g i)) : Silent f :=
  fun q v => h q (.left _ v)

theorem Silent.run (h : Silent f) (e : AllHead f g) : Silent g :=
  fun q v => h q (.run e v)

theorem Form.lam_inv (d : Form f) (h : Silent f) (e : f i = T.lam p) :
    ∃ b : Family, f = (fun i => T.lam (b i)) ∧ b i = p ∧ Form b := by
  cases d with
  | @port q _ a => exact (h q (.here a)).elim
  | lam a => exact ⟨_,rfl,T.lam.inj e,a⟩
  | var | app => cases e

theorem Form.app_inv {a b : T} (d : Form f) (h : Silent f) (e : f i = a ⬝ b) :
    ∃ u v : Family, f = (fun i => u i ⬝ v i) ∧ u i = a ∧ v i = b ∧ Form u ∧ Form v := by
  cases d with
  | @port q _ x => exact (h q (.here x)).elim
  | app x y => exact ⟨_,_,rfl,(T.app.inj e).1,(T.app.inj e).2,x,y⟩
  | var | lam => cases e

theorem Form.step (d : Form f) (h : Silent f) (e : H (f i) p) :
    ∃ g : Family, g i = p ∧ Form g ∧ AllHead f g := by
  generalize he : f i = t at e
  induction e generalizing f with
  | root =>
    obtain ⟨u,v,rfl,hu,rfl,x,y⟩ := d.app_inv h he
    obtain ⟨b,rfl,rfl,z⟩ := x.lam_inv h.left hu
    exact ⟨_,rfl,z.inst y,fun _ => H.hs .root⟩
  | left _ ih =>
    obtain ⟨u,v,rfl,hu,rfl,x,y⟩ := d.app_inv h he
    obtain ⟨w,rfl,z,g⟩ := ih x h.left hu
    exact ⟨_,rfl,.app z y,fun j => (g j).left _⟩

theorem Form.sync (d : Form f) (h : Silent f) (e : Hs (f i) p) :
    ∃ g : Family, g i = p ∧ Form g ∧ AllHead f g := by
  generalize he : f i = t at e
  induction e generalizing f with
  | refl => exact ⟨f,he,d,fun _ => .refl⟩
  | step a _ ih =>
    subst_vars
    obtain ⟨u,hu,x,g⟩ := d.step h a
    obtain ⟨w,rfl,z,k⟩ := ih x (h.run g) hu
    exact ⟨_,rfl,z,fun j => (g j).trans (k j)⟩

theorem Form.liftLam (d : Form f) (h : Silent f) (e : Red (f i) (.lam p)) :
    ∃ b : Family, Form b ∧ AllHead f (fun j => T.lam (b j)) ∧ Red (b i) p := by
  obtain ⟨_,x,y⟩ := e.head_lam
  obtain ⟨g,eg,dg,k⟩ := d.sync h x
  obtain ⟨u,rfl,rfl,du⟩ := dg.lam_inv (h.run k) eg
  exact ⟨_,du,k,y⟩

theorem Form.can (d : Form f) (h : Silent f) (e : CanLam (f i)) (j) : CanLam (f j) := by
  obtain ⟨_,r⟩ := e
  obtain ⟨_,_,k,_⟩ := d.liftLam h r
  exact ⟨_,(k j).red⟩

theorem Form.top (d : Form f) (h : Silent f) (e : Top (f i)) (j) : Top (f j) := by
  obtain ⟨t,r,s⟩ := e
  obtain ⟨_,a,z⟩ := r.factor
  obtain ⟨g,eg,dg,k⟩ := d.sync h a
  have hg := h.run k
  refine ⟨_,(k j).red,?_⟩
  cases z with
  | var =>
    cases dg with
    | @port q _ x => exact (hg q (.here x)).elim
    | var => trivial
    | lam | app => cases eg
  | lam =>
    obtain ⟨_,rfl,_⟩ := dg.lam_inv hg eg
    trivial
  | app part _ =>
    obtain ⟨u,v,rfl,rfl,rfl,x,y⟩ := dg.app_inv hg eg
    exact fun hj => s (CanLam.forward part.red (x.can hg.left hj i))

theorem Form.neutral (d : Form f) (h : Silent f) (e : Red (f i) p) (n : Neutral p) (j) :
    ∃ t, Red (f j) t ∧ Neutral t := by
  induction n generalizing f with
  | var =>
    obtain ⟨g,eg,dg,k⟩ := d.sync h e.head_var
    refine ⟨_,(k j).red,?_⟩
    cases dg with
    | @port q _ x => exact (h.run k q (.here x)).elim
    | var => exact .var _
    | lam | app => cases eg
  | app _ ih =>
    obtain ⟨_,a,z⟩ := e.factor
    obtain ⟨g,eg,dg,k⟩ := d.sync h a
    cases z with
    | app b _ =>
      obtain ⟨u,v,rfl,rfl,rfl,x,y⟩ := dg.app_inv (h.run k) eg
      obtain ⟨_,r,s⟩ := ih x (h.run k).left b.red
      exact ⟨_,(k j).red.trans (r.left _),.app s⟩

theorem Form.weak (d : Form f) (h : Silent f) (e : Weak (f i)) (j) : Weak (f j) := by
  rcases e with ⟨_,r,s | ⟨b,rfl⟩⟩
  · obtain ⟨_,g,n⟩ := d.neutral h r s j
    exact ⟨_,g,.inl n⟩
  · obtain ⟨_,g⟩ := d.can h ⟨_,r⟩ j
    exact ⟨_,g,.inr ⟨_,rfl⟩⟩

end Interaction
