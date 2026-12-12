import Interaction.Visit

namespace Interaction

variable {f g : Family} {i : Board} {l : List T}

theorem Form.floor (d : Form f) (h : Silent f) (e : Floor (f i) l) :
    ∃ L : List Family, (∀ a ∈ L, Form a) ∧ ∀ j, Floor (f j) (L.map (fun a => a j)) := by
  generalize he : f i = t at e
  induction e generalizing f with
  | root r =>
    refine ⟨[],by simp,fun j => .root (root_iff.mpr ?_)⟩
    intro hj
    exact root_iff.mp r (he ▸ d.top h hj i)
  | push a b ih =>
    subst_vars
    obtain ⟨g,eg,dg,k⟩ := d.sync h a
    obtain ⟨u,v,rfl,rfl,rfl,x,y⟩ := dg.app_inv (h.run k) eg
    obtain ⟨L,hL,t⟩ := ih x (h.run k).left rfl
    exact ⟨v :: L, List.forall_mem_cons.mpr ⟨y,hL⟩,fun j => .push (k j) (t j)⟩

def Passive (X : T → Prop) (f : Family) (L : List Family) :=
  (∀ a ∈ L, Form a) ∧
  (∀ j, Floor (f j) (L.map (fun a => a j))) ∧
  ∀ j, SA X (f j) ↔ ∀ a ∈ L, Reaches X (a j)

theorem Form.passive {X} (d : Form f) (h : Silent f) (e : SA X (f i)) :
    ∃ L, Passive X f L := by
  obtain ⟨_,u,_⟩ := floor_iff.mp e
  obtain ⟨L,v,w⟩ := d.floor h u
  refine ⟨L,v,w,fun j => ?_⟩
  rw [(w j).test]
  simp

theorem Form.strong (d : Form f) (h : Silent f) (e : SA AnyArg (f i)) (j) :
    SA AnyArg (f j) := by
  obtain ⟨_,_,_,w⟩ := d.passive h e
  exact (w j).mpr fun _ _ => ⟨_,.refl,trivial⟩

inductive Deep : Family → Nat → Prop
  | visit {f q} : Visit f q → Deep f q
  | openLam {f b : Family} {q} : AllHead f (fun j => .lam (b j)) → Deep b q → Deep f q

theorem Deep.drives {q} (d : Deep f q) : Drives (fun i => HA (f i)) q := by
  induction d with
  | visit v => exact v.drives .head
  | @openLam f b q k _ ih =>
    have e : (fun i => HA (f i)) = (fun i => HA (b i)) :=
      funext fun j => propext ((ha_red (k j).red).trans ha_lam)
    rw [e]
    exact ih

theorem Form.head (d : Form f) (h : ∀ q, ¬ Deep f q) (e : HA (f i)) (j) : HA (f j) := by
  obtain ⟨_,r,s⟩ := e
  induction s generalizing f with
  | base a =>
    obtain ⟨_,k,x⟩ := d.strong (fun q v => h q (.visit v)) ⟨_,r,a⟩ j
    exact ⟨_,k,.base x⟩
  | lam _ ih =>
    obtain ⟨b,db,k,t⟩ := d.liftLam (fun q v => h q (.visit v)) r
    exact (ha_red (k j).red).mpr (ha_lam.mpr (ih db (fun q v => h q (.openLam k v)) t))

def Fixed (P : Board → Prop) := ∀ i j, P i → P j

theorem first_visit (d : Form f) :
    (Fixed (fun i => Weak (f i)) ∨ ∃ q, Visit f q) ∧
    (Fixed (fun i => Top (f i)) ∨ ∃ q, Visit f q) ∧
    (Fixed (fun i => SA AnyArg (f i)) ∨ ∃ q, Visit f q) ∧
    (Fixed (fun i => HA (f i)) ∨ ∃ q, Deep f q) := by
  have low : Silent f ∨ ∃ q, Visit f q :=
    Classical.or_iff_not_imp_right.mpr fun h q v => h ⟨q,v⟩
  refine ⟨low.imp_left (fun h _ j e => d.weak h e j),
    low.imp_left (fun h _ j e => d.top h e j),
    low.imp_left (fun h _ j e => d.strong h e j),?_⟩
  exact Classical.or_iff_not_imp_right.mpr fun h _ j e => d.head (fun q v => h ⟨q,v⟩) e j

end Interaction
