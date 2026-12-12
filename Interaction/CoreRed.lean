import Interaction.CoreSyntax

namespace Interaction

variable {p p' q q' b b' u u' v t a : T} {i n : Nat}

theorem Par.refl (p : T) : Par p p := by
  induction p with
  | var => exact .var
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k

theorem Par.red (h : Par p q) : Red p q := .single h

theorem Par.ren (h : Par p q) (f : Nat → Nat) : Par (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ _) (ih₂ _)
  | beta _ _ ih₁ ih₂ =>
    rw [T.ren_inst]
    exact .beta (ih₁ _) (ih₂ _)

theorem Par.sub₂ (h : Par p q) {s r : Nat → T} (e : ∀ i, Par (s i) (r i)) :
    Par (p.sub s) (q.sub r) := by
  have lift : ∀ {s r : Nat → T}, (∀ i, Par (s i) (r i)) → ∀ i, Par (up s i) (up r i) := by
    intro s r d i
    cases i with
    | zero => exact .var
    | succ j => exact (d j).ren _
  induction h generalizing s r with
  | var => exact e _
  | lam _ ih => exact .lam (ih (lift e))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ e) (ih₂ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.sub_inst]
    exact .beta (ih₁ (lift e)) (ih₂ e)

theorem Par.sub (h : Par p q) (s : Nat → T) : Par (p.sub s) (q.sub s) :=
  h.sub₂ fun _ => .refl _

theorem Par.inst (h : Par b b') (g : Par u u') : Par (b.inst u) (b'.inst u') := by
  apply h.sub₂ (s := ext u T.var) (r := ext u' T.var)
  intro i
  cases i
  · exact g
  · exact .var

theorem Par.scoped (h : Par p q) (e : p.Scoped n) : q.Scoped n := by
  induction h generalizing n with
  | var => exact e
  | lam _ ih => exact ih (n := n+1) e
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ e.1, ih₂ e.2⟩
  | beta _ _ ih₁ ih₂ => exact (ih₁ (n := n+1) e.1).inst (ih₂ e.2)
theorem Par.closed (h : Par p q) (e : p.Closed) : q.Closed := h.scoped e

def T.dev : T → T
  | .var i => .var i
  | .lam b => .lam b.dev
  | .app (.lam b) u => b.dev.inst u.dev
  | .app p q => p.dev ⬝ q.dev

theorem Par.triangle (h : Par p q) : Par q p.dev := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | @app p p' q q' hp hq ih₁ ih₂ =>
    cases p with
    | var => exact .app ih₁ ih₂
    | app => exact .app ih₁ ih₂
    | lam =>
      cases hp
      cases ih₁ with
      | lam h => exact .beta h ih₂
  | beta _ _ ih₁ ih₂ => exact ih₁.inst ih₂

theorem Par.diamond (h : Par p q) (g : Par p u) : ∃ t, Par q t ∧ Par u t := by
  exact ⟨_, h.triangle, g.triangle⟩

theorem H.par (h : H p q) : Par p q := by
  induction h with
  | root => exact .beta (.refl _) (.refl _)
  | left _ ih => exact .app ih (.refl _)
theorem H.red (h : H p q) : Red p q := h.par.red
theorem H.hs (h : H p q) : Hs p q := .single h
theorem H.closed (h : H p q) (e : p.Closed) : q.Closed := h.par.closed e
theorem H.scoped (h : H p q) (e : p.Scoped n) : q.Scoped n := h.par.scoped e
theorem H.ren (h : H p q) (f : Nat → Nat) : H (p.ren f) (q.ren f) := by
  induction h with
  | root => rw [T.ren_inst]; exact .root
  | left _ ih => exact .left ih
theorem H.sub (h : H p q) (s : Nat → T) : H (p.sub s) (q.sub s) := by
  induction h with
  | root => rw [T.sub_inst]; exact .root
  | left _ ih => exact .left ih
theorem H.det (h : H p q) (g : H p u) : q = u := by
  induction h generalizing u with
  | root =>
    cases g with
    | root => rfl
    | left e => cases e
  | left h ih =>
    cases g with
    | root => cases h
    | left e => rw [ih e]
theorem H.spine (h : H p q) (args : List T) : H (spine p args) (spine q args) := by
  induction args generalizing p q with
  | nil => exact h
  | cons _ _ ih => exact ih (.left h)

theorem Hs.red (h : Hs p q) : Red p q := h.map id (fun e => H.par e)
theorem Hs.ren (h : Hs p q) (f : Nat → Nat) : Hs (p.ren f) (q.ren f) :=
  h.map (T.ren f) (fun e => e.ren f)
theorem Hs.sub (h : Hs p q) (s : Nat → T) : Hs (p.sub s) (q.sub s) :=
  h.map (T.sub s) (fun e => e.sub s)
theorem Hs.left (h : Hs p q) (a : T) : Hs (p ⬝ a) (q ⬝ a) :=
  h.map (· ⬝ a) (fun e => .left e)
theorem Hs.spine (h : Hs p q) (args : List T) : Hs (spine p args) (spine q args) :=
  h.map (Interaction.spine · args) (fun e => e.spine args)

theorem Red.ren (h : Red p q) (f : Nat → Nat) : Red (p.ren f) (q.ren f) :=
  h.map (T.ren f) (fun e => e.ren f)
theorem Red.sub (h : Red p q) (s : Nat → T) : Red (p.sub s) (q.sub s) :=
  h.map (T.sub s) (fun e => e.sub s)
theorem Red.lam (h : Red p q) : Red (.lam p) (.lam q) := h.map T.lam (fun e => .lam e)
theorem Red.left (h : Red p q) (a : T) : Red (p ⬝ a) (q ⬝ a) :=
  h.map (· ⬝ a) (fun e => .app e (.refl _))
theorem Red.right (h : Red p q) (a : T) : Red (a ⬝ p) (a ⬝ q) :=
  h.map (a ⬝ ·) (fun e => .app (.refl _) e)
theorem Red.app (h : Red p p') (g : Red q q') : Red (p ⬝ q) (p' ⬝ q') :=
  (h.left q).trans (g.right p')
theorem Red.beta (b u : T) : Red (.lam b ⬝ u) (b.inst u) := H.root.red

theorem Red.sub₂ (h : Red p q) {s r : Nat → T} (e : ∀ i, Red (s i) (r i)) :
    Red (p.sub s) (q.sub r) := by
  apply (h.sub s).trans
  clear h
  induction q generalizing s r with
  | var i => exact e i
  | lam _ ih =>
    apply Red.lam
    apply ih (s := up s) (r := up r)
    intro j
    cases j with
    | zero => exact .refl
    | succ j => exact (e j).ren _
  | app _ _ ih₁ ih₂ => exact Red.app (ih₁ e) (ih₂ e)

theorem Red.inst (h : Red b b') (g : Red u u') : Red (b.inst u) (b'.inst u') := by
  apply h.sub₂ (s := ext u T.var) (r := ext u' T.var)
  intro j
  cases j
  · exact g
  · exact .refl

theorem Red.spine (h : Red p q) (args : List T) : Red (spine p args) (spine q args) := by
  induction args generalizing p q with
  | nil => exact h
  | cons a _ ih => exact ih (h.left a)

theorem Red.scoped (h : Red p q) (e : p.Scoped n) : q.Scoped n := by
  induction h with
  | refl => exact e
  | step f _ ih => exact ih (f.scoped e)
theorem Red.closed (h : Red p q) (e : p.Closed) : q.Closed := h.scoped e
theorem Hs.closed (h : Hs p q) (e : p.Closed) : q.Closed := h.red.closed e
theorem Hs.scoped (h : Hs p q) (e : p.Scoped n) : q.Scoped n := h.red.scoped e

theorem Red.strip (h : Red p q) (g : Par p u) : ∃ t, Red u t ∧ Par q t := by
  induction h generalizing u with
  | refl => exact ⟨u, .refl, g⟩
  | step e _ ih =>
    obtain ⟨w, hw, hu⟩ := e.diamond g
    obtain ⟨z, hz, hw'⟩ := ih hw
    exact ⟨z, .step hu hz, hw'⟩

theorem Red.join (h : Red p q) (g : Red p u) : ∃ t, Red q t ∧ Red u t := by
  induction h generalizing u with
  | refl => exact ⟨_, g, .refl⟩
  | step e _ ih =>
    obtain ⟨w, hw, hu⟩ := g.strip e
    obtain ⟨z, hz, hw'⟩ := ih hw
    exact ⟨z, hz, .step hu hw'⟩
theorem Red.eqv (h : Red p q) : p ≋ q := ⟨q, h, .refl⟩
theorem Par.eqv (h : Par p q) : p ≋ q := h.red.eqv
theorem H.eqv (h : H p q) : p ≋ q := h.red.eqv
theorem Hs.eqv (h : Hs p q) : p ≋ q := h.red.eqv

@[refl] theorem BEqv.refl (p : T) : p ≋ p := ⟨p, .refl, .refl⟩
@[symm] theorem BEqv.symm (h : p ≋ q) : q ≋ p := by
  obtain ⟨z, hp, hq⟩ := h
  exact ⟨z, hq, hp⟩
theorem BEqv.trans (h : p ≋ q) (g : q ≋ t) : p ≋ t := by
  obtain ⟨a, hp, ha⟩ := h
  obtain ⟨b, hb, ht⟩ := g
  obtain ⟨z, h₁, h₂⟩ := ha.join hb
  exact ⟨z, hp.trans h₁, ht.trans h₂⟩
instance : Trans BEqv BEqv BEqv := ⟨BEqv.trans⟩

theorem BEqv.lam (h : p ≋ q) : T.lam p ≋ T.lam q := by
  obtain ⟨z, hp, hq⟩ := h
  exact ⟨_, hp.lam, hq.lam⟩
theorem BEqv.app (h : p ≋ p') (g : q ≋ q') : p ⬝ q ≋ p' ⬝ q' := by
  obtain ⟨z, hp, hp'⟩ := h
  obtain ⟨w, hq, hq'⟩ := g
  exact ⟨_, hp.app hq, hp'.app hq'⟩
theorem BEqv.left (h : p ≋ q) (a : T) : p ⬝ a ≋ q ⬝ a := h.app (.refl _)
theorem BEqv.right (h : p ≋ q) (a : T) : a ⬝ p ≋ a ⬝ q := (.refl _ : a ≋ a) |>.app h
theorem BEqv.ren (h : p ≋ q) (f : Nat → Nat) : p.ren f ≋ q.ren f := by
  obtain ⟨z, hp, hq⟩ := h
  exact ⟨_, hp.ren f, hq.ren f⟩
theorem BEqv.sub (h : p ≋ q) (s : Nat → T) : p.sub s ≋ q.sub s := by
  obtain ⟨z, hp, hq⟩ := h
  exact ⟨_, hp.sub s, hq.sub s⟩
theorem BEqv.sub₂ (h : p ≋ q) {s r : Nat → T} (e : ∀ i, s i ≋ r i) :
    p.sub s ≋ q.sub r := by
  apply (h.sub s).trans
  clear h
  induction q generalizing s r with
  | var i => exact e i
  | lam _ ih =>
    apply BEqv.lam
    apply ih (s := up s) (r := up r)
    intro j
    cases j with
    | zero => exact .refl _
    | succ j => exact (e j).ren _
  | app _ _ ih₁ ih₂ => exact (ih₁ e).app (ih₂ e)
theorem BEqv.inst (h : b ≋ b') (g : u ≋ u') : b.inst u ≋ b'.inst u' := by
  obtain ⟨z, hb, hb'⟩ := h
  obtain ⟨w, hu, hu'⟩ := g
  exact ⟨_, hb.inst hu, hb'.inst hu'⟩
theorem BEqv.spine (h : p ≋ q) (args : List T) : spine p args ≋ spine q args := by
  obtain ⟨z, hp, hq⟩ := h
  exact ⟨_, hp.spine args, hq.spine args⟩
theorem Red.var_inv (h : Red (.var i) t) : t = .var i := by
  generalize he : T.var i = p at h
  induction h with
  | refl => rfl
  | step d _ ih =>
    subst_vars
    cases d
    exact ih rfl
theorem Red.lam_inv (h : Red (.lam b) t) : ∃ b', t = .lam b' ∧ Red b b' := by
  generalize he : T.lam b = p at h
  induction h generalizing b with
  | refl => exact ⟨_, he.symm, .refl⟩
  | step d _ ih =>
    subst_vars
    cases d with
    | lam e =>
      obtain ⟨z, he, hz⟩ := ih rfl
      exact ⟨z, he, .step e hz⟩
theorem Par.spine_inv {args : List T} (h : Par (Interaction.spine p args) t)
    (e : ∀ b, p ≠ .lam b) :
    ∃ q vs, Par p q ∧ t = Interaction.spine q vs ∧ vs.length = args.length := by
  induction args generalizing p with
  | nil => exact ⟨t, [], h, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨q, vs, d, rfl, hlen⟩ := ih (p := p ⬝ a) h (by intro b g; cases g)
    cases d with
    | beta => exact (e _ rfl).elim
    | app hp ha => exact ⟨_, _ :: vs, hp, rfl, congrArg Nat.succ hlen⟩

theorem Red.neutral_inv (h : Red (Interaction.spine (.var i) args) t) :
    ∃ vs, t = Interaction.spine (.var i) vs ∧ vs.length = args.length := by
  generalize he : Interaction.spine (.var i) args = p at h
  induction h generalizing args with
  | refl => exact ⟨_, he.symm, rfl⟩
  | step d _ ih =>
    subst_vars
    obtain ⟨q, vs, dh, hq, hlen⟩ := d.spine_inv (by intro b e; cases e)
    cases dh
    obtain ⟨ys, hy, hlen'⟩ := ih hq.symm
    exact ⟨ys, hy, hlen'.trans hlen⟩
theorem Red.var_app_inv (h : Red (.var i ⬝ p) t) :
    ∃ v, t = .var i ⬝ v ∧ Red p v := by
  generalize he : T.var i ⬝ p = q at h
  induction h generalizing p with
  | refl => exact ⟨_, he.symm, .refl⟩
  | step d _ ih =>
    subst_vars
    cases d with
    | app a b =>
      cases a
      obtain ⟨v, hv, hred⟩ := ih rfl
      exact ⟨v, hv, .step b hred⟩
end Interaction
