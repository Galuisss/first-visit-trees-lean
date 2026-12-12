import Interaction.Scout
import Interaction.Stack

namespace Interaction
open T

def Dark (c : T) := ∀ (l : List T) (t : T), Normal t → ¬ Red (spine c l) t
def DarkBoard (i : Board) := ∀ q, ∃ c, T.Closed c ∧ Dark c ∧ i q = quoteTerm c

variable {t p : T} {f : Family} {i : Board} {X : T → Prop} {q : Nat}

theorem Normal.weak (nt : Normal t) : WeakForm t := by
  cases nt with
  | var => exact .inl (.var _)
  | lam => exact .inr ⟨_,rfl⟩
  | app h => exact .inl (.app h)

theorem dark_loop : Dark loop :=
  fun l _ nt e => (loop_stack l).noWeak ⟨_,e,nt.weak⟩

theorem Red.beast_absurd (nt : Normal t) (e : Red beast t) : False := by
  induction nt with
  | var => exact (Neutral.var _).noLam (CanLam.forward e ⟨_,unfold_beast.red⟩)
  | app n => exact (Neutral.app n).noLam (CanLam.forward e ⟨_,unfold_beast.red⟩)
  | lam d ih =>
    obtain ⟨_,eq,h⟩ := ((Normal.lam d).after unfold_beast.red e).lam_inv
    cases eq
    exact ih h

theorem dark_beast : Dark beast :=
  fun l _ d e => Red.beast_absurd d (d.after (beast_stack l).red e)

theorem dark_pad (k) : Dark (pad k loop) := by
  induction k with
  | zero => exact dark_loop
  | succ k ih =>
    intro l t d e
    cases l with
    | nil =>
      obtain ⟨_,rfl,h⟩ := Red.lam_inv e
      cases d with
      | lam n => exact ih [] _ n h
    | cons a l =>
      have h : Red (pad (k+1) loop ⬝ a) (pad k loop) := by
        simpa only [pad,(pad_closed loop_closed k).inst] using Red.beta (pad k loop) a
      exact ih l _ d (d.after (h.spine l) e)

theorem DarkBoard.quiet (b : DarkBoard i) (d : Normal t) (e : Red (f i) t) : Silent f := by
  intro r v
  obtain ⟨l,k⟩ := v.stack
  obtain ⟨_,c,x,y⟩ := b r
  exact x _ _ d (d.after (k i _ c y).red e)

theorem Form.normal (a : Form f) (b : DarkBoard i) (d : Normal t)
    (e : Red (f i) t) (j) : Red (f j) t := by
  induction d generalizing f with
  | var r =>
    have h := b.quiet (.var r) e
    obtain ⟨g,eq,z,k⟩ := a.sync h e.head_var
    cases z with
    | @port q _ v => exact (h.run k q (.here v)).elim
    | var => cases eq; exact (k j).red
    | lam | app => cases eq
  | lam d ih =>
    obtain ⟨_,x,y,z⟩ := a.liftLam (b.quiet (.lam d) e) e
    exact (y j).red.trans (ih x z).lam
  | app n u v x y =>
    have h := b.quiet (.app n u v) e
    obtain ⟨_,step,r⟩ := e.factor
    obtain ⟨_,eq,z,k⟩ := a.sync h step
    cases r with
    | app g w =>
      obtain ⟨_,_,rfl,rfl,rfl,dx,dy⟩ := z.app_inv (h.run k) eq
      exact (k j).red.trans ((x dx g.red).app (y dy w))

theorem passive_forces (normal : ∀ t, X t → Normal t) (d : Form f) (h : Silent f)
    (b : DarkBoard i) (e : SA X (f i)) (j) : SA X (f j) := by
  obtain ⟨_,a,_,k⟩ := d.passive h e
  apply (k j).mpr
  intro u hu
  obtain ⟨t,r,x⟩ := (k i).mp e u hu
  exact ⟨_,(a u hu).normal b (normal t x) r j,x⟩

def allBeast : Board := fun _ => quoteTerm beast
def tryDepth (q n : Nat) := put allBeast q (quoteTerm (pad n loop))

theorem dark_trial (q n) : DarkBoard (tryDepth q n) := by
  intro r
  by_cases e : r = q
  · exact ⟨_,pad_closed loop_closed n,dark_pad n,ite_eq_left e⟩
  · exact ⟨_,beast_closed,dark_beast,ite_eq_right e⟩

def Detected (P : Test) (q k : Nat) :=
  ¬ P allBeast ∧ P (tryDepth q k) ∧ ∀ m, k < m → ¬ P (tryDepth q m)

def AtDepth (f : Family) (q k : Nat) :=
  ∃ l : List Family, l.length = k ∧ ∀ i c, T.Closed c → i q = quoteTerm c →
    Hs (f i) (spine c (l.map (fun u => u i)))

theorem too_many {n : Nat} (l : List T) (e : l.length < n) :
    CanLam (spine (pad n loop) l) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => cases e
    | succ => exact ⟨_,.refl⟩
  | cons a l ih =>
    cases n with
    | zero => cases e
    | succ n =>
      have h : Red (pad (n+1) loop ⬝ a) (pad n loop) := by
        simpa only [pad,(pad_closed loop_closed n).inst] using Red.beta (pad n loop) a
      exact CanLam.back (h.spine l) (ih (Nat.lt_of_succ_lt_succ e))

theorem no_active (h : CanLam t) : ¬ SA X t :=
  fun ⟨_,e,d⟩ => d.noLam (CanLam.forward e h)

theorem AtDepth.detect {k} (h : AtDepth f q k) (X) : Detected (fun i => SA X (f i)) q k := by
  obtain ⟨l,rfl,g⟩ := h
  refine ⟨?_,?_,?_⟩
  · have a := g allBeast beast beast_closed rfl
    exact no_active ⟨_,a.red.trans (((beast_stack _).red).trans unfold_beast.red)⟩
  · have a := g (tryDepth q l.length) _ (pad_closed loop_closed l.length) (ite_eq_left rfl)
    apply (sa_head a).mpr
    have r := pad_run loop_closed (l.map (fun u => u (tryDepth q l.length)))
    rw [List.length_map] at r
    exact ⟨_,r.red,.root loop_root⟩
  · intro m hm
    have a := g (tryDepth q m) _ (pad_closed loop_closed m) (ite_eq_left rfl)
    exact no_active (CanLam.back a.red (too_many _ (by simpa)))

theorem arity (normal : ∀ t, X t → Normal t) (d : Form f) (k : Nat) :
    Detected (fun i => SA X (f i)) q k ↔ Visit f q ∧ AtDepth f q k := by
  refine ⟨?_,fun h => h.2.detect X⟩
  intro h
  have someVisit : ∃ r, Visit f r := Classical.byContradiction fun hn =>
    h.1 (passive_forces normal d (fun r v => hn ⟨r,v⟩) (dark_trial q k) h.2.1 _)
  obtain ⟨r,v⟩ := someVisit
  obtain ⟨l,g⟩ := v.stack
  have eq : r = q := by
    apply Classical.byContradiction
    intro ne
    have a := g (tryDepth q k) beast beast_closed (ite_eq_right ne)
    exact no_active ⟨_,a.red.trans (((beast_stack _).red).trans unfold_beast.red)⟩ h.2.1
  subst r
  have a : AtDepth f q l.length := ⟨l,rfl,g⟩
  have b := a.detect X
  have len : l.length = k := Nat.le_antisymm
    (Nat.le_of_not_gt (fun z => h.2.2 _ z b.2.1))
    (Nat.le_of_not_gt (fun z => b.2.2 _ z h.2.1))
  exact ⟨v,l,len,g⟩

end Interaction
