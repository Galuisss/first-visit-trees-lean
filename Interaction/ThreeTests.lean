import Interaction.Arity

namespace Interaction

variable {X : T → Prop} {t u : T} {f : Family} {q k : Nat}

/-- The third test runs the whole completed program with one extra argument. -/
def Three (X : T → Prop) (f : Family) (q k : Nat) :=
  SA X (f (tryDepth q k)) ∧ ¬ SA X (f (tryDepth q (k+1))) ∧
  SA X (f (tryDepth q (k+1)) ⬝ ident)

theorem Floor.drop {l} (d : Floor t l) (h : SA X (t ⬝ u)) : SA X t := by
  have pushed : Floor (t ⬝ u) (u :: l) := .push .refl d
  exact d.test.mpr (fun a g => pushed.test.mp h a (List.mem_cons_of_mem _ g))

theorem padded_floor {m} (l : List T) (le : m ≤ l.length) :
    ∃ s, Floor (spine (pad m loop) l) s := by
  induction m generalizing l with
  | zero =>
    obtain ⟨s,d,_⟩ := (floor_iff (X := AnyArg) (t := spine loop l)).mp ⟨_,.refl,loop_stack l⟩
    exact ⟨_,d⟩
  | succ m ih =>
    cases l with
    | nil => cases le
    | cons a l =>
      obtain ⟨s,d⟩ := ih l (Nat.le_of_succ_le_succ le)
      have e : H (pad (m+1) loop ⬝ a) (pad m loop) := by
        simpa only [pad,(pad_closed loop_closed m).inst] using
          (H.root (b := pad m loop) (u := a))
      exact ⟨s,d.prepend (e.spine l).hs⟩

theorem AtDepth.three (h : AtDepth f q k) (X) : Three X f q k := by
  obtain ⟨a,b,c⟩ := h.detect X
  refine ⟨b,c _ (Nat.lt_succ_self k),?_⟩
  obtain ⟨l,rfl,g⟩ := h
  let i := tryDepth q (l.length+1)
  let L := l.map (fun u => u i)
  have e := g i _ (pad_closed loop_closed (l.length+1)) (ite_eq_left rfl)
  have stop : Hs (spine (pad (l.length+1) loop) L ⬝ ident) loop := by
    simpa only [L,List.length_append,List.length_map,List.length_cons,List.length_nil,
      spine_append,spine] using pad_run loop_closed (L ++ [ident])
  exact ⟨_,(e.red.left ident).trans stop.red,.root loop_root⟩

theorem three_tests (X : T → Prop) (d : Form f) (q k : Nat) :
    Three X f q k ↔ Visit f q ∧ AtDepth f q k := by
  refine ⟨?_,fun h => h.2.three X⟩
  rintro ⟨yes,no,extra⟩
  have never {l} (b : Floor (f (tryDepth q (k+1))) l) : False := no (b.drop extra)
  have ask : ∃ r, Visit f r := by
    apply Classical.byContradiction
    intro h
    obtain ⟨_,_,w,_⟩ := d.passive (fun r v => h ⟨r,v⟩) yes
    exact never (w _)
  obtain ⟨r,v⟩ := ask
  obtain ⟨l,g⟩ := v.stack
  have eq : r = q := by
    apply Classical.byContradiction
    intro ne
    have a := g (tryDepth q k) beast beast_closed (ite_eq_right ne)
    exact no_active ⟨_,a.red.trans (((beast_stack _).red).trans unfold_beast.red)⟩ yes
  subst r
  have dep : AtDepth f q l.length := ⟨l,rfl,g⟩
  have lower : k ≤ l.length :=
    Nat.le_of_not_gt (fun e => (dep.detect X).2.2 k e yes)
  have upper : l.length ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have a := g (tryDepth q (k+1)) _ (pad_closed loop_closed (k+1)) (ite_eq_left rfl)
    have b := padded_floor (m := k+1) (l.map (fun u => u (tryDepth q (k+1))))
      (by simpa)
    obtain ⟨_,w⟩ := b
    exact never (w.prepend a)
  exact ⟨v,l,Nat.le_antisymm upper lower,g⟩

/-- Use the root for the extended test, even at an interior address.
    E assembles the partially filled program from its remaining slots. -/
theorem response_depth {M N : T} (X : T → Prop)
    (h : response (.active X) M = response (.active X) N)
    (E : Board → Code) (q k : Nat)
    (a : Form (fun i => (E i).read M id)) (b : Form (fun i => (E i).read N id)) :
    (Visit (fun i => (E i).read M id) q ∧ AtDepth (fun i => (E i).read M id) q k) ↔
    (Visit (fun i => (E i).read N id) q ∧ AtDepth (fun i => (E i).read N id) q k) := by
  have same := many_iff.mp ((tlca18 _ _ _).mpr h)
  rw [← three_tests X a,← three_tests X b]
  unfold Three
  apply and_congr (same _)
  apply and_congr (not_congr (same _))
  simpa only [Mode.obs,Code.read,read_quote] using
    same (.ap (E (tryDepth q (k+1))) (quoteTerm ident))

def passiveSlot (q : Nat) (i : Board) := loop ⬝ (i q).read ident id

theorem local_counterexample (q : Nat) :
    Silent (passiveSlot q) ∧
    Detected (fun i => SA (· = loop) (passiveSlot q i)) q 0 := by
  constructor
  · intro r v
    have h := (v.scout r).1.mpr rfl
    exact (loop_stack [_]).noWeak h
  · have fail {t} (e : CanLam t) : ¬ Reaches (· = loop) t := by
      rintro ⟨_,g,rfl⟩
      exact loop_root.noLam (CanLam.forward g e)
    unfold Detected
    simp only [passiveSlot,allBeast,tryDepth,put,ite_true,read_quote,channel]
    refine ⟨fail ⟨_,unfold_beast.red⟩,⟨_,.refl,rfl⟩,?_⟩
    intro m h
    exact fail (too_many [] h)

end Interaction
