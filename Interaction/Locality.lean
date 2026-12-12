import Interaction.ThreeTests

namespace Interaction.Locality

/-- Least fixed point of relative strong activity, by intersection. -/
def X (t : T) := ∀ A : T → Prop, (∀ p, SA A p → A p) → A t

theorem mono {A B : T → Prop} (h : ∀ t, A t → B t) {t} (s : SA A t) : SA B t := by
  obtain ⟨u,e,d⟩ := s
  refine ⟨_,e,?_⟩
  clear e
  induction d with
  | root r => exact .root r
  | app _ a ih => exact .app ih (h _ a)

theorem closed (t : T) (s : SA X t) : X t :=
  fun A a => a t (mono (fun _ h => h A a) s)

theorem fixed (t : T) : SA X t ↔ X t :=
  ⟨closed t,fun h => h (SA X) (fun _ => mono closed)⟩

theorem backward (t : T) : Reaches X t ↔ X t := by
  constructor
  · rintro ⟨u,e,g⟩
    obtain ⟨_,a,d⟩ := (fixed u).mpr g
    exact closed _ ⟨_,e.trans a,d⟩
  · exact fun h => ⟨_,.refl,h⟩

noncomputable def observe (f : Family) (n : Nat) := tree (fun i => SA X (f i)) n

def input (i : Board) := (i 2).read ident id

theorem passive : Silent (fun i => loop ⬝ input i) := (local_counterexample 2).1

def applied (i : Board) :=
  ident ⬝ (ident ⬝ (ident ⬝ (ident ⬝ ident))) ⬝ input i

theorem applied_run : AllHead applied input := by
  intro i
  iterate 4 apply Steps.step (H.left (delay_step _))
  exact (delay_step _).hs

theorem active : Visit applied 2 ∧ AtDepth applied 2 0 := by
  have h : Port 2 input := by
    intro i c _ e
    simp [input,e]
  refine ⟨.run applied_run (.here h),[],rfl,?_⟩
  intro i c hc e
  rw [← h i c hc e]
  exact applied_run i

theorem coincide (n) : observe (fun i => loop ⬝ input i) n = observe input n := by
  have eq : (fun i => SA X (loop ⬝ input i)) = (fun i => SA X (input i)) := by
    funext i
    exact propext (channel.trans ((backward _).trans (fixed _).symm))
  unfold observe
  rw [eq]

theorem advance {f : Family} {q : Nat} (h : Visit f q) (n a w) :
    observe f n (a :: w) = observe (fun i => f (refineAt n q a i)) (n+2) w := by
  have k : label (fun i => SA X (f i)) = .ask q := h.label_eq (.active X)
  rw [observe,tree,k]
  rfl

def pathLoop : List Answer :=
  [.ap,.ap,.bind 0,.ap,.idx 0,.bind 0,.ap,.idx 0,.idx 0,.idx 0]

def pathId : List Answer :=
  [.ap,.ap,.use,.ap,.use,.ap,.use,.ap,.use,.use]

theorem beta {a b c : Family} {q}
    (h : Visit (fun i => (b i).inst (a i) ⬝ c i) q) :
    Visit (fun i => T.lam (b i) ⬝ a i ⬝ c i) q :=
  .run (g := fun i => (b i).inst (a i) ⬝ c i) (fun _ => H.hs (.left .root)) h

/-- Replay the already exposed redexes under the final argument. -/
local macro "expose" : tactic => `(tactic|
  repeat (apply beta; simp only [T.inst,T.sub_app,T.sub_var,ext_zero]))

local macro "read_slot" : tactic => `(tactic| (
  repeat apply Visit.left
  apply Visit.here
  intro i c hc e
  simp [e, T.inst, hc.sub]))

local macro "answer_slot " q:num : tactic => `(tactic| (
  rw [advance (q := $q)]
  case h => expose; read_slot
  simp [refineAt,put,Answer.build,Code.read]))

theorem path_loop (w) : response (.active X) ident (pathLoop ++ w) =
    observe (fun i => loop ⬝ input i) 21 w := by
  rw [response_eq]
  change observe (fun i => (i 0).read ident id) 1 (pathLoop ++ w) = _
  simp only [pathLoop,List.cons_append,List.nil_append]
  answer_slot 0
  answer_slot 1
  answer_slot 3
  answer_slot 5
  answer_slot 7
  answer_slot 4
  answer_slot 11
  answer_slot 13
  answer_slot 8
  answer_slot 14
  rfl

theorem path_id (w) : response (.active X) ident (pathId ++ w) =
    observe input 21 w := by
  rw [response_eq]
  change observe (fun i => (i 0).read ident id) 1 (pathId ++ w) = _
  simp only [pathId,List.cons_append,List.nil_append]
  answer_slot 0
  answer_slot 1
  answer_slot 3
  answer_slot 4
  answer_slot 7
  answer_slot 8
  answer_slot 11
  answer_slot 12
  answer_slot 15
  answer_slot 16
  unfold observe
  congr 2
  funext i
  apply propext
  exact sa_head (applied_run i)

theorem equal_subtrees :
    (fun w => response (.active X) ident (pathLoop ++ w)) =
    (fun w => response (.active X) ident (pathId ++ w)) := by
  funext w
  rw [path_loop,path_id,coincide]

end Interaction.Locality
