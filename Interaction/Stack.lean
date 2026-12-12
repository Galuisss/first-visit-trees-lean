import Interaction.Normal

namespace Interaction
open T

def width : T → Nat
  | .var j => j+1
  | .lam b => width b - 1
  | .app p q => max (width p) (width q)

theorem scope_width {t : T} {n} (b : width t ≤ n) : t.Scoped n := by
  induction t generalizing n with
  | var => exact b
  | lam _ ih =>
    simp only [width] at b
    exact ih (by omega)
  | app _ _ x y =>
    simp only [width] at b
    exact ⟨x (Nat.le_trans (Nat.le_max_left _ _) b),y (Nat.le_trans (Nat.le_max_right _ _) b)⟩

def wrap : Nat → Context
  | 0 => .hole
  | k+1 => .bind k (wrap k)

def capture : Nat → (Nat → Nat) → Nat → Nat
  | 0, σ => σ
  | n+1, σ => capture n (enter n σ)

theorem capture_eq (n : Nat) (σ : Nat → Nat) (i : Nat) :
    capture n σ i = if i < n then i else σ i + n := by
  induction n generalizing σ with
  | zero => simp [capture]
  | succ n ih =>
    rw [capture, ih]
    unfold enter
    repeat' first | omega | split

theorem wrap_eq {t : T} {n} (h : t.Scoped n) (σ) :
    (wrap n).fill t σ = pad n t := by
  have e : (wrap n).fill t σ = pad n (t.ren (capture n σ)) := by
    clear h
    induction n generalizing σ with
    | zero => rfl
    | succ n ih => exact congrArg lam (ih (enter n σ))
  have g : t.ren (capture n σ) = t.ren id :=
    h.ren_congr (fun i hi => by simp [capture_eq,hi])
  rw [e,g,ren_id]

def args : Nat → (Nat → T) → List T
  | 0,_ => []
  | n+1,s => args n (fun i => s (i+1)) ++ [s 0]

theorem supply_head (t : T) (n : Nat) (s : Nat → T)
    (env : t.Scoped n ∨ ∀ i, n ≤ i → s i = .var (i-n)) :
    Hs (spine (pad n t) (args n s)) (t.sub s) := by
  induction n generalizing t s with
  | zero =>
    rcases env with closed | tail
    · rw [Closed.sub closed s]; exact .refl
    have eq : s = T.var := funext fun i => tail i (Nat.zero_le _)
    rw [eq,sub_id]
    exact .refl
  | succ n ih =>
    have e : pad (n+1) t = pad n (.lam t) := by
      clear env ih
      induction n with
      | zero => rfl
      | succ n g => exact congrArg lam g
    rw [e,args,spine_append]
    have a := ih (.lam t) (fun i => s (i+1)) (by
      rcases env with h | tail
      · exact .inl h
      · exact .inr fun i hi => by simpa using tail (i+1) (Nat.succ_le_succ hi))
    apply (a.left (s 0)).trans
    rw [sub_lam]
    apply (H.hs (.root (b := t.sub (up (fun i => s (i+1)))) (u := s 0))).trans
    unfold inst
    rw [sub_sub]
    have eq : (fun i => (up (fun j => s (j+1)) i).sub (ext (s 0) T.var)) = s := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact inst_ren_succ (s (i+1)) _
    rw [eq]
    exact .refl

def Context.supply (C : Context) : List T → Context
  | [] => C
  | a :: l => (C.left a).supply l

theorem Context.supplied (C : Context) (l : List T) (t : T) (σ) :
    (C.supply l).fill t σ = spine (C.fill t σ) l := by
  induction l generalizing C with
  | nil => rfl
  | cons a l ih => exact ih (C.left a)

def trial (n : Nat) (s : Nat → T) (l : List T) := (wrap n).supply (args n s ++ l)

theorem trial_red {t : T} {n} (h : t.Scoped n) (σ s l) :
    Red ((trial n s l).fill t σ) (spine (t.sub s) l) := by
  rw [trial, Context.supplied, wrap_eq h,spine_append]
  exact (supply_head t n s (.inl h)).red.spine l

variable {M N : T} {A : T → Prop}

theorem Normal.after {t p q} (d : Normal t) (e : Red p q) (h : Red p t) : Red q t := by
  obtain ⟨_,k,z⟩ := e.join h
  exact d.rigid z ▸ k

theorem stack_iff (a : Hereditary A) : Exact A M N ↔ StackOrder A M N := by
  refine ⟨?_,stack_sound a⟩
  intro h s l t d g
  let n := max (width M) (width N)
  have x : M.Scoped n := scope_width (Nat.le_max_left _ _)
  have y : N.Scoped n := scope_width (Nat.le_max_right _ _)
  exact (a.normal d).after (trial_red y id s l)
    (h t d (trial n s l) ((trial_red x id s l).trans g))

def IdTargets (t : T) := t = ident ∨ t = .var 0

theorem normal_family : Hereditary Normal where
  normal := id
  body := by intro p h; cases h; assumption
  parts := by intro p q h; cases h; constructor <;> assumption

theorem id_family : Hereditary IdTargets where
  normal := by
    rintro _ (rfl | rfl)
    · exact .lam (.var _)
    · exact .var _
  body := by
    rintro _ (h | h)
    · exact .inr (T.lam.inj h)
    · cases h
  parts := by rintro _ _ (h | h) <;> cases h

theorem identity_stack :
    Below (fun p => Red p ident) M N ↔ StackOrder IdTargets M N := by
  refine ⟨?_,fun h => stack_sound id_family h _ (.inl rfl)⟩
  intro h s l t d g
  let n := max (width M) (width N)
  have x : M.Scoped n := scope_width (Nat.le_max_left _ _)
  have y : N.Scoped n := scope_width (Nat.le_max_right _ _)
  rcases d with rfl | rfl
  · exact (id_family.normal (.inl rfl)).after (trial_red y id s l)
      (h (trial n s l) ((trial_red x id s l).trans g))
  · have k := h (.bind 0 (trial n s l)) (Red.lam ((trial_red x (enter 0 id) s l).trans g))
    obtain ⟨_,eq,r⟩ := Red.lam_inv k
    cases eq
    exact (Normal.var 0).after (trial_red y (enter 0 id) s l) r

theorem exact_stack : Exact Normal M N ↔ StackOrder Normal M N := stack_iff normal_family

def Frame (X : T → Prop) (M N : T) :=
  ∀ C : Context, SA X (loop ⬝ C.fill M id) → SA X (loop ⬝ C.fill N id)

theorem frame_iff (X) : Frame X M N ↔ Below (Reaches X) M N := by
  simp only [Frame,channel,Below]

theorem singleton_frame (t : T) : Frame (· = t) M N ↔ Below (fun p => Red p t) M N := by
  rw [frame_iff]
  simp [Below,Reaches]

theorem frame_stack (a : Hereditary A) :
    (∀ t, A t → Frame (· = t) M N) ↔ StackOrder A M N := by
  simp only [singleton_frame,← stack_iff a,Exact]

theorem frame_identity : Frame (· = ident) M N ↔ StackOrder IdTargets M N :=
  (singleton_frame _).trans identity_stack

end Interaction
