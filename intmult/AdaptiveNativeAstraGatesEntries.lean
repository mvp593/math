/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesRoute

/-! Exact chronological scripts. Each `EntryRow` is for a separate singleton
Program. Its source is the result of the preceding prefix, not an independent
input. Concatenating `.ops` preserves repeated calls and their order. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

def entries : Cell H i → List (Atom H i) → List (EntryRow H i)
  | _, [] => []
  | x, t::ts => t.calls.map (entry H i x) ++ entries (advance H i x t) ts

theorem letters (x : Cell H i) (ts : List (Atom H i)) :
    (entries H i x ts).flatMap EntryRow.ops = AstraPivot.Gate.trace ts := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [entries,List.flatMap_append,ih]
    change _ ++ _ = t.calls ++ _
    exact congrArg (· ++ AstraPivot.Gate.trace ts) (by cases t <;> rfl)

theorem entries_append (x : Cell H i) (l r : List (Atom H i)) :
    entries H i x (l++r) = entries H i x l ++ entries H i (walk H i x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    rw [List.cons_append,entries,entries,ih,List.append_assoc]; rfl

theorem paid_at (x : Cell H i) (l r : List (Atom H i)) (w : Letter H i) :
    let y := walk H i x l
    let p := one H i y w
    entries H i x (l ++ gate (Jb H i) w :: r) =
      entries H i x l ++ (p.rows i ++ entries H i (next H i y w) r) ∧
    (p.target.get i)[0]? = some (next H i y w).code := by
  dsimp only
  refine ⟨?_, returned H i _ _⟩
  rw [entries_append,here]
  cases w <;> rfl

open OAI.Computability.NearSquareRoot.Interchange.StageScript
variable {E A D : Type}

/-- One source for each instruction occurrence, including repeated instructions.
No source is required for the individual gates of the instruction. -/
def requests (xs : List (Instr H i)) (src : ℕ → Cell H i) : List (EntryRow H i) :=
  match xs with
  | [] => []
  | op::l => entries H i (src 0) (emit H i op) ++ requests l (fun n => src (n+1))

theorem request_letters (xs : List (Instr H i)) (src : ℕ → Cell H i) :
    (requests H i xs src).flatMap EntryRow.ops =
      xs.flatMap (fun op => AstraPivot.Gate.trace (emit H i op)) := by
  induction xs generalizing src with
  | nil => rfl
  | cons op l ih => rw [requests,List.flatMap_append,letters,ih,List.flatMap_cons]

attribute [local instance] prime

theorem stage_letters (t : StageScript.Program (Instr H i) E A D) (src : ℕ → Cell H i) :
    (requests H i (listing t) src).flatMap EntryRow.ops =
      AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) t :=
  (request_letters H i _ src).trans (order H i t)

#print axioms letters
#print axioms paid_at
#print axioms stage_letters
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
