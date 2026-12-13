/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSeries
import AdaptiveNativeStrokeDiagonal

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule
noncomputable section
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {I : Type} (w : I → WidePacket cutoff)
attribute [local instance] Slice.prime

/-- One physical route consumes the picked source bank. Its exact output
is the next combined bank in the pencil interpreter. Controls not needed
by this route are passed on; time for their size is charged. -/
theorem pickedRoute {C T V : Type} [Codec C] [Codec T] [Codec V] {e : ℕ}
    {A D : I → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (b : ∀ j, BatchIx H (w j)) (v : ∀ j, Lab parameter (w j))
    (l : ∀ j, List (D j)) (hl : ∀ j, (l j).Perm (Finset.univ : Finset (D j)).toList)
    (X : ∀ j, Fin (B H (w j)).R → A j → Cell H (w j)) (src : ∀ j, D j → A j)
    (op : ∀ j, D j → Instr H (w j)) (tag : ∀ j, D j → T) (carry : I → C) (input : I → V)
    (prep : NativeAstraChart.Pass (fun j => budget parameter e (w j)) input
      (fun j => ((l j).map (fun d => (tag j d,(diagonal H (w j) (X j) (src j d)).code)),carry j)))
    (run : Ribbon (fun j => budget parameter e (w j))
      (fun j => (l j).map (fun d => (tag j d,(diagonal H (w j) (X j) (src j d)).code)))
      (fun j => (l j).map (fun d => (walk H (w j) (diagonal H (w j) (X j) (src j d))
        (explicit H (w j) (op j d))).code))
      (fun j => paidCalls (w j) (singles H (w j) ((l j).flatMap (fun d => entries H (w j)
        (diagonal H (w j) (X j) (src j d)) (explicit H (w j) (op j d))))))) :
    Series H w e input (fun j => ((l j).map (fun d => (diagonal H (w j)
      (fun r a => walk H (w j) (X j r (src j a)) (explicit H (w j) (op j a))) d).code),carry j))
      (fun j => (scheduleBy (explicit H (w j)) (instrRoute H (w j) (src j) (op j))).length) := by
  have hold : NativeAstraChart.Fits (fun j => budget parameter e (w j)) (fun j => size (carry j)) := by
    apply prep.counts.2.mono
    intro j; rw [size_prod]; exact (Nat.le_add_left ..).trans (Nat.le_succ _)
  refine ⟨_,((run.keep hold).load prep).out_eq ?_,?_⟩
  · intro j
    apply congrArg (fun ys => (ys,carry j))
    apply List.map_congr_left
    intro d _
    exact congrArg (fun x : Cell H (w j) => x.code)
      (diagonal_walk H (w j) (b j) (v j) (X j) (src j) (fun a => explicit H (w j) (op j a)) d)
  · intro j
    exact listedCount H (w j) (l j) (hl j) (fun d => diagonal H (w j) (X j) (src j d)) (op j)

#print axioms pickedRoute
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
