/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartAll

/-! The number of reached packets is the true number of rows times the
actual Hamming reserve length. In particular the sweep is never empty. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open OAI.Computability.NearSquareRoot.AdaptiveTape
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather InterchangeNativeLabelHeader
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 480000
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}

private theorem tally_visits (ha : a j = hammingReserve p k) (h : slack j)
    (l : List (Row j)) :
    ((l.map (fun v => job ha (fun _ => True,v))).flatMap (demands h)).length = l.length*a j := by
  have hlen : (moves ha (fun _ => True)).length = a j := by simp [moves,list]
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul l.length]
    rw [demands,len,Nat.add_comm]; exact congrArg (_ + ·) hlen

private theorem tally_all (ha : a j = hammingReserve p k) (h : slack j) :
    (Batch.calls h (((items (fun _ _ => True)).map (job ha)).flatMap (demands h))).length = cols j*a j := by
  have ht := tally_visits ha h (List.ofFn (label j))
  rw [Batch.calls,List.length_map,items,List.map_ofFn]
  rw [List.map_ofFn,List.length_ofFn] at ht; exact ht

variable (H : Ready cutoff parameter) (i : WidePacket cutoff)

theorem exact_count : ((allMasks H).plates.calls i).length = cols (Jb H i)*a (Jb H i) :=
  tally_all (reserve_eq H i) (job_slack H.clock.radices i)

theorem actual_pos : 0 < ((allMasks H).plates.calls i).length := by
  rw [exact_count]
  have hp : 2 < stagePrime parameter i.val.n := (stagePrime_spec _ _).2
  have hq : 1 < stageAlphabet parameter i.val.n := stageAlphabet_gt_one _ _
  apply Nat.mul_pos ((positive H.clock.radices i).trans_le (plenty _))
  change 0 < stageReserve parameter i.val.n
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

#print axioms exact_count
#print axioms actual_pos
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
