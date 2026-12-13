/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRulers
import AdaptiveNativeThinScript

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptiveTape
open NativeLabelWire NativeAstraChart.Layout NativeStrideGather NativeStrideSize
open InterchangeFrameExec InterchangePivotHeader NativeGatherVolumeClosure
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

theorem stageBound (i : WidePacket cutoff) (b : WidePacket cutoff → ℕ) (hb : b i ≤ i.val.n) :
    size (mkStageHeader parameter b i) ≤ 32*i.val.rows.count + 10 +
      400 * (2 + stageArity parameter i.val.n)^9200 := by
  let n := i.val.n
  let a := stageReserve parameter n
  let sw := slotWidth n (b i) a (stageArity parameter n)
  let core := stageParamsCoreSize parameter n
  have hR : size (packetHeader i) ≤ 28*i.val.rows.count := NativeAstraChart.Rulers.header _
  have hn : n ≤ i.val.rows.count := (NativeAstraChart.Rulers.bounds i.val n le_rfl).2.1
  have hs : sw ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hparams : size (mkStageParams parameter n (b i)) = core + (2*sw+1)+1 := by
    simp only [mkStageParams,core,stageParamsCoreSize,sw,a,size_prod,size_tally,tally_length]; omega
  have ha : 2*a+1 ≤ core := by
    simp only [core,stageParamsCoreSize,a,size_prod,size_tally,tally_length]; omega
  have he : size (mkStageHeader parameter b i) = size (packetHeader i) + (2*b i+1) +
      (2*a+1) + size (mkStageParams parameter n (b i)) + 3 := by
    simp only [mkStageHeader,stageWire,a,n,size_prod,size_tally,tally_length]; omega
  have hcore : core ≤ 200*(2+stageArity parameter n)^9200 := stageParamsCoreSize_poly_arity _ _
  change b i ≤ n at hb
  change _ ≤ 32*i.val.rows.count + 10 + 400*(2+stageArity parameter n)^9200
  omega

theorem labelsBound (j : StrideStage cutoff parameter) :
    size (strideLabels j) ≤ 24 * (30*(live j*(src j).w)+1) := by
  apply (strideLabels_size_volume_le j).trans
  apply Nat.mul_le_mul_left; apply Nat.add_le_add_right
  let p := src j
  have hd : p.description.count ≤ 28*p.rows.count := NativeAstraChart.Rulers.header p
  have hw := Nat.le_mul_of_pos_right p.rows.count (show 0 < p.w from j.1.wordPositive)
  have h : p.rows.count * p.w ≤ live j*p.w := Nat.mul_le_mul_right _ (live_bounds j).1
  change p.rows.count * (p.w+1) + p.description.count ≤ 30*(live j*p.w)
  rw [Nat.mul_succ]; omega

#print axioms stageBound
#print axioms labelsBound
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
