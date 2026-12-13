/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartInterval

/-! Split *all* real label rows, including any second padded batch.
The only segmentation data are the actual native row marks. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeTileInject NativeStrideGather NativeFieldZmod Layout
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec InterchangeNativeLabelHeader
open NativeFactorMint NativeBatchMint NativeCompactLabelGeometry NativeStrideSize
open NativeLabelControls NativePaddedRead NativeMergeDims
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

theorem cols_le (D : Radices cutoff parameter) (i : WidePacket cutoff) : cols (D.job i) ≤ 2*N D i := by
  have hb := congrArg (fun z => z.1.1.length) (D.factors i)
  simp only [compactLabelFactors,factorTuple,tally_length] at hb
  exact Nat.mul_le_mul_right _ (hb.le.trans (labelBatchCount_le_two parameter D.R D.C D.hs D.hc i))

def divide (z : Marks × TapeBuffer) := (Piecework.segment (z.1.map (fun l => l.2.flatten)) z.2).1

theorem divide_easy : Easy divide := by
  have h : Easy (fun l : (Tally × Tally) × List Tally => l.2.flatten) := Easy.snd.compose Easy.flatten
  exact (Piecework.easySegment (Easy.fst.compose h.mapping) Easy.snd).fstCompose

def strips := List.ofFn (fun e => (label j e).code)

private theorem list_drop_cast {C B n : ℕ} (h : C*B = n) (x : Fin n → Word) :
    (List.ofFn fun i : Fin C => serialize (fun b : Fin B => x (Fin.cast h (finProdFinEquiv (i,b))))).flatten =
      serialize x := by
  subst n; unfold serialize
  rw [List.ofFn_mul (fun i => [x i])]
  congr 1; apply congrArg List.ofFn; funext i
  apply congrArg List.ofFn; funext k; congr 2; apply congrArg x; apply Fin.ext
  simp [finProdFinEquiv]; ring

theorem strips_flat : (strips j).flatten = inject (bits (strideLabels j)) := by
  rw [← serialize_bits]
  exact list_drop_cast (span j).symm (fun i => bitWord ((bits (strideLabels j)).get i))

theorem marks_width : (marks (strideLabels j)).map (fun l => l.2.flatten) =
    List.replicate (cols j) (tally (blockLen j)) := by
  have h : ∀ l ∈ strideLabels j, l.2.length = cells j := by
    intro l hl
    have ht := strideLabels_label_length j l hl
    rw [labelFullControls_eq] at ht; simpa only [tally_length] using ht
  have he : (marksOne j).flatten = tally (blockLen j) := by
    rw [← recover_tally (marksOne j).flatten,ruler_length]
  rw [marks_eq_of_uniform _ (strideLabels_record_length j) h,List.map_map]
  change List.map (fun _ => (marksOne j).flatten) ((strideLabels j).map Prod.fst) = _
  rw [he,List.map_const',List.length_map,strideLabels_length,labelFullControls_eq]; simp only [tally_length]

theorem divide_eq : divide (marks (strideLabels j),inject (bits (strideLabels j))) = strips j := by
  have h := Piecework.prescribed (strips j)
  have hv : (strips j).map (tally ∘ List.length) = List.replicate (cols j) (tally (blockLen j)) := by
    simp only [strips,List.map_ofFn,Function.comp_def,Row.code,Sweep.len,List.ofFn_const]
  rw [strips_flat,hv] at h
  unfold divide; dsimp only; rw [marks_width,h]

#print axioms cols_le
#print axioms strips_flat
#print axioms divide_easy
#print axioms divide_eq
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
