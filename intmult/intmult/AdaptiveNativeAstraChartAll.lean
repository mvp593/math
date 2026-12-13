/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartFleet
import AdaptiveNativeAstraChartMaskRead

/-! Uniform conversion of every actual label of every batch to the
opposite reserve bank, using the whole-bank swap factor. No mask stock,
selector or extracted rows appear in the native input. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather
open NativeLabelWire NativeTileInject InterchangeFrameExec InterchangeStepLedger Layout Walk AstraPivot.Physical
open NativeLabelControls NativeStrideSize NativePaddedRead
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}

private theorem count_cols (j : StrideStage cutoff parameter) :
    Code.ruler (marks (strideLabels j)) = tally (cols j) := by
  rw [← recover_tally (Code.ruler _),Code.ruler_length,marks,List.length_map,
    strideLabels_length,labelFullControls_eq]; simp only [tally_length]

theorem numCols (D : Radices cutoff parameter) : Setup.Makes D (fun i => tally (cols (D.job i))) := by
  have h := Pass.easy (Setup.meta_paid D) Prod.snd Easy.snd
  exact (h.post Code.ruler (by fun_prop)).eq (fun i => by simp only [Radices.context]; exact count_cols _)

def fullBits (n : Tally) := n.map (fun _ => true)

theorem fullEq (ha : a j = hammingReserve p k) :
    flags ha (fun _ _ => True) = List.replicate (cols j) (fullBits (tally (a j))) := by
  have h : bitsOf ha (fun _ => True) = fullBits (tally (a j)) := by
    simp only [bitsOf,decide_true,List.map_const',axes,List.length_map,List.length_finRange,fullBits,tally_length]
  simp only [flags,h,List.ofFn_const]

theorem fullCost (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (cols (D.job i)+1)*size (fullBits (tally (a (D.job i)))) ≤ 18*Entry.scale parameter i 100000 := by
  have hn : cols (D.job i)+1 ≤ 3*N D i := by have := cols_le D i; have := positive D i; omega
  have hs : size (fullBits (tally (a (D.job i)))) ≤ 3*rate (D.job i) := by
    have h := (slots_le (D.job i)).trans ((dim_le _).trans (paid _))
    have hp := (one_le (D.job i)).trans (paid _)
    rw [size_word,fullBits,List.length_map,tally_length]; unfold slots at h; omega
  have hh (x y : ℕ) : 3*x*(3*y) = 9*(x*y) := by ring
  exact (Nat.mul_le_mul hn hs).trans ((hh _ _).le.trans ((Nat.mul_le_mul_left 9 (rate_le D i)).trans
      (le_of_eq (Nat.mul_assoc 9 2 _).symm)))

variable (H : Ready cutoff parameter)

def whole : Fleet H := fun _ _ _ => True

theorem flagPass : Setup.Makes H.clock.radices (whole H).code := by
  let d := H.clock.radices
  have h := (ruler d).post fullBits (show Easy fullBits from (Easy.const _).mapping)
  have hs : NativeAstraChart.Fits (Setup.scale (parameter := parameter))
      (fun i => (cols (d.job i)+1)*size (fullBits (tally (a (d.job i))))) :=
    ⟨18,fun i => (fullCost d i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact (duplicate (numCols d) h hs).eq (fun i => (fullEq (reserve_eq H i)).symm)

abbrev allMasks := (whole H).masks

theorem fullStock : Scoped (X H) (allMasks H).plates.target (allMasks H).plates.calls :=
  (whole H).dispatch (flagPass H)

theorem native :
    ∃ r : FrameStage (WidePacket cutoff) (fun i => AdaptivePacketNative.input i.val)
        (fun i => send ((allMasks H).plates.target.get i)),
      Nonempty (FieldMeter r parameter) ∧ (∀ i, r.calls i = (allMasks H).plates.calls i) ∧
      (∀ i q, q ∈ r.calls i → 0 < q.n ∧ q.n < i.val.n ∧
        q.n * interchangeArity parameter i.val.n ≤ i.val.n) := by
  obtain ⟨r,hm,he⟩ := Native.fromPacket _ (fullStock H)
  refine ⟨r,hm,he,fun i q hq => (allMasks H).plates.short i q ?_⟩
  rw [Plates.trace,← he]; exact hq

#print axioms flagPass
#print axioms fullStock
#print axioms native
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
