/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntryMint
import AdaptiveNativeEnvelope
import AdaptiveNativeFigureMint
import AdaptiveNativeFragmentGuard

namespace AdaptiveTape.NativeLiveFrame
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open NativeStrideGather NativePositivePacket NativeDyadicPrice NativeRectFromDyadic
open InterchangeNativeLabelHeader InterchangeNativeFragmentGuard
open NativeFactorMint NativeBatchMint NativeCompactLabelGeometry
noncomputable section
variable {cutoff parameter : ℕ}

/-- Only the two radix lengths, not the coefficient tables, are required
at the split. Each is generated from the actual packet description. -/
structure Radices (cutoff parameter : ℕ) where
  wide : 2^200010 ≤ cutoff
  large : 40000 ≤ parameter
  coeff : WidePacket cutoff → PackedSignedClock.Stream.Slot.Coefficients
  shifts : Carry.Figure (descRegime cutoff) (fun i => dyadicShifts (coeff i))
  clocks : Carry.Figure (descRegime cutoff) (fun i => dyadicClocks (coeff i))
  hs : ∀ i, 0 < dyadicShifts (coeff i)
  hc : ∀ i, 0 < dyadicClocks (coeff i)
  guards : let W := labelW parameter (fun i => dyadicShifts (coeff i)) (fun i => dyadicClocks (coeff i))
           (∀ i, W i ≤ 2^i.1.n) ∧
           (∀ i, Nat.clog 2 (W i) ≤ (2+interchangeArity parameter i.1.n)^100000 *
             Entry.multiplier parameter i.1.n) ∧
           (∀ i, stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
             stageReserve parameter i.1.n ≤ i.1.n - Nat.clog 2 (W i))

namespace Radices
variable (D : Radices cutoff parameter)
abbrev R (i : WidePacket cutoff) := dyadicShifts (D.coeff i)
abbrev C (i : WidePacket cutoff) := dyadicClocks (D.coeff i)
abbrev W := labelW parameter D.R D.C

theorem fits (i : WidePacket cutoff) : D.W i ≤ 2^i.1.n :=
  D.guards.1 i

def geometry : NativeGeometry cutoff parameter where
  fragment := fun i => Nat.clog 2 (D.W i)
  realizes := NativeFigureBatches.labelFragment_realizes_of_figures parameter D.shifts D.clocks
  fits := fun i => Nat.clog_le_of_le_pow (D.fits i)

theorem positive (i : WidePacket cutoff) : 0 < D.geometry.fragment i :=
  Nat.clog_pos (by decide) (labelW_gt_one parameter D.R D.C D.hs D.hc i)

theorem frag_le (i : WidePacket cutoff) : D.geometry.fragment i ≤
    (2+interchangeArity parameter i.1.n)^100000 * Entry.multiplier parameter i.1.n :=
  D.guards.2.1 i

def padded (i : WidePacket cutoff) : WidePacket cutoff := ⟨pad i.1,i.2⟩

def job (i : WidePacket cutoff) : StrideStage cutoff parameter :=
  strideStageFromDyadicRect (parameter := parameter) (padded i) (D.coeff i)
    (D.hs i) (D.hc i) (labelW_gt_one parameter D.R D.C D.hs D.hc i)
    (D.guards.2.2 i)
    (Nat.succ_pos _)

theorem labels (i : WidePacket cutoff) :
    (D.job i).1.geometry.labels = stageLabelCount parameter i.1.n := by
  unfold job strideStageFromDyadicRect
  exact rectFromDyadic_geometry_labels (parameter := parameter) (padded i) (D.coeff i)
    (D.hs i) (D.hc i) (labelW_gt_one parameter D.R D.C D.hs D.hc i)
    (D.guards.2.2 i)
    (Nat.succ_pos _)

theorem layout (i : WidePacket cutoff) : IsDyadicFragment (D.job i).1 := by
  unfold IsDyadicFragment
  rw [D.labels]; rfl

theorem factors (i : WidePacket cutoff) : compactLabelFactors (D.job i).1 =
    factorTuple (batchCountFn D.W) D.R D.C parameter i := by
  unfold compactLabelFactors
  rw [geometry_batches_eq_labelBatchCount _ (D.layout i)]
  unfold batchWidth
  rw [D.labels,Nat.mul_assoc]; rfl

def entry : Entry D.geometry where
  job := D.job
  fragment_eq := fun _ => rfl
  time := fun i => AdaptivePacketDirect.volume i.1
  space := fun i => AdaptivePacketDirect.volume i.1
  mint := by
    apply mint D.geometry D.job (fun _ => rfl) (fun _ => rfl)
    have hb := NativeFigureBatches.labelBatchCountFn_realizes_of_figures parameter
      D.shifts D.clocks D.hs D.hc
    have t := NativeFigureMint.factorMint_bounded hb D.shifts D.clocks D.hs D.hc D.fits
    exact t.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i => congrArg send (D.factors i).symm)

theorem dyadic : D.entry.Dyadic := by
  refine ⟨fun _ => rfl,D.layout,D.labels,2,fun i => ?_⟩
  change AdaptivePacketDirect.volume i.1 + AdaptivePacketDirect.volume i.1 ≤
    2 * (AdaptivePacketDirect.volume i.1+1)
  omega

theorem split_price : ∃ K : ℕ, ∀ i, D.entry.split.localCost i ≤ K * Entry.scale parameter i 27603 := D.entry.split_price D.dyadic

#print axioms entry
#print axioms split_price
end Radices
end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
