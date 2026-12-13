/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialHeaders
import AdaptiveNativeStrokeOrderPrice
import AdaptiveNativeStrokeMatrixChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Interchange StageRoute
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.LinearRows StrokeMinor.Control ReadyMint
noncomputable section
open scoped Classical
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime

def partialOp (u : BankJob) : (Aligned u → Fiber u.H u.i) → u.PartialDest → Fiber u.H u.i :=
  partialTable hammingRectangle

private theorem sameBit {p : ℕ} {A : Type} {a b : DecidableEq A} {d x : A} :
    @indicator A p a d x = @indicator A p b d x := by rw [Subsingleton.elim a b]

/-- The first table consumes the actual aligned bank. It neither requires an
external matrix nor introduces a single additional recursive call. -/
theorem partialChain (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (Aligned (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (o.aligned (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (o.partialRows (atPacket H (i j)))
      (fun r => tableHandler H (i j) (partialOp (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n := by
  let _ : ∀ u, Nonempty (Aligned u) := fun _ => ⟨.inl (fun _ _ => 0)⟩
  refine matrixChain o.aligned o.alignedPerm o.alignedDom o.partialRows o.partialDom partialOp
    partialCoeff ?_ partialFeed_poly o.partialHeaders
  intro u x d k
  refine (partialMatrix (p := u.prime) (Q := Fin (m u.j))
    (hammingRectangle (k := u.exponent) (hp := (Fact.out : u.prime.Prime).pos)) x d k).trans ?_
  exact Finset.sum_congr rfl fun a _ => congrArg (· * x a k) sameBit

#print axioms partialChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
