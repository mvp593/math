/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFinishWire
import AdaptiveNativeStrokeCollectPrice
import AdaptiveNativeStrokeMatrixChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Interchange StageRoute
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor StrokeMinor.LinearRows StrokeMinor.Control ReadyMint
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
attribute [local instance] partialPrime

abbrev FinalLabel (u : BankJob) := AstraPivot.Lbl u.prime u.exponent
def finalRows (u : BankJob) := LabelOrder.labelOrder u.prime u.exponent

theorem finalDom : Dom R (fun u => (finalRows u).length) := by
  refine labelsDom.mono fun u => ?_
  simp only [finalRows,LabelOrder.labelOrder,List.length_ofFn,le_refl]

def finishOp (u : BankJob) : (Collected u → Fiber u.H u.i) → FinalLabel u → Fiber u.H u.i :=
  finishTable (nodeRectangles u.prime u.exponent)

def finishCoeff (u : BankJob) (d : FinalLabel u) (a : Collected u) :=
  indicator u.prime d (finishTag (nodeRectangles u.prime u.exponent) a)

theorem finishLinear (u : BankJob) (x : Collected u → Fiber u.H u.i) (d : FinalLabel u)
    (k : Fin (Group.B u.H u.i).C) : finishOp u x d k = ∑ a, finishCoeff u d a * x a k :=
  finishMatrix (p := u.prime) (nodeRectangles u.prime u.exponent) x d k

theorem finishHeaders (o : RectOrder) (u : BankJob) :
    finishFeed (planHeader u.params) = matrixCode (o.collectedRows u) (finalRows u) (finishCoeff u) :=
  (congrArg finishFeed u.planEq).trans (finishFeed_eq (m := m u.j) u.exp_pos (o.code u) _)

theorem finishChain (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (Collected (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (o.collectedRows (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (finalRows (atPacket H (i j)))
      (fun r => tableHandler H (i j) (finishOp (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n := by
  let _ : ∀ u, Nonempty (Collected u) := fun _ => ⟨.inl (fun _ _ => 0)⟩
  exact matrixChain (A := Collected) (D := FinalLabel) o.collectedRows o.collectedPerm o.collectedDom
    finalRows finalDom finishOp finishCoeff finishLinear finishFeed_poly o.finishHeaders

#print axioms finishChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
