/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixRows
import AdaptiveNativeStrokeMixWire
import AdaptiveNativeStrokeMatrixChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Interchange StageRoute
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.LinearRows StrokeMinor.Control ReadyMint
noncomputable section
open scoped Classical
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime

def mixOp (u : BankJob) : (Terms true u → Fiber u.H u.i) → Middle u → Fiber u.H u.i :=
  mixTable (nodeRectangles u.prime u.exponent) (selectedAt u.prime u.exponent true)
    (AstraPivot.select u.prime u.exponent).middle

def mixedGrid (u : BankJob) (x : u.Grid (Terms true u)) : u.Grid (Middle u) :=
  fun r => tableHandler u.H u.i (mixOp u) (x r)

def mixCoeff (u : BankJob) (d : Middle u) (a : Terms true u) :=
  middleFactor (p := u.prime) (k := u.exponent) (m := m u.j) d a

theorem mixLinear (u : BankJob) (x : Terms true u → Fiber u.H u.i) (d : Middle u) (k : Fin (Group.B u.H u.i).C) :
    mixOp u x d k = ∑ a, mixCoeff u d a * x a k := by
  exact mixMatrix (nodeRectangles u.prime u.exponent) (selectedAt u.prime u.exponent true)
    (AstraPivot.select u.prime u.exponent).middle x d k

theorem mixHeaders (o : RectOrder) (u : BankJob) :
    mixFeed (planHeader u.params) = matrixCode (o.terms true u) (o.mixedRows u) (mixCoeff u) :=
  (congrArg mixFeed u.planEq).trans (mixFeed_eq (m := m u.j) u.exp_pos _ (o.code u))

/-- Apply the selected inverse minor to the actual gathered bank. All labels,
queries, matrix entries and incidences come from the same physical header. -/
theorem mixChain (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (Terms true (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (o.terms true (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (o.mixedRows (atPacket H (i j)))
      (fun r => tableHandler H (i j) (mixOp (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n := by
  let _ : ∀ u, Nonempty (Terms true u) := fun _ => ⟨.inl (.inl (fun _ _ => 0))⟩
  exact matrixChain (A := Terms true) (D := Middle) (o.terms true) (o.termsPerm true) (o.termsDom true)
    o.mixedRows o.mixedDom mixOp mixCoeff mixLinear mixFeed_poly o.mixHeaders

#print axioms mixChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
