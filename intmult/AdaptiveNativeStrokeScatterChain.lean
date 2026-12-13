/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterRows
import AdaptiveNativeStrokeScatterWire
import AdaptiveNativeStrokeMatrixChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Interchange StageRoute
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.LinearRows StrokeMinor.Control ReadyMint
noncomputable section
open scoped Classical
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
attribute [local instance] partialPrime

def scatterOp (u : BankJob) : (Terms false u → Fiber u.H u.i) → Spread u → Fiber u.H u.i :=
  scatterTable (nodeRectangles u.prime u.exponent) (selectedAt u.prime u.exponent false)

def spreadGrid (u : BankJob) (x : u.Grid (Terms false u)) : u.Grid (Spread u) :=
  fun r => tableHandler u.H u.i (scatterOp u) (x r)

def spreadCoeff (u : BankJob) (d : Spread u) (a : Terms false u) :=
  scatterFactor (p := u.prime) (k := u.exponent) (m := m u.j) d a

private theorem sameSign {p : ℕ} {A : Type} {a b : DecidableEq A} {d : A} {z : Bool × A} :
    @signed A a p d z = @signed A b p d z := by rw [Subsingleton.elim a b]

theorem scatterLinear (u : BankJob) (x : Terms false u → Fiber u.H u.i) (d : Spread u)
    (k : Fin (Group.B u.H u.i).C) :
    scatterOp u x d k = ∑ a, spreadCoeff u d a * x a k := by
  refine (scatterMatrix (p := u.prime) (Q := Fin (m u.j)) (nodeRectangles u.prime u.exponent)
    (selectedAt u.prime u.exponent false) x d k).trans ?_
  exact Finset.sum_congr rfl fun a _ => congrArg (· * x a k) sameSign

theorem scatterHeaders (o : RectOrder) (u : BankJob) :
    scatterFeed (planHeader u.params) = matrixCode (o.terms false u) (o.spreadRows u) (spreadCoeff u) :=
  (congrArg scatterFeed u.planEq).trans (scatterFeed_eq (m := m u.j) u.exp_pos _ (o.code u))

/-- Run the signed scatter table on all physical shifts of the distributed bank. -/
theorem scatterChain (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (Terms false (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (o.terms false (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (o.spreadRows (atPacket H (i j)))
      (fun r => tableHandler H (i j) (scatterOp (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n := by
  let _ : ∀ u, Nonempty (Terms false u) := fun _ => ⟨.inl (.inl (fun _ _ => 0))⟩
  exact matrixChain (A := Terms false) (D := Spread) (o.terms false) (o.termsPerm false) (o.termsDom false)
    o.spreadRows o.spreadDom scatterOp spreadCoeff scatterLinear scatterFeed_poly o.scatterHeaders

#print axioms scatterChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
