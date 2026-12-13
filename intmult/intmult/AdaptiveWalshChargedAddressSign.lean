/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeQuadraticPhase
import OAI.Computability.NearSquareRoot.KernelScaleStream

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open Matrix
open scoped BigOperators
open private axes from AdaptiveWalshChargedPlans
open private fieldWord updateAddressSign from AdaptiveWalshTapeQuadraticPhase

/-- Encode the two binary letters in each physical tensor column. -/
def walshSignColumns {A : ℕ} (columns : List (Column A)) : List Word :=
  columns.flatMap fun c => [fieldWord (letterAt c 0), fieldWord (letterAt c 1)]

private theorem addressSignSum {A : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2))
    (columns : List (Column A)) (a : ZMod 2) :
    (walshSignColumns columns).foldl
        (fun acc c => updateAddressSign (walshQuadraticRows q) c acc)
        (a == 1) =
      ((a + (columns.map fun c => letterAt c 0 ⬝ᵥ (q *ᵥ letterAt c 0) +
        letterAt c 1 ⬝ᵥ (q *ᵥ letterAt c 1)).sum) == 1) := by
  have xor_eq (a b : ZMod 2) : ((a == 1) ^^ (b == 1)) = ((a + b) == 1) := by decide +revert
  induction columns generalizing a with
  | nil => simp [walshSignColumns]
  | cons c cs ih =>
    let phase (x : KernelPass.Bits A) := x ⬝ᵥ (q *ᵥ x)
    simp only [walshSignColumns, List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, updateAddressSign, walshTapeQuadraticPhase_correct, xor_eq]
    simpa only [walshSignColumns, List.map_cons, List.sum_cons, ← add_assoc, phase, updateAddressSign] using
      (ih ((a + phase (letterAt c 0)) + phase (letterAt c 1)))

/-- This scalar uses the tape-computed parity and the constant magnitudes
needed by a charged center's scale instruction. -/
def walshTapeQuadraticScalar (p : List Word × List Word) : KernelScaleStream.ScalarWord :=
  (walshTapeQuadraticAddress p, [true], [])

/-- The compact runtime scalar is the diagonal entry of the scale plan on
the same paired address. -/
theorem walshTapeQuadraticScalar_correct {A h : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2))
    (x : Addr A h) :
    KernelScaleStream.wordValue (walshTapeQuadraticScalar
      (walshSignColumns (List.ofFn x), walshQuadraticRows q)) =
        (signPass (fun y => y ⬝ᵥ (q *ᵥ y))).eval h (0,x) (0,x) := by
  let phase (y : KernelPass.Bits A) := y ⬝ᵥ (q *ᵥ y)
  have parity :
      walshTapeQuadraticAddress (walshSignColumns (List.ofFn x), walshQuadraticRows q) =
        ((∑ c, (phase (letterAt (x c) 0) + phase (letterAt (x c) 1))) == 1) := by
    simpa only [walshTapeQuadraticAddress, zero_add,
      List.map_ofFn, Function.comp_def, List.sum_ofFn, show ((0 : ZMod 2) == 1) = false by decide] using
      addressSignSum q (List.ofFn x) 0
  simp only [walshTapeQuadraticScalar, KernelScaleStream.wordValue, parity, signPass,
    Plan.eval, ite_true, Finset.sum_apply]
  change (if _ then _ else _) / _ = KernelPass.value
    (if (∑ c, (phase (letterAt (x c) 0) + phase (letterAt (x c) 1))) = 0 then (1,0) else (-1,0))
  generalize (∑ c, (phase (letterAt (x c) 0) + phase (letterAt (x c) 1))) = z
  have binary (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
  rcases binary z with rfl | rfl <;>
    norm_num [KernelPass.value, OAI.Computability.IntegerMultiplication.Bits.value,
      OAI.Computability.IntegerMultiplication.Bits.digit]

theorem walshTapeChargedAddressSign_correct (m b p h : ℕ) (x : Addr (axes m b p) h) :
    KernelScaleStream.wordValue (walshTapeQuadraticScalar
      (walshSignColumns (List.ofFn x), walshQuadraticRows (walshChargedCenterCoefficients m b p))) =
        (signPass (walshChargedCenterPhase m b p)).eval h (0,x) (0,x) := by
  simpa only [walshChargedCenterCoefficients_eval] using
    walshTapeQuadraticScalar_correct (walshChargedCenterCoefficients m b p) x

#print axioms walshTapeChargedAddressSign_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
