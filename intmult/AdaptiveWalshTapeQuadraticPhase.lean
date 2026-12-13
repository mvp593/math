/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedPlans
import AdaptiveWalshTapeExceptional
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.IntegerMultiplication.Code.Pace

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open Matrix
open scoped BigOperators
open private countTrueTally countTrueTally_poly ofFn_true_count from AdaptiveWalshTapeExceptional
open private axes from AdaptiveWalshChargedPlans

private def fieldWord {A : ℕ} (x : KernelPass.Bits A) : Word :=
  List.ofFn fun i => x i == 1

private def tapeDotParity (p : Word × Word) : Bool :=
  (Carry.half (countTrueTally (lock (fun q => q.1 && q.2) false false p))).2

private theorem tapeDotParity_poly : Poly tapeDotParity := by
  have both : Easy (fun q : Bool × Bool => q.1 && q.2) := Easy.finite _
  exact (easy_lock _ both false false).poly.compose
    (countTrueTally_poly.compose (Carry.halfCost.compose Easy.snd).poly)

private theorem tapeDotParity_correct {A : ℕ} (x y : KernelPass.Bits A) :
    tapeDotParity (fieldWord x, fieldWord y) = ((x ⬝ᵥ y) == 1) := by
  have aligned : lock (fun q => q.1 && q.2) false false (fieldWord x, fieldWord y) =
      List.ofFn (fun i => (x i == 1) && (y i == 1)) := by
    unfold fieldWord lock
    simp only [List.ofFn_eq_map, fair, List.map_map, Function.comp_def]
  have digitProd (a b : ZMod 2) :
      digit ((a == 1) && (b == 1)) = (a * b).val := by decide +revert
  have dot : (x ⬝ᵥ y).val = (∑ i, (x i * y i).val) % 2 := by
    have cast : (↑(∑ i, (x i * y i).val) : ZMod 2) = x ⬝ᵥ y := by
      simp [dotProduct]
    rw [← cast, ZMod.val_natCast]
  have digitField (a : ZMod 2) : digit (a == 1) = a.val := by decide +revert
  have injective : Function.Injective digit := by decide +revert
  apply injective
  simp only [tapeDotParity, aligned, Carry.half_v, countTrueTally, List.length_map,
    ofFn_true_count, digitProd, Carry.parity_d, digitField, dot]

/-- Evaluate one column from the encoded address and the literal quadratic
coefficient rows. The same tape command works for all arities. -/
def walshTapeQuadraticPhase (p : Word × List Word) : Bool :=
  tapeDotParity (p.1, polyPush tapeDotParity p)

theorem walshTapeQuadraticPhase_poly : Poly walshTapeQuadraticPhase :=
  (Easy.fst.poly.pair (Poly.push [] [] tapeDotParity_poly)).compose tapeDotParity_poly

theorem walshTapeQuadraticPhase_correct {A : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2))
    (x : KernelPass.Bits A) :
    walshTapeQuadraticPhase (fieldWord x, walshQuadraticRows q) = ((x ⬝ᵥ (q *ᵥ x)) == 1) := by
  have eval : polyPush tapeDotParity (fieldWord x, walshQuadraticRows q) = fieldWord (q *ᵥ x) := by
    unfold polyPush walshQuadraticRows fieldWord
    rw [List.map_ofFn]
    congr 1
    funext i
    change tapeDotParity (fieldWord x, fieldWord (fun j => q i j)) = ((q *ᵥ x) i == 1)
    rw [tapeDotParity_correct]
    exact congrArg (fun a : ZMod 2 => a == 1) (dotProduct_comm x (fun j => q i j))
  rw [walshTapeQuadraticPhase, eval, tapeDotParity_correct]

theorem walshTapeChargedCenterPhase_correct (m b p : ℕ) (x : KernelPass.Bits (axes m b p)) :
    walshTapeQuadraticPhase (fieldWord x, walshQuadraticRows (walshChargedCenterCoefficients m b p)) =
      (walshChargedCenterPhase m b p x == 1) := by
  rw [walshTapeQuadraticPhase_correct, walshChargedCenterCoefficients_eval]

private def updateAddressSign (rows : List Word) (column : Word) (parity : Bool) : Bool :=
  parity ^^ walshTapeQuadraticPhase (column, rows)

/-- The phase of a tensor address is the parity of the individual
column phases. The coefficient array is carried through the scan. -/
def walshTapeQuadraticAddress (p : List Word × List Word) : Bool :=
  p.1.foldl (fun acc column => updateAddressSign p.2 column acc) false

#print axioms walshTapeQuadraticPhase_poly
#print axioms walshTapeChargedCenterPhase_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
