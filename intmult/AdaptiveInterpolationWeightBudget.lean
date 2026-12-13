/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeResources
import AdaptiveInterpolationLagrangeWeights

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private hermiteLongShort_poly from AdaptiveHermiteTapeResources
open private interpolationDeleteNodeWord_easy from AdaptiveInterpolationGeneratedWeights

private theorem interpolationSignedWordProduct_poly : Poly interpolationSignedWordProduct := by
  let I := Tally × (Word × Word)
  let input (p : I) := (p.1,
    (interpolationSignedDecode p.2.1, interpolationSignedDecode p.2.2))
  have prep : Easy input := by
    unfold input
    fun_prop
  let R := Tally × ((Bool × Word) × (Bool × Word))
  let signs (p : R) := (p.2.1.1, p.2.2.1)
  let args (p : R) : LongShortInput := (p.1, (p.2.1.2, p.2.2.2))
  have signsEasy : Easy signs := by unfold signs; fun_prop
  have argsEasy : Easy args := by unfold args; fun_prop
  have xor : Easy (fun p : Bool × Bool => Bool.xor p.1 p.2) := Easy.finite _
  have encode : Easy interpolationSignedEncode := by unfold interpolationSignedEncode; fun_prop
  exact prep.poly.compose (((signsEasy.compose xor).poly.pair
    (argsEasy.poly.compose hermiteLongShort_poly)).compose encode.poly)

private abbrev WeightTableInput := List Word × ((Tally × Tally) × Tally)

private def weightTableFactors (p : WeightTableInput) : List Word :=
  interpolationDeleteNodeWord (p.1, p.2.1.1)

private def weightFromTable (p : WeightTableInput) : Word :=
  let width := p.2.1.2
  let factors := weightTableFactors p
  interpolationSignedWordProduct (width,
    (Iter.pick (default : Word) (interpolationFactorDynamicSequenceFold factors width, p.2.2),
      Iter.pick (default : Word) (interpolationFactorDynamicSequenceFold
        (interpolationUnitFactors factors) width, p.2.1.1)))

private theorem weightFromTable_poly : Poly weightFromTable := by
  have selectDelete : Easy (fun p : WeightTableInput => (p.1, p.2.1.1)) := by fun_prop
  have factors : Easy weightTableFactors := selectDelete.compose interpolationDeleteNodeWord_easy
  have units : Easy interpolationUnitFactors := by
    unfold interpolationUnitFactors interpolationUnitFactor
    fun_prop
  have width : Easy (fun p : WeightTableInput => p.2.1.2) := by fun_prop
  have coefficient : Easy (fun p : WeightTableInput => p.2.2) := by fun_prop
  have node : Easy (fun p : WeightTableInput => p.2.1.1) := by fun_prop
  have takeRow : Easy (fun p : Tally × List Word => p.2) := Easy.snd
  have row : Poly (fun p : List Word × Tally =>
      interpolationFactorDynamicSequenceFold p.1 p.2) :=
    hermiteFactorSequence_poly.compose takeRow.poly
  have pick : Easy (fun p : List Word × Tally => Iter.pick (default : Word) p) :=
    Iter.facile (x := (default : Word))
  have numerator := ((factors.pair width).poly.compose row).pair coefficient.poly
  have binomial := (((factors.compose units).pair width).poly.compose row).pair node.poly
  exact (width.poly.pair ((numerator.compose pick.poly).pair
    (binomial.compose pick.poly))).compose interpolationSignedWordProduct_poly

private def weightTableInput (p : GeneratedLagrangeWeightInput) : WeightTableInput :=
  (sharedSampleNodeWordPrefix (p.1.1.1, p.1.1.2.1), ((p.1.1.2.2, p.1.2), p.2))

def interpolationWeightEnvelope (p : GeneratedLagrangeWeightInput) : ℕ :=
  size p + (p.1.1.1.length + 1) * 2 ^ p.1.1.1.length + 1

/-- The node candidates are enumerated once. All subsequent polynomial work
runs on the compact header and candidate list, separate from the sample bank. -/
theorem generatedLagrangeWeight_polynomialBudget :
    ∃ C d : ℕ,
      let work (p : GeneratedLagrangeWeightInput) :=
        20 * interpolationWeightEnvelope p + C * (4 * interpolationWeightEnvelope p) ^ d
      BoundedTask work (fun p => size p + work p) send (fun p => send (generatedLagrangeWeight p)) := by
  obtain ⟨_, ⟨d, C, charge⟩, eval⟩ := weightFromTable_poly
  refine ⟨C, d, ?_⟩
  let I := GeneratedLagrangeWeightInput
  let ready (p : I) := ((p.1.1.1, p.1.1.2.1), ((p.1.1.2.2, p.1.2), p.2))
  have setup : Easy ready := by unfold ready; fun_prop
  have enumerate := (sharedSampleNodeWordPrefix_computes.on
    (Prod.fst : (Tally × Tally) × ((Tally × Tally) × Tally) → Tally × Tally)).left
    (fun p : (Tally × Tally) × ((Tally × Tally) × Tally) => send p.2)
  let enumerationTime (p : I) := 12 * (p.1.1.1.length + 1) * 2 ^ p.1.1.1.length +
    size (scalingRunWords p.1.1.1.length, p.1.1.2.1)
  have enumerateReady : Task enumerationTime (fun p => send (ready p))
      (fun p => send (weightTableInput p)) := by
    exact (enumerate.on ready).conform (fun _ => rfl) (fun p => by simp [ready, send_prod])
      (fun p => by simp [weightTableInput, ready, send_prod])
  have setupTask : Computes size ready := setup
  have listing := setupTask.compose enumerateReady
  have listingTask : Computes (fun p : I => size p + enumerationTime p) weightTableInput := by
    exact listing
  have complete := listingTask.compose ((eval.mono charge).on weightTableInput)
  let k (p : I) := (p.1.1.1.length + 1) * 2 ^ p.1.1.1.length
  have tableSize (p : I) : size (scalingRunWords p.1.1.1.length) = 2 * k p + 1 := by
    rw [scalingRunWords_size]
    unfold k
    ring
  have prefixSize (p : I) : size (weightTableInput p).1 ≤ 2 * k p + 1 := by
    rw [← tableSize]
    change size ((scalingRunWords p.1.1.1.length).take p.1.1.2.1.length) ≤ _
    simpa only [List.map_id] using
      size_prefix_map_bank (scalingRunWords p.1.1.1.length) id p.1.1.2.1.length
  have preparedSize (p : I) : size (weightTableInput p) + 1 ≤ 4 * interpolationWeightEnvelope p := by
    have h := prefixSize p
    change size (sharedSampleNodeWordPrefix (p.1.1.1, p.1.1.2.1)) ≤ 2 * k p + 1 at h
    simp only [weightTableInput, interpolationWeightEnvelope, size_prod]
    change _ ≤ 4 * (_ + k p + 1)
    omega
  have time (p : I) : size p + enumerationTime p ≤ 20 * interpolationWeightEnvelope p := by
    have countSize : size p.1.1.2.1 ≤ size p := by
      change size p.1.1.2.1 ≤ size (p.1, p.2)
      simp only [size_prod]
      omega
    have clock : enumerationTime p = 12 * k p + (2 * k p + 1 + size p.1.1.2.1 + 1) := by
      unfold enumerationTime
      rw [size_prod, tableSize, Nat.mul_assoc]
    rw [clock]
    change size p + (12 * k p + (2 * k p + 1 + size p.1.1.2.1 + 1)) ≤
      20 * (size p + k p + 1)
    omega
  have amount (p : I) :
      size p + enumerationTime p + C * (size (weightTableInput p) + 1) ^ d ≤
        20 * interpolationWeightEnvelope p + C * (4 * interpolationWeightEnvelope p) ^ d :=
    Nat.add_le_add (time p) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (preparedSize p) d))
  have result : Computes
      (fun p : I => 20 * interpolationWeightEnvelope p + C * (4 * interpolationWeightEnvelope p) ^ d)
      generatedLagrangeWeight := by
    exact (complete.mono amount).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact BoundedTask.of_time result

theorem interpolationWeightEnvelope_le (r height count node width coefficient : ℕ)
    (heightBound : height ≤ 2 * r) (countBound : count ≤ 2 * r)
    (nodeBound : node ≤ count) (coefficientBound : coefficient ≤ count)
    (widthBound : width ≤ count * (height + 1) + 1)
    (candidateBound : 2 ^ height ≤ 4 * r) :
    interpolationWeightEnvelope
      (((tally height, (tally count, tally node)), tally width), tally coefficient) ≤
        64 * (r + 1) ^ 2 := by
  have register : width ≤ (2 * r) * (2 * r + 1) + 1 :=
    widthBound.trans (Nat.add_le_add_right
      (Nat.mul_le_mul countBound (Nat.add_le_add_right heightBound 1)) 1)
  have enumeration : (height + 1) * 2 ^ height ≤ (2 * r + 1) * (4 * r) :=
    Nat.mul_le_mul (Nat.add_le_add_right heightBound 1) candidateBound
  simp only [interpolationWeightEnvelope, size_prod, size_tally, tally_length]
  nlinarith only [heightBound, countBound, nodeBound, coefficientBound, register, enumeration]

#print axioms generatedLagrangeWeight_polynomialBudget
#print axioms interpolationWeightEnvelope_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
