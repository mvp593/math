/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedWeights
import AdaptiveInterpolationGeneratedSemantics

/-! A physically bounded signed-binomial table generator.

The Lagrange factorial multiplier `(-1)^(d-j) * choose(d,j)` is the
coefficient vector of `(X - 1)^d`.  We produce that vector with the existing
bounded signed factor recurrence, so no `Nat.choose` evaluation is hidden in
the tape program. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def interpolationUnitFactor : Word := [true]

def interpolationUnitFactors (nodes : List Word) : List Word :=
  nodes.map (fun _ => interpolationUnitFactor)

theorem interpolationUnitFactors_bounded :
    ∃ time space, BoundedTask time space
      (fun nodes : List Word => send nodes)
      (fun nodes => send (interpolationUnitFactors nodes)) := by
  have h : Easy interpolationUnitFactors := by
    unfold interpolationUnitFactors interpolationUnitFactor
    fun_prop
  exact ⟨_, _, BoundedTask.of_time h⟩

/-! The single generated signed-binomial row.  The input contains only the
unary degree, node height, and coefficient-register width.  The only dynamic
list fed to the factor engine is generated internally from the pinned node
prefix and transformed to the constant root `1`. -/

def interpolationSignedBinomialFactors
    (height nodeCount index : Tally) : List Word :=
  interpolationUnitFactors
    (interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (height, nodeCount), index))

def interpolationSignedBinomialRow
    (height nodeCount index : Tally) (width : Tally) : List Word :=
  interpolationFactorDynamicSequenceFold
    (interpolationSignedBinomialFactors height nodeCount index) width

private theorem interpolationIntegerFactorPolynomial_fold
    (factors : List ℕ) (initial : Polynomial ℤ) :
    factors.foldl (fun p factor =>
      p * (Polynomial.X - Polynomial.C (factor : ℤ))) initial =
      initial * (factors.map (fun factor : ℕ =>
        Polynomial.X - Polynomial.C (factor : ℤ))).prod := by
  induction factors generalizing initial with
  | nil => simp
  | cons factor factors ih =>
      change List.foldl (fun p factor =>
        p * (Polynomial.X - Polynomial.C (factor : ℤ))) initial
          (factor :: factors) = _
      rw [List.foldl_cons]
      rw [ih (initial * (Polynomial.X - Polynomial.C (factor : ℤ)))]
      simp only [List.map_cons, List.prod_cons]
      ring

private theorem interpolationIntegerOneFactorPolynomial (k : ℕ) :
    interpolationIntegerFactorPolynomial (List.replicate k 1) =
      (List.replicate k (Polynomial.X - Polynomial.C (1 : ℤ))).prod := by
  unfold interpolationIntegerFactorPolynomial
  rw [interpolationIntegerFactorPolynomial_fold]
  simp

private theorem interpolationUnitFactorPolynomialProduct_pow (k : ℕ) :
    (List.replicate k (Polynomial.X - Polynomial.C (1 : ℤ))).prod =
      (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show k + 1 = k + 1 by rfl, List.replicate_add, List.prod_append]
      simp [ih, pow_succ]

theorem interpolationIntegerOneFactorCoefficient_signedBinomial
    (degree n : ℕ) :
    (interpolationPolynomialOfCoefficients
      (interpolationIntegerFactorCoefficients (List.replicate degree 1))).coeff n =
      (-1 : ℤ) ^ (degree - n) * (degree.choose n : ℤ) := by
  rw [interpolationIntegerFactorCoefficients_polynomial,
    interpolationIntegerOneFactorPolynomial,
    interpolationUnitFactorPolynomialProduct_pow]
  have hlin : Polynomial.X - Polynomial.C (1 : ℤ) =
      Polynomial.X + Polynomial.C (-1 : ℤ) := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
  rw [hlin, Polynomial.coeff_X_add_C_pow]

private theorem interpolationIntegerOneFactorCoefficient_bound
    (degree k n : ℕ) (hk : k ≤ degree) :
    |(interpolationIntegerFactorCoefficients (List.replicate k 1))[n]?.getD 0| <
      (2 : ℤ) ^ (degree + 1) := by
  have hpoly := interpolationIntegerFactorCoefficients_polynomial
    (List.replicate k 1)
  have hcoeff := interpolationPolynomialOfCoefficients_coeff
    (interpolationIntegerFactorCoefficients (List.replicate k 1)) n
  rw [hpoly, interpolationIntegerOneFactorPolynomial] at hcoeff
  have hroots : ∀ root ∈ List.replicate k 1, root ≤ 1 := by
    intro root hroot
    simp only [List.mem_replicate] at hroot
    omega
  have hprod := interpolationLinearFactorProduct_coefficient_bound
    1 (List.replicate k 1) hroots n
  have hpow : ((1 + (1 : ℤ)) ^ k) ≤ (2 : ℤ) ^ degree := by
    have hk' : k ≤ degree := hk
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hk')
  have hsmall : (2 : ℤ) ^ degree < (2 : ℤ) ^ (degree + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) degree]
  rw [← hcoeff]
  have hprod' : |(List.replicate k
      (Polynomial.X - Polynomial.C (1 : ℤ))).prod.coeff n| ≤
        (2 : ℤ) ^ k := by
    simpa [List.map_replicate] using hprod
  exact lt_of_le_of_lt (hprod'.trans hpow) hsmall

private theorem interpolationSignedMagnitude_abs (x : Word) :
    |signedMagnitudeValue (interpolationSignedDecode x)| =
      (value (interpolationSignedDecode x).2 : ℤ) := by
  cases h : interpolationSignedDecode x with
  | mk sign magnitude =>
      cases sign <;> simp [signedMagnitudeValue]

private theorem interpolationSignedBinomialRow_word_bound
    (degree k : ℕ) (width : Tally) (hk : k ≤ degree)
    (hsem : interpolationFactorRowSignedValues
      (interpolationFactorDynamicSequenceFold
        (List.replicate k interpolationUnitFactor) width) =
      interpolationIntegerFactorCoefficients (List.replicate k 1)) :
    ∀ word ∈ interpolationFactorDynamicSequenceFold
        (List.replicate k interpolationUnitFactor) width,
      value (interpolationSignedDecode word).2 < 2 ^ (degree + 1) := by
  intro word hword
  have hmem : signedMagnitudeValue (interpolationSignedDecode word) ∈
      interpolationIntegerFactorCoefficients (List.replicate k 1) := by
    rw [← hsem]
    exact List.mem_map.mpr ⟨word, hword, rfl⟩
  obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.mp hmem
  have hcoeff := interpolationIntegerOneFactorCoefficient_bound degree k n hk
  have hcoeff' : |signedMagnitudeValue (interpolationSignedDecode word)| <
      (2 : ℤ) ^ (degree + 1) := by
    simpa [heq, hn] using hcoeff
  have habs := interpolationSignedMagnitude_abs word
  have hcast : (value (interpolationSignedDecode word).2 : ℤ) <
      (2 : ℤ) ^ (degree + 1) := by simpa [habs] using hcoeff'
  exact_mod_cast hcast

theorem interpolationSignedBinomialFactors_shape
    (degree height : ℕ) (hfit : degree + 1 ≤ 2 ^ height) :
    (interpolationSignedBinomialFactors (tally height)
      (tally (degree + 1)) (tally degree)).length = degree ∧
      ∀ factor ∈ interpolationSignedBinomialFactors (tally height)
        (tally (degree + 1)) (tally degree),
        factor = interpolationUnitFactor ∧ value factor = 1 ∧ factor.length = 1 := by
  have hvalues := interpolationGeneratedNumeratorFactors_values
    degree degree height (Nat.le_refl _) hfit
  constructor
  · have hlen := congrArg List.length hvalues
    simpa [interpolationSignedBinomialFactors, interpolationUnitFactors,
      interpolationNumeratorFactorValues_length] using hlen
  · intro factor hfactor
    simp only [interpolationSignedBinomialFactors, interpolationUnitFactors,
      List.mem_map] at hfactor
    rcases hfactor with ⟨root, _, rfl⟩
    simp [interpolationUnitFactor]

private theorem interpolationSignedBinomialPrefix_values
    (degree width : ℕ) (hwidth : degree + 3 ≤ width) :
    ∀ k ≤ degree,
      interpolationFactorRowSignedValues
        (interpolationFactorDynamicSequenceFold
          (List.replicate k interpolationUnitFactor) (tally width)) =
      interpolationIntegerFactorCoefficients (List.replicate k 1) := by
  intro k
  induction k with
  | zero =>
      intro _
      change [signedMagnitudeValue (interpolationSignedDecode
        (interpolationSignedEncode (false, [true])))] = [1]
      rw [interpolationSignedDecode_encode]
      simp [signedMagnitudeValue, value_cons]
  | succ k ih =>
      intro hk
      have hk' : k ≤ degree := by omega
      have hprev := ih hk'
      let row := interpolationFactorDynamicSequenceFold
        (List.replicate k interpolationUnitFactor) (tally width)
      have hrowBound := interpolationSignedBinomialRow_word_bound
        degree k (tally width) hk' hprev
      have hleft : ∀ node ∈ interpolationFactorNodes row,
          value (interpolationSignedDecode node.1).2 < 2 ^ (degree + 1) := by
        intro node hnode
        have hp := List.of_mem_zip hnode
        rcases List.mem_cons.mp hp.1 with hz | hw
        · rw [hz]
          simp [interpolationSignedZero, interpolationSignedEncode,
            interpolationSignedDecode, cutLists, tally]
        · exact hrowBound node.1 hw
      have hright : ∀ node ∈ interpolationFactorNodes row,
          value (interpolationSignedDecode node.2).2 < 2 ^ (degree + 1) := by
        intro node hnode
        have hp := List.of_mem_zip hnode
        rcases List.mem_append.mp hp.2 with hw | hz
        · exact hrowBound node.2 hw
        · rcases List.mem_singleton.mp hz with heq
          rw [heq]
          simp [interpolationSignedZero, interpolationSignedEncode,
            interpolationSignedDecode, cutLists, tally]
      have hfactor : value interpolationUnitFactor < 2 ^ 1 := by
        norm_num [interpolationUnitFactor]
      have hfactorWidth : 0 < 1 := by omega
      have hwidth' : (degree + 1) + 1 + 1 ≤ (tally width).length := by
        simp [tally_length]
        omega
      have hstep := interpolationFactorRow_semantic_step
        interpolationUnitFactor (tally width) row (degree + 1) 1
        hfactor hfactorWidth hwidth' hleft hright
      have hprev' : interpolationFactorRowSignedValues row =
          interpolationIntegerFactorCoefficients (List.replicate k 1) := by
        simpa [row] using hprev
      simp only [interpolationFactorRowValueRecurrence] at hstep
      rw [hprev'] at hstep
      have hrec : interpolationFactorRowSignedValues
          ((interpolationFactorNodes row).map
            (interpolationFactorResult interpolationUnitFactor (tally width))) =
          interpolationIntegerValueRecurrence 1
            (interpolationIntegerFactorCoefficients (List.replicate k 1)) := by
        simpa [interpolationFactorRowValueRecurrence, interpolationUnitFactor,
          interpolationIntegerValueRecurrence] using hstep
      have hrep : List.replicate (k + 1) interpolationUnitFactor =
          List.replicate k interpolationUnitFactor ++ [interpolationUnitFactor] := by
        rw [List.replicate_add]
        simp
      have hrow : interpolationFactorDynamicSequenceFold
          (List.replicate (k + 1) interpolationUnitFactor) (tally width) =
          (interpolationFactorNodes row).map
            (interpolationFactorResult interpolationUnitFactor (tally width)) := by
        simp [interpolationFactorDynamicSequenceFold, hrep, row,
          List.foldl_append]
      rw [hrow]
      have hcoeff : interpolationIntegerFactorCoefficients
          (List.replicate (k + 1) 1) =
          interpolationIntegerValueRecurrence 1
            (interpolationIntegerFactorCoefficients (List.replicate k 1)) := by
        have hrepInt : List.replicate (k + 1) (1 : ℕ) =
            List.replicate k 1 ++ [1] := by
          rw [List.replicate_add]
          simp
        unfold interpolationIntegerFactorCoefficients
        rw [hrepInt, List.foldl_append]
        simp [interpolationIntegerValueRecurrence]
      rw [hcoeff]
      exact hrec

theorem interpolationSignedBinomialRow_values
    (degree height width : ℕ) (hfit : degree + 1 ≤ 2 ^ height)
    (hwidth : degree + 3 ≤ width) :
    interpolationFactorRowSignedValues
      (interpolationSignedBinomialRow (tally height)
        (tally (degree + 1)) (tally degree) (tally width)) =
      interpolationIntegerFactorCoefficients (List.replicate degree 1) := by
  have hshape := interpolationSignedBinomialFactors_shape degree height hfit
  have hfactors : interpolationSignedBinomialFactors (tally height)
      (tally (degree + 1)) (tally degree) =
      List.replicate degree interpolationUnitFactor := by
    calc
      _ = List.replicate
          (interpolationSignedBinomialFactors (tally height)
            (tally (degree + 1)) (tally degree)).length interpolationUnitFactor :=
            List.eq_replicate_length.mpr (by
              intro factor hfactor
              exact (hshape.2 factor hfactor).1)
      _ = List.replicate degree interpolationUnitFactor := by rw [hshape.1]
  rw [interpolationSignedBinomialRow, hfactors]
  exact interpolationSignedBinomialPrefix_values degree width hwidth degree (by omega)

theorem interpolationSignedBinomialRow_coefficient
    (degree height width n : ℕ) (hfit : degree + 1 ≤ 2 ^ height)
    (hwidth : degree + 3 ≤ width) :
    (interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues
        (interpolationSignedBinomialRow (tally height)
          (tally (degree + 1)) (tally degree) (tally width)))).coeff n =
      (-1 : ℤ) ^ (degree - n) * (degree.choose n : ℤ) := by
  rw [interpolationSignedBinomialRow_values degree height width hfit hwidth]
  exact interpolationIntegerOneFactorCoefficient_signedBinomial degree n

/-- The generated unit-factor denominator row has the same binomial values
for every deleted node, not only for the last slot. The table and index remain
the actual ordered generated data; deleting any valid slot leaves `degree`
one-factors after the unit encoding. -/
theorem interpolationSignedBinomialRow_values_atIndex
    (degree index height width : ℕ) (hindex : index ≤ degree)
    (hfit : degree + 1 ≤ 2 ^ height) (hwidth : degree + 3 ≤ width) :
    interpolationFactorRowSignedValues
      (interpolationSignedBinomialRow (tally height)
        (tally (degree + 1)) (tally index) (tally width)) =
      interpolationIntegerFactorCoefficients (List.replicate degree 1) := by
  have hvalues := interpolationGeneratedNumeratorFactors_values
    degree index height hindex hfit
  have hlen : (interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)),
        tally index)).length = degree := by
    have hm := congrArg List.length hvalues
    rw [interpolationNumeratorFactorValues_length degree index hindex] at hm
    simpa using hm
  have hfactors : interpolationSignedBinomialFactors (tally height)
      (tally (degree + 1)) (tally index) =
      List.replicate degree interpolationUnitFactor := by
    calc
      _ = List.replicate (interpolationDeleteNodeWord
          (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)),
            tally index)).length interpolationUnitFactor := by
          simp [interpolationSignedBinomialFactors, interpolationUnitFactors]
      _ = List.replicate degree interpolationUnitFactor := by rw [hlen]
  rw [interpolationSignedBinomialRow, hfactors]
  exact interpolationSignedBinomialPrefix_values degree width hwidth degree (by omega)

theorem interpolationSignedBinomialRow_coefficient_atIndex
    (degree index height width n : ℕ) (hindex : index ≤ degree)
    (hfit : degree + 1 ≤ 2 ^ height) (hwidth : degree + 3 ≤ width) :
    (interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues
        (interpolationSignedBinomialRow (tally height)
          (tally (degree + 1)) (tally index) (tally width)))).coeff n =
      (-1 : ℤ) ^ (degree - n) * (degree.choose n : ℤ) := by
  rw [interpolationSignedBinomialRow_values_atIndex
    degree index height width hindex hfit hwidth]
  exact interpolationIntegerOneFactorCoefficient_signedBinomial degree n

set_option maxHeartbeats 5000000
theorem interpolationSignedBinomialRow_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (Tally × (Tally × Tally)) × Tally => send p)
      (fun p => send (p.2,
        interpolationSignedBinomialRow p.1.1 p.1.2.1 p.1.2.2 p.2)) := by
  obtain ⟨genTime, genSpace, gen⟩ := interpolationGeneratedNumeratorFactors_bounded
  obtain ⟨onesTime, onesSpace, ones⟩ := interpolationUnitFactors_bounded
  obtain ⟨rowTime, rowSpace, row⟩ := interpolationFactorDynamicSequence_bounded
  let genOn := gen.on (fun p : (Tally × (Tally × Tally)) × Tally => p.1)
  let genPark := genOn.left (fun p : (Tally × (Tally × Tally)) × Tally => send p.2)
  have generated : BoundedTask
      (fun p : (Tally × (Tally × Tally)) × Tally => genTime p.1)
      (fun p => genSpace p.1 + (send p.2).count)
      (fun p : (Tally × (Tally × Tally)) × Tally => send p)
      (fun p => send (interpolationDeleteNodeWord
        (sharedSampleNodeWordPrefix (p.1.1, p.1.2.1), p.1.2.2), p.2)) :=
    genPark.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => by simp [send_prod])
  let factorPair (p : (Tally × (Tally × Tally)) × Tally) :=
    (interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (p.1.1, p.1.2.1), p.1.2.2), p.2)
  let unitPair (p : (Tally × (Tally × Tally)) × Tally) :=
    (interpolationUnitFactors (factorPair p).1, p.2)
  let onesOn := ones.on (fun p : List Word × Tally => p.1)
  let onesPark := onesOn.left (fun p : List Word × Tally => send p.2)
  let onesReady := generated.compose (onesPark.on factorPair)
  let full := onesReady.compose (row.on unitPair)
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [send_prod]) (fun _ => rfl)⟩

def interpolationSignedWordProduct (p : Tally × (Word × Word)) : Word :=
  let left := interpolationSignedDecode p.2.1
  let right := interpolationSignedDecode p.2.2
  interpolationSignedEncode
    (Bool.xor left.1 right.1,
      longShortWordMul (p.1, (left.2, right.2)))

/-- Value contract for the physically bounded signed product. The explicit
product-fit premise is precisely what makes LongShortMul's low word exact. -/
theorem interpolationSignedWordProduct_value_correct
    (p : Tally × (Word × Word))
    (hfit : value (interpolationSignedDecode p.2.1).2 *
      value (interpolationSignedDecode p.2.2).2 < 2 ^ p.1.length) :
    signedMagnitudeValue (interpolationSignedDecode
      (interpolationSignedWordProduct p)) =
      signedMagnitudeValue (interpolationSignedDecode p.2.1) *
        signedMagnitudeValue (interpolationSignedDecode p.2.2) := by
  let left := interpolationSignedDecode p.2.1
  let right := interpolationSignedDecode p.2.2
  have hmul := longShortWordMul_low (p.1, (left.2, right.2))
  have hvalue : value (longShortWordMul (p.1, (left.2, right.2))) =
      value left.2 * value right.2 := by
    rw [hmul.2, Nat.mod_eq_of_lt]
    exact hfit
  have hproduct : signedMagnitudeValue
      (Bool.xor left.1 right.1,
        longShortWordMul (p.1, (left.2, right.2))) =
      signedMagnitudeValue left * signedMagnitudeValue right := by
    cases hleft : left.1 <;> cases hright : right.1 <;>
      simp [signedMagnitudeValue, hleft, hright, hvalue, Bool.xor] <;>
      push_cast <;> ring
  unfold interpolationSignedWordProduct
  rw [interpolationSignedDecode_encode]
  exact hproduct

theorem interpolationSignedWordProduct_bounded :
    ∃ time space, BoundedTask time space
      (fun p : Tally × (Word × Word) => send p)
      (fun p => send (interpolationSignedWordProduct p)) := by
  let prepare (p : Tally × (Word × Word)) :=
    ((p.1, ((interpolationSignedDecode p.2.1).2,
      (interpolationSignedDecode p.2.2).2)),
      Bool.xor (interpolationSignedDecode p.2.1).1
        (interpolationSignedDecode p.2.2).1)
  have prepareEasy : Easy prepare := by
    unfold prepare
    have hsign : Easy (fun p : Tally × (Word × Word) =>
        Bool.xor (interpolationSignedDecode p.2.1).1
          (interpolationSignedDecode p.2.2).1) := by
      have hx : Easy (fun p : Bool × Bool => Bool.xor p.1 p.2) := Easy.finite _
      have hp : Easy (fun p : Tally × (Word × Word) =>
          ((interpolationSignedDecode p.2.1).1,
            (interpolationSignedDecode p.2.2).1)) := by fun_prop
      exact hp.compose hx
    have hinput : Easy (fun p : Tally × (Word × Word) =>
        (p.1, ((interpolationSignedDecode p.2.1).2,
          (interpolationSignedDecode p.2.2).2))) := by fun_prop
    exact hinput.pair hsign
  let prepareTask0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : Tally × (Word × Word) => size p)
      (fun p => (send p).count + size p)
      (fun p => send p)
      (fun p => send (prepare p)) := prepareTask0
  let multiplyPark := (longShortWordMul_bounded.on Prod.fst).left
    (fun p : LongShortInput × Bool => send p.2)
  have multiplyParkPair : BoundedTask
      (fun p : LongShortInput × Bool =>
        8 * (size p.1 + 1) * (p.1.2.2.length + 1))
      (fun p => 8 * (size p.1 + 1) + (send p.2).count)
      (fun p => (send p.1).fork (send p.2))
      (fun p => send (longShortWordMul p.1, p.2)) :=
    multiplyPark.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by simp [send_prod])
  have multiplyParkPacked : BoundedTask
      (fun p : LongShortInput × Bool =>
        8 * (size p.1 + 1) * (p.1.2.2.length + 1))
      (fun p => 8 * (size p.1 + 1) + (send p.2).count)
      (fun p => send p)
      (fun p => send (longShortWordMul p.1, p.2)) :=
    multiplyParkPair.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let post : Easy (fun p : Word × Bool => interpolationSignedEncode (p.2, p.1)) := by
    unfold interpolationSignedEncode
    fun_prop
  let postTask := BoundedTask.of_time post
  let first := prepareTask.compose (multiplyParkPacked.on prepare)
  let postOn := postTask.on (fun p : Tally × (Word × Word) =>
    (longShortWordMul (prepare p).1, (prepare p).2))
  let composed := first.compose postOn
  exact ⟨_, _, composed.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => by
      apply congrArg send
      simp [interpolationSignedWordProduct, prepare])⟩

#print axioms AdaptiveTape.interpolationSignedWordProduct_bounded

#print axioms AdaptiveTape.interpolationUnitFactors_bounded
#print axioms AdaptiveTape.interpolationSignedBinomialFactors_shape
#print axioms AdaptiveTape.interpolationSignedBinomialRow_values
#print axioms AdaptiveTape.interpolationSignedBinomialRow_coefficient
#print axioms AdaptiveTape.interpolationSignedBinomialRow_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
