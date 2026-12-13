/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationLagrangeWeights
import AdaptiveHermiteTapeNumerator

/-! Semantic contracts for the generated common-denominator Lagrange weights.
The one-step hypotheses are intended to be discharged by the concrete
per-row register-fit bounds in `AdaptiveInterpolationGeneratedWeights`; the
fold theorem keeps the physical row trace and exact integer coefficient list
in lockstep. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open Polynomial

def interpolationPhysicalFactorStep (width : Tally) (factor : Word)
    (row : List Word) : List Word :=
  (interpolationFactorNodes row).map
    (fun node => interpolationFactorResult factor width node)

/-- The fit obligations for a physical row frame imply the semantic premise
consumed by the whole-sequence fold theorem. The space/time trace remains the
actual pinned factor update; this is only its exact arithmetic refinement. -/
theorem interpolationPhysicalFactorStep_semantic_of_fit
    (factor : Word) (width : Tally) (row : List Word)
    (baseWidth factorWidth : ℕ)
    (hfactor : value factor < 2 ^ factorWidth)
    (hfactorWidth : 0 < factorWidth)
    (hwidth : baseWidth + factorWidth + 1 ≤ width.length)
    (hleft : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ baseWidth)
    (hright : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.2).2 < 2 ^ baseWidth) :
    interpolationFactorRowSignedValues
        (interpolationPhysicalFactorStep width factor row) =
      interpolationIntegerValueRecurrence (value factor)
        (interpolationFactorRowSignedValues row) := by
  simpa [interpolationPhysicalFactorStep,
    interpolationFactorRowValueRecurrence,
    interpolationIntegerValueRecurrence] using
    interpolationFactorRow_semantic_step factor width row baseWidth factorWidth
      hfactor hfactorWidth hwidth hleft hright

/-- Explicit no-overflow contract for one emitted factor frame. `baseWidth`
bounds the adjacent old coefficients, `factorWidth` bounds the stored factor,
and the third inequality provides the signed merge carry bit. -/
def interpolationFactorFrameFits (width : Tally) (factor : Word)
    (row : List Word) : Prop :=
  ∃ baseWidth factorWidth : ℕ,
    value factor < 2 ^ factorWidth ∧ 0 < factorWidth ∧
    baseWidth + factorWidth + 1 ≤ width.length ∧
    (∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ baseWidth) ∧
    (∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.2).2 < 2 ^ baseWidth)

/-- Recursive fit certificate follows the actual row emitted by each physical
factor transition. This is the per-frame interface expected from the frame
scheduler, rather than a bound on unrelated intermediate rows. -/
def interpolationFactorSequenceFits (width : Tally) :
    List Word → List Word → Prop
  | [], _ => True
  | factor :: rest, row =>
      interpolationFactorFrameFits width factor row ∧
      interpolationFactorSequenceFits width rest
        (interpolationPhysicalFactorStep width factor row)

theorem interpolationFactorSequenceFold_values_of_frame_fits
    (factors : List Word) (width : Tally) (initial : List Word)
    (hfits : interpolationFactorSequenceFits width factors initial) :
    interpolationFactorRowSignedValues
        (factors.foldl (fun row factor =>
          interpolationPhysicalFactorStep width factor row) initial) =
      factors.foldl (fun row factor =>
        interpolationIntegerValueRecurrence (value factor) row)
        (interpolationFactorRowSignedValues initial) := by
  induction factors generalizing initial with
  | nil => rfl
  | cons factor rest ih =>
      rcases hfits with ⟨hframe, hrest⟩
      rcases hframe with ⟨baseWidth, factorWidth, hfactor, hfactorWidth,
        hwidth, hleft, hright⟩
      have hstep := interpolationPhysicalFactorStep_semantic_of_fit
        factor width initial baseWidth factorWidth hfactor hfactorWidth
        hwidth hleft hright
      change interpolationFactorRowSignedValues
          (rest.foldl (fun row factor =>
            interpolationPhysicalFactorStep width factor row)
            (interpolationPhysicalFactorStep width factor initial)) = _
      rw [ih (interpolationPhysicalFactorStep width factor initial) hrest]
      rw [hstep]
      simp [List.foldl_cons]

theorem interpolationFactorDynamicSequenceFold_values_of_frame_fits
    (factors : List Word) (width : Tally)
    (hfits : interpolationFactorSequenceFits width factors
      interpolationNumeratorInitialRow) :
    interpolationFactorRowSignedValues
        (interpolationFactorDynamicSequenceFold factors width) =
      interpolationIntegerFactorCoefficients (factors.map value) := by
  have hfold := interpolationFactorSequenceFold_values_of_frame_fits
    factors width interpolationNumeratorInitialRow hfits
  have hinitial : interpolationFactorRowSignedValues
      interpolationNumeratorInitialRow = [1] := by
    simp [interpolationFactorRowSignedValues, interpolationNumeratorInitialRow,
      interpolationSignedDecode, interpolationSignedEncode, signedMagnitudeValue,
      cutLists, tally, value]
  change interpolationFactorRowSignedValues
      (factors.foldl (fun row factor =>
        interpolationPhysicalFactorStep width factor row)
        interpolationNumeratorInitialRow) = _ at hfold
  change interpolationFactorRowSignedValues
      (factors.foldl (fun row factor =>
        interpolationPhysicalFactorStep width factor row)
        interpolationNumeratorInitialRow) = _
  rw [hfold, hinitial]
  simp [interpolationIntegerFactorCoefficients, List.foldl_map]

theorem interpolationFactorDynamicSequenceFold_values_of_frame_steps
    (factors : List Word) (width : Tally)
    (hstep : ∀ (factor : Word) (row : List Word),
      interpolationFactorRowSignedValues
        (interpolationPhysicalFactorStep width factor row) =
      interpolationIntegerValueRecurrence (value factor)
        (interpolationFactorRowSignedValues row)) :
    interpolationFactorRowSignedValues
        (interpolationFactorDynamicSequenceFold factors width) =
      interpolationIntegerFactorCoefficients (factors.map value) := by
  have hgeneral (initial : List Word) :
      interpolationFactorRowSignedValues
          (factors.foldl (fun row factor =>
            interpolationPhysicalFactorStep width factor row) initial) =
        factors.foldl (fun row factor =>
          interpolationIntegerValueRecurrence (value factor) row)
          (interpolationFactorRowSignedValues initial) := by
    induction factors generalizing initial with
    | nil => rfl
    | cons factor rest ih =>
        change interpolationFactorRowSignedValues
            (rest.foldl (fun row factor =>
              interpolationPhysicalFactorStep width factor row)
              (interpolationPhysicalFactorStep width factor initial)) = _
        rw [ih (interpolationPhysicalFactorStep width factor initial)]
        rw [hstep factor initial]
        simp [List.foldl_cons]
  have hinitial : interpolationFactorRowSignedValues
      interpolationNumeratorInitialRow = [1] := by
    simp [interpolationFactorRowSignedValues, interpolationNumeratorInitialRow,
      interpolationSignedDecode, interpolationSignedEncode, signedMagnitudeValue,
      cutLists, tally, value]
  change interpolationFactorRowSignedValues
      (factors.foldl (fun row factor =>
        interpolationPhysicalFactorStep width factor row)
        interpolationNumeratorInitialRow) = _
  rw [hgeneral, hinitial]
  simp [interpolationIntegerFactorCoefficients, List.foldl_map]

/-- Exact polynomial meaning of the generated factor row, provided each
emitted row transition satisfies its local exact-fit contract. -/
theorem interpolationFactorDynamicSequenceFold_polynomial_of_frame_steps
    (factors : List Word) (width : Tally)
    (hstep : ∀ (factor : Word) (row : List Word),
      interpolationFactorRowSignedValues
        (interpolationPhysicalFactorStep width factor row) =
      interpolationIntegerValueRecurrence (value factor)
        (interpolationFactorRowSignedValues row)) :
    interpolationPolynomialOfCoefficients
        (interpolationFactorRowSignedValues
          (interpolationFactorDynamicSequenceFold factors width)) =
      interpolationIntegerFactorPolynomial (factors.map value) := by
  rw [interpolationFactorDynamicSequenceFold_values_of_frame_steps
    factors width hstep]
  exact interpolationIntegerFactorCoefficients_polynomial (factors.map value)

private theorem interpolationNumeratorFactorValue_le
    (degree index : ℕ) (hindex : index ≤ degree) :
    ∀ root ∈ interpolationNumeratorFactorValues degree index, root ≤ degree := by
  intro root hroot
  rcases List.mem_append.mp hroot with hleft | hright
  · exact Nat.le_of_lt ((List.mem_range.mp hleft).trans_le hindex)
  · rcases List.mem_map.mp hright with ⟨k, hk, heq⟩
    subst root
    have hk := List.mem_range.mp hk
    unfold interpolationNumeratorFactorValues at hroot
    omega

private theorem interpolationListRange_prod (n : ℕ)
    (f : ℕ → Polynomial ℤ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [Finset.prod_range_succ]

/-- The canonical ordered root list is the same polynomial as the usual
Finset Lagrange numerator with its selected node removed. -/
theorem interpolationNumeratorFactorValues_product_eq_lagrangeNumerator
    {degree : ℕ} (j : Fin (degree + 1)) :
    ((interpolationNumeratorFactorValues degree j.val).map
      (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod =
      lagrangeNumerator j := by
  classical
  let f (i : ℕ) : Polynomial ℤ :=
    if i < j.val then Polynomial.X - Polynomial.C (i : ℤ)
    else Polynomial.X - Polynomial.C ((i + 1 : ℕ) : ℤ)
  have htotal : j.val + (degree - j.val) = degree := by omega
  have hlow : (∏ i ∈ Finset.range j.val, f i) =
      ((List.range j.val).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod := by
    rw [interpolationListRange_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, Finset.mem_range.mp hi]
  have hhigh : (∏ i ∈ Finset.range (degree - j.val), f (j.val + i)) =
      ((List.range (degree - j.val)).map
        (fun k : ℕ => Polynomial.X -
          Polynomial.C ((k + j.val + 1 : ℕ) : ℤ))).prod := by
    rw [interpolationListRange_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hnot : ¬ j.val + i < j.val :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [f, hnot, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    <;> push_cast
    <;> ring
  have hfin : lagrangeNumerator j = ∏ i : Fin degree, f i.val := by
    unfold lagrangeNumerator
    rw [prod_erase_eq_succAbove]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : i.val < j.val
    · rw [Fin.succAbove_of_castSucc_lt j i h]
      simp [f, h]
    · rw [Fin.succAbove_of_le_castSucc j i (Nat.le_of_not_gt h)]
      simp [f, h]
  calc
    _ = (∏ i ∈ Finset.range j.val, f i) *
        ∏ i ∈ Finset.range (degree - j.val), f (j.val + i) := by
          unfold interpolationNumeratorFactorValues
          rw [List.map_append, List.prod_append]
          simp only [List.map_map, Function.comp_def]
          rw [← hlow, ← hhigh]
    _ = ∏ i ∈ Finset.range degree, f i := by
          simpa [htotal] using
            (Finset.prod_range_add f j.val (degree - j.val)).symm
    _ = ∏ i : Fin degree, f i.val := by
          symm
          exact Fin.prod_univ_eq_prod_range f degree
    _ = lagrangeNumerator j := hfin.symm

/-- The actual generated-and-deleted factor table, followed by its physical
signed recurrence, computes the ordered integer Lagrange numerator product.
The width condition is the per-stage prefix envelope used by the pinned
numerator trace proof; `hfit` and `hindex` certify the ordered node prefix. -/
theorem interpolationGeneratedLagrangeNumeratorScan_exact
    (degree index height : ℕ) (width : Tally)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hheight : 0 < height)
    (hsize : height * (degree + 1) + 2 ≤ width.length) :
    interpolationPolynomialOfCoefficients
        (interpolationFactorRowSignedValues
          (interpolationFactorDynamicSequenceFold
            (interpolationGeneratedFactorTable
              (tally height, (tally (degree + 1), tally index))) width)) =
      ((interpolationNumeratorFactorValues degree index).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod := by
  let roots := interpolationGeneratedFactorTable
    (tally height, (tally (degree + 1), tally index))
  have hvalues : roots.map value = interpolationNumeratorFactorValues degree index := by
    exact interpolationGeneratedNumeratorFactors_values degree index height hindex hfit
  have hlen : roots.length = degree := by
    have hm := congrArg List.length hvalues
    rw [interpolationNumeratorFactorValues_length degree index hindex] at hm
    simpa [roots, tally_succ] using hm
  have hroots : ∀ w ∈ roots, value w < 2 ^ height := by
    intro w hw
    have hmem : value w ∈ interpolationNumeratorFactorValues degree index := by
      have hmem' : value w ∈ roots.map value := List.mem_map.mpr ⟨w, hw, rfl⟩
      simpa [hvalues] using hmem'
    have hroot := interpolationNumeratorFactorValue_le degree index hindex
      (value w) hmem
    omega
  have hsize' : height * (roots.length + 1) + 2 ≤ width.length := by
    rw [hlen]
    exact hsize
  have hscan := hermiteNumeratorScan_exact roots width height hheight hsize' hroots
  have hproduct := congrArg (fun rs : List ℕ =>
      (rs.map (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod)
    hvalues
  change interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues
        (interpolationFactorDynamicSequenceFold roots width)) =
      (roots.map (fun w => Polynomial.X - Polynomial.C (value w : ℤ))).prod at hscan
  change interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues
        (interpolationFactorDynamicSequenceFold roots width)) = _
  rw [hscan]
  simpa [List.map_map, Function.comp_def] using hproduct

private theorem interpolationPick_tally_getElem {α : Type} [Codec α] [Inhabited α]
    (xs : List α) (n : ℕ) (hn : n < xs.length) :
    Iter.pick default (xs, tally n) = xs[n] := by
  simp only [Iter.pick, tally_length, List.headD_eq_head?_getD,
    List.head?_drop, List.getElem?_eq_getElem hn, Option.getD_some]

private theorem interpolationFactorRow_getElem_signedValue
    (row : List Word) (n : ℕ) (hn : n < row.length) :
    signedMagnitudeValue (interpolationSignedDecode row[n]) =
      (interpolationPolynomialOfCoefficients
        (interpolationFactorRowSignedValues row)).coeff n := by
  let coefficients := interpolationFactorRowSignedValues row
  have hlen : n < coefficients.length := by
    simpa [coefficients, interpolationFactorRowSignedValues] using hn
  have hcoeff := interpolationPolynomialOfCoefficients_coeff coefficients n
  rw [List.getElem?_eq_getElem hlen] at hcoeff
  simp only [Option.getD_some] at hcoeff
  have hvalue : coefficients[n] =
      signedMagnitudeValue (interpolationSignedDecode row[n]) := by
    simp [coefficients, interpolationFactorRowSignedValues]
  rw [hvalue] at hcoeff
  exact hcoeff.symm

/-- The actual coefficient word selected from the generated numerator row
decodes to the corresponding coefficient of the canonical ordered product.
The numeric width bound is the same one used by the physical prefix scan. -/
theorem generatedLagrangeNumeratorWord_value_correct
    (degree index height widthBits n : ℕ)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hheight : 0 < height)
    (hsize : height * (degree + 1) + 2 ≤ widthBits)
    (hn : n ≤ degree) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeNumeratorWord
        ((((tally height, (tally (degree + 1), tally index)),
          tally widthBits), tally n)))) =
      (((interpolationNumeratorFactorValues degree index).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod).coeff n := by
  let roots := interpolationGeneratedFactorTable
    (tally height, (tally (degree + 1), tally index))
  let row := interpolationFactorDynamicSequenceFold roots (tally widthBits)
  have hvalues : roots.map value = interpolationNumeratorFactorValues degree index := by
    simpa [roots, interpolationGeneratedFactorTable] using interpolationGeneratedNumeratorFactors_values
      degree index height hindex hfit
  have hrootsLen : roots.length = degree := by
    have hm := congrArg List.length hvalues
    simpa [List.length_map, interpolationNumeratorFactorValues_length degree index hindex]
      using hm
  have hlen : row.length = degree + 1 := by
    calc
      _ = roots.length + 1 := hermiteNumeratorScan_length roots (tally widthBits)
      _ = degree + 1 := by rw [hrootsLen]
  have hn' : n < row.length := by omega
  have hpick : Iter.pick default (row, tally n) = row[n] :=
    interpolationPick_tally_getElem row n hn'
  have hrow := interpolationFactorRow_getElem_signedValue row n hn'
  have hscan := interpolationGeneratedLagrangeNumeratorScan_exact
    degree index height (tally widthBits) hindex hfit hheight (by simpa using hsize)
  change signedMagnitudeValue (interpolationSignedDecode
      (Iter.pick default (row, tally n))) = _
  rw [hpick, hrow, ← hscan]

/-- The second generated component is the exact signed common-denominator
multiplier `(-1)^(d-j) * choose(d,j)` at the selected coefficient index. -/
theorem generatedLagrangeBinomialWord_value_correct
    (degree index height widthBits coefficientIndex : ℕ)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hwidth : degree + 3 ≤ widthBits) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeBinomialWord
        ((((tally height, (tally (degree + 1), tally index)),
          tally widthBits), tally coefficientIndex)))) =
      (-1 : ℤ) ^ (degree - index) * (degree.choose index : ℤ) := by
  let nodes := sharedSampleNodeWordPrefix (tally height, tally (degree + 1))
  let factors := interpolationDeleteNodeWord (nodes, tally index)
  let row := interpolationSignedBinomialRow (tally height)
    (tally (degree + 1)) (tally index) (tally widthBits)
  have hlenFactors : factors.length = degree := by
    have hv := interpolationGeneratedNumeratorFactors_values
      degree index height hindex hfit
    have hm := congrArg List.length hv
    rw [interpolationNumeratorFactorValues_length degree index hindex] at hm
    change (interpolationDeleteNodeWord
      (sharedSampleNodeWordPrefix (tally height, tally (degree + 1)),
        tally index)).length = degree
    simpa using hm
  have hbinomialFactorsLength :
      (interpolationSignedBinomialFactors (tally height)
        (tally (degree + 1)) (tally index)).length = degree := by
    simpa [interpolationSignedBinomialFactors, interpolationUnitFactors,
      factors, nodes] using hlenFactors
  have hlen : row.length = degree + 1 := by
    calc
      _ = (interpolationSignedBinomialFactors (tally height)
        (tally (degree + 1)) (tally index)).length + 1 := by
          change (interpolationFactorDynamicSequenceFold
            (interpolationSignedBinomialFactors (tally height)
              (tally (degree + 1)) (tally index)) (tally widthBits)).length = _
          exact hermiteNumeratorScan_length
            (interpolationSignedBinomialFactors (tally height)
              (tally (degree + 1)) (tally index)) (tally widthBits)
      _ = degree + 1 := by rw [hbinomialFactorsLength]
  have hindex' : index < row.length := by omega
  have hpick : Iter.pick default (row, tally index) = row[index] :=
    interpolationPick_tally_getElem row index hindex'
  have hrow := interpolationFactorRow_getElem_signedValue row index hindex'
  have hpoly := interpolationSignedBinomialRow_coefficient_atIndex
    degree index height widthBits index hindex hfit hwidth
  change signedMagnitudeValue (interpolationSignedDecode
      (Iter.pick default (row, tally index))) = _
  rw [hpick, hrow, hpoly]

private theorem signedMagnitudeValue_abs (p : Bool × Word) :
    |signedMagnitudeValue p| = (value p.2 : ℤ) := by
  cases p with
  | mk sign magnitude => cases sign <;> simp [signedMagnitudeValue]

/-- For a generated numerator/binomial pair, the explicit output-width bound
implies the `LongShortMul` product fit. Consequently the bounded signed
weight task has the exact common-denominator coefficient value for the
canonical ordered numerator product. -/
theorem generatedLagrangeWeight_value_exact
    (degree index height widthBits n : ℕ)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hheight : 0 < height)
    (hnumeratorWidth : height * (degree + 1) + 2 ≤ widthBits)
    (hbinomialWidth : degree + 3 ≤ widthBits)
    (houtputWidth : interpolationFactorialBasisWidth degree ≤ widthBits)
    (hn : n ≤ degree) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeWeight
        ((((tally height, (tally (degree + 1), tally index)),
          tally widthBits), tally n)))) =
      (((interpolationNumeratorFactorValues degree index).map
        (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod).coeff n *
        ((-1 : ℤ) ^ (degree - index) * (degree.choose index : ℤ)) := by
  let p : GeneratedLagrangeWeightInput :=
    ((((tally height, (tally (degree + 1), tally index)),
      tally widthBits), tally n))
  let numeratorValue :=
    (((interpolationNumeratorFactorValues degree index).map
      (fun root : ℕ => Polynomial.X - Polynomial.C (root : ℤ))).prod).coeff n
  let binomialValue := (-1 : ℤ) ^ (degree - index) * (degree.choose index : ℤ)
  have hnum := generatedLagrangeNumeratorWord_value_correct
    degree index height widthBits n hindex hfit hheight hnumeratorWidth hn
  have hbin := generatedLagrangeBinomialWord_value_correct
    degree index height widthBits n hindex hfit hbinomialWidth
  have hnumBound : |numeratorValue| <
      (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1) + 1) := by
    dsimp [numeratorValue]
    have hprefix := interpolationNumeratorPrefix_coeff_fits degree index degree n
      hindex (by omega)
    have hlen : (interpolationNumeratorFactorValues degree index).length = degree :=
      interpolationNumeratorFactorValues_length degree index hindex
    have htake : (interpolationNumeratorFactorValues degree index).length ≤ degree := by
      rw [hlen]
    simpa [List.take_of_length_le htake] using hprefix
  have hchoose : degree.choose index ≤ 2 ^ degree := Nat.choose_le_two_pow _ _
  have hbinBound : |binomialValue| ≤ (2 : ℤ) ^ degree := by
    dsimp [binomialValue]
    rw [abs_mul]
    have hsign : |(-1 : ℤ) ^ (degree - index)| = 1 := by simp
    have hchooseCast : (degree.choose index : ℤ) ≥ 0 := Int.natCast_nonneg _
    rw [hsign, abs_of_nonneg hchooseCast]
    have hchooseCast : (degree.choose index : ℤ) ≤ (2 : ℤ) ^ degree := by
      exact_mod_cast hchoose
    simpa using hchooseCast
  have hnumP : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeNumeratorWord p)) = numeratorValue := by
    simpa [p, numeratorValue] using hnum
  have hbinP : signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeBinomialWord p)) = binomialValue := by
    simpa [p, binomialValue] using hbin
  have hnumMag : (value (interpolationSignedDecode
      (generatedLagrangeNumeratorWord p)).2 : ℤ) = |numeratorValue| := by
    calc
      _ = |signedMagnitudeValue (interpolationSignedDecode
          (generatedLagrangeNumeratorWord p))| := by
        symm
        exact signedMagnitudeValue_abs _
      _ = |numeratorValue| := congrArg abs hnumP
  have hbinMag : (value (interpolationSignedDecode
      (generatedLagrangeBinomialWord p)).2 : ℤ) = |binomialValue| := by
    calc
      _ = |signedMagnitudeValue (interpolationSignedDecode
          (generatedLagrangeBinomialWord p))| := by
        symm
        exact signedMagnitudeValue_abs _
      _ = |binomialValue| := congrArg abs hbinP
  have hmagProduct :
      (value (interpolationSignedDecode (generatedLagrangeNumeratorWord p)).2 : ℤ) *
        (value (interpolationSignedDecode (generatedLagrangeBinomialWord p)).2 : ℤ) <
        (2 : ℤ) ^ interpolationFactorialBasisWidth degree := by
    rw [hnumMag, hbinMag]
    calc
      |numeratorValue| * |binomialValue| ≤
          |numeratorValue| * (2 : ℤ) ^ degree :=
        mul_le_mul_of_nonneg_left hbinBound (abs_nonneg numeratorValue)
      _ < (2 : ℤ) ^ (degree * Nat.clog 2 (degree + 1) + 1) *
          (2 : ℤ) ^ degree :=
        mul_lt_mul_of_pos_right hnumBound (by positivity)
      _ = (2 : ℤ) ^ interpolationFactorialBasisWidth degree := by
        rw [← pow_add]
        congr 1
        simp [interpolationFactorialBasisWidth]
        omega
  have hfitProduct :
      value (interpolationSignedDecode (generatedLagrangeNumeratorWord p)).2 *
        value (interpolationSignedDecode (generatedLagrangeBinomialWord p)).2 <
          2 ^ widthBits := by
    have hnat :
        value (interpolationSignedDecode (generatedLagrangeNumeratorWord p)).2 *
          value (interpolationSignedDecode (generatedLagrangeBinomialWord p)).2 <
            2 ^ interpolationFactorialBasisWidth degree := by
      exact_mod_cast hmagProduct
    exact lt_of_lt_of_le hnat
      (Nat.pow_le_pow_right (by omega) houtputWidth)
  have hfinal := generatedLagrangeWeight_value_of_components p
    numeratorValue binomialValue (by simpa [p, numeratorValue] using hnum)
    (by simpa [p, binomialValue] using hbin) (by simpa [p] using hfitProduct)
  simpa [p, numeratorValue, binomialValue] using hfinal

/-- The generated signed word is the coefficient of the usual integer
common-denominator Lagrange basis, with the node slot represented by its
unary tally in the tape header. -/
theorem generatedLagrangeWeight_lagrangeBasis_coeff_exact
    (degree index height widthBits n : ℕ)
    (hindex : index ≤ degree) (hfit : degree + 1 ≤ 2 ^ height)
    (hheight : 0 < height)
    (hnumeratorWidth : height * (degree + 1) + 2 ≤ widthBits)
    (hbinomialWidth : degree + 3 ≤ widthBits)
    (houtputWidth : interpolationFactorialBasisWidth degree ≤ widthBits)
    (hn : n ≤ degree) :
    signedMagnitudeValue (interpolationSignedDecode
      (generatedLagrangeWeight
        ((((tally height, (tally (degree + 1), tally index)),
          tally widthBits), tally n)))) =
      (lagrangeFactorialBasis
        (⟨index, by omega⟩ : Fin (degree + 1))).coeff n := by
  let j : Fin (degree + 1) := ⟨index, by omega⟩
  rw [generatedLagrangeWeight_value_exact degree index height widthBits n
    hindex hfit hheight hnumeratorWidth hbinomialWidth houtputWidth hn]
  rw [lagrangeFactorialBasis, Polynomial.coeff_C_mul,
    interpolationNumeratorFactorValues_product_eq_lagrangeNumerator j]
  simp [j, lagrangeFactorialWeight]
  ring

#print axioms interpolationFactorDynamicSequenceFold_values_of_frame_steps
#print axioms interpolationFactorDynamicSequenceFold_polynomial_of_frame_steps
#print axioms interpolationPhysicalFactorStep_semantic_of_fit
#print axioms interpolationFactorSequenceFold_values_of_frame_fits
#print axioms interpolationFactorDynamicSequenceFold_values_of_frame_fits
#print axioms interpolationGeneratedLagrangeNumeratorScan_exact
#print axioms generatedLagrangeNumeratorWord_value_correct
#print axioms generatedLagrangeBinomialWord_value_correct
#print axioms generatedLagrangeWeight_value_exact
#print axioms generatedLagrangeWeight_lagrangeBasis_coeff_exact

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
