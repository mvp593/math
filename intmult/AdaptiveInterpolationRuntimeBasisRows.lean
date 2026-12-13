/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimeCarrySemantics
import AdaptiveInterpolationRuntimePrefixScan
import OAI.Computability.NearSquareRoot.CRTTableStageStream

/-! Order bridge for the runtime interpolation sweep.  The physical scan uses
`Iter.lineup` for both its coefficient and node axes.  This file identifies
those ordered unary ranges with Section 6's low-to-high signed coefficient
stream, once the per-node term has been identified with its Lagrange basis
contribution. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private lineup_range from OAI.Computability.NearSquareRoot.CRTTableStageStream

noncomputable def runtimeLagrangeBasisTerm {d : ℕ} (samples : Fin (d + 1) → ℤ)
    (coefficient node : Tally) : ℤ :=
  if hc : coefficient.length < d + 1 then
    if hn : node.length < d + 1 then
      samples ⟨node.length, hn⟩ *
        (lagrangeFactorialBasis ⟨node.length, hn⟩).coeff coefficient.length
    else 0
  else 0

def runtimeAccumulatorCanonical (state : Bool × Word) : Prop :=
  state.1 = true → 0 < value state.2

private theorem list_abs_sum_le_sum_abs (terms : List ℤ) :
    |terms.sum| ≤ (terms.map abs).sum := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons, List.map_cons, List.sum_cons]
      calc
        |x + xs.sum| ≤ |x| + |xs.sum| := abs_add_le _ _
        _ = |xs.sum| + |x| := by ring
        _ ≤ (xs.map abs).sum + |x| := by nlinarith [ih]
        _ = |x| + (xs.map abs).sum := by ring

/-- Sum of at most `count` signed terms, each strictly below `2^termBits`,
fits a signed register with the logarithmic count allowance and one guard bit. -/
theorem list_abs_sum_lt_log_envelope (terms : List ℤ) (termBits count : ℕ)
    (hlen : terms.length ≤ count)
    (hterm : ∀ x ∈ terms, |x| < (2 : ℤ) ^ termBits) :
    |terms.sum| <
      (2 : ℤ) ^ (termBits + Nat.clog 2 count + 1) := by
  have hsumAbs : (terms.map abs).sum ≤
      (terms.length : ℤ) * (2 : ℤ) ^ termBits := by
    induction terms generalizing count with
    | nil => simp
    | cons x xs ih =>
        have hx := hterm x (by simp)
        have htail : ∀ y ∈ xs, |y| < (2 : ℤ) ^ termBits := by
          intro y hy
          exact hterm y (by simp [hy])
        have hlenTail : xs.length ≤ count := by simp at hlen; omega
        have hxs := ih count hlenTail htail
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hcastLen : ((xs.length + 1 : ℕ) : ℤ) =
            (xs.length : ℤ) + 1 := by simp
        rw [hcastLen]
        nlinarith [hx.le, hxs]
  have hcount : count ≤ 2 ^ Nat.clog 2 count :=
    Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) count
  have hcountZ : (count : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 count := by
    exact_mod_cast hcount
  have hlenZ : (terms.length : ℤ) ≤ count := by exact_mod_cast hlen
  have hpower :
      (terms.length : ℤ) * (2 : ℤ) ^ termBits ≤
        (2 : ℤ) ^ (Nat.clog 2 count + termBits) := by
    calc
      (terms.length : ℤ) * (2 : ℤ) ^ termBits ≤
          (count : ℤ) * (2 : ℤ) ^ termBits :=
            mul_le_mul_of_nonneg_right hlenZ (by positivity)
      _ ≤ (2 : ℤ) ^ Nat.clog 2 count * (2 : ℤ) ^ termBits :=
            mul_le_mul_of_nonneg_right hcountZ (by positivity)
      _ = (2 : ℤ) ^ (Nat.clog 2 count + termBits) := by rw [← pow_add]
  have hstrict : (2 : ℤ) ^ (Nat.clog 2 count + termBits) <
      (2 : ℤ) ^ (termBits + Nat.clog 2 count + 1) := by
    rw [show termBits + Nat.clog 2 count + 1 =
      Nat.succ (Nat.clog 2 count + termBits) by omega, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2)
      (Nat.clog 2 count + termBits)]
  have habs := list_abs_sum_le_sum_abs terms
  calc
    |terms.sum| ≤ (terms.map abs).sum := habs
    _ ≤ (terms.length : ℤ) * (2 : ℤ) ^ termBits := hsumAbs
    _ ≤ (2 : ℤ) ^ (Nat.clog 2 count + termBits) := hpower
    _ < (2 : ℤ) ^ (termBits + Nat.clog 2 count + 1) := hstrict

theorem signedMagnitudeValue_eq_canonical_representation
    (state : Bool × Word) (total : ℤ)
    (hcanonical : runtimeAccumulatorCanonical state)
    (hvalue : signedMagnitudeValue state = total) :
    state.1 = decide (total < 0) ∧ value state.2 = total.natAbs := by
  cases hsign : state.1
  · have htotal : (value state.2 : ℤ) = total := by
      simpa [signedMagnitudeValue, hsign] using hvalue
    have hnonneg : 0 ≤ total := by rw [← htotal]; exact_mod_cast Nat.zero_le (value state.2)
    constructor
    · simp [hsign, decide_eq_false_iff_not, not_lt.mpr hnonneg]
    · rw [← htotal]
      simp
  · have hmagpos := hcanonical hsign
    have htotal : -((value state.2 : ℕ) : ℤ) = total := by
      simpa [signedMagnitudeValue, hsign] using hvalue
    have hnegative : total < 0 := by
      rw [← htotal]
      exact neg_lt_zero.mpr (by exact_mod_cast hmagpos)
    constructor
    · simp [hsign, hnegative]
    · rw [← htotal]
      simp

theorem runtimeLagrangeBasisTerm_row_sum {d : ℕ}
    (samples : Fin (d + 1) → ℤ) (coefficient : Tally)
    (hc : coefficient.length < d + 1) :
    ((Iter.lineup (tally (d + 1))).map
      (runtimeLagrangeBasisTerm samples coefficient)).sum =
      (signedLagrangeAccumulation samples).coeff coefficient.length := by
  rw [lineup_range]
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [list_range_sum_eq_fin_sum]
  rw [signedLagrangeAccumulation_coeff_eq_basis_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : (⟨j.val, j.isLt⟩ : Fin (d + 1)) = j := Fin.ext rfl
  simp [runtimeLagrangeBasisTerm, hc, tally_length, hidx] <;> omega

theorem runtimeLagrangeBasisRows_eq_signedCoefficientStream {d : ℕ}
    (samples : Fin (d + 1) → ℤ) :
    ((Iter.lineup (tally (d + 1))).map (fun coefficient =>
      ((Iter.lineup (tally (d + 1))).map
        (runtimeLagrangeBasisTerm samples coefficient)).sum)) =
      signedLagrangeCoefficientStream samples := by
  rw [lineup_range]
  simp only [List.map_map, Function.comp_def, lineup_range]
  rw [signedLagrangeCoefficientStream]
  apply List.map_congr_left
  intro coefficient hcoefficient
  have hc : coefficient < d + 1 := List.mem_range.mp hcoefficient
  have hrow := runtimeLagrangeBasisTerm_row_sum samples (tally coefficient) (by simp; omega)
  rw [lineup_range, List.map_map, Function.comp_def] at hrow
  simpa only [tally_length] using hrow

/-- Concrete Section 6 numerator bound for the actual product sample family.
The physical node stream is ordered unary `Iter.lineup`; its row sum is the
corresponding factorial-basis coefficient, whose accumulator width is already
charged in `interpolationProductAccumulatorWidth`. -/
theorem runtimeProductInterpolationNumeratorAbs_fits
    (u r : ℕ) (hr : 0 < r) (xs ys : List ℕ)
    (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u)
    (coefficient : Tally)
    (hcoefficient : coefficient ∈ Iter.lineup (tally (2 * r - 1))) :
    (((Iter.lineup (tally (2 * r - 1))).map
      (runtimeLagrangeBasisTerm
        (fun j : Fin (2 * r - 2 + 1) =>
          (value (interpolationSample u r j.val xs ys) : ℤ)) coefficient)).sum).natAbs <
        2 ^ interpolationProductAccumulatorWidth u r := by
  let degree := 2 * r - 2
  let samples : Fin (degree + 1) → ℤ := fun j =>
    (value (interpolationSample u r j.val xs ys) : ℤ)
  have horder : degree + 1 = 2 * r - 1 := by
    dsimp [degree]
    omega
  rw [← horder] at hcoefficient
  rw [lineup_range] at hcoefficient
  obtain ⟨index, hindex, hcoefficientEq⟩ := List.mem_map.mp hcoefficient
  subst coefficient
  have hc : (tally index).length < degree + 1 := by
    simpa [tally_length, horder] using List.mem_range.mp hindex
  have hrow := runtimeLagrangeBasisTerm_row_sum samples (tally index) hc
  have hfit := signedProductAccumulationCoefficient_fits u r hr xs ys lx ly hx hy index
  have hrow' : ((Iter.lineup (tally (2 * r - 1))).map
      (runtimeLagrangeBasisTerm samples (tally index))).sum =
        (signedLagrangeAccumulation samples).coeff index := by
    simpa [horder, samples, degree] using hrow
  have habs : |((Iter.lineup (tally (2 * r - 1))).map
      (runtimeLagrangeBasisTerm samples (tally index))).sum| <
        (2 : ℤ) ^ interpolationProductAccumulatorWidth u r := by
    rw [hrow']
    simpa [samples, degree, horder] using hfit
  have hnat : ((Iter.lineup (tally (2 * r - 1))).map
      (runtimeLagrangeBasisTerm samples (tally index))).sum.natAbs <
        2 ^ interpolationProductAccumulatorWidth u r := by
    let total := ((Iter.lineup (tally (2 * r - 1))).map
      (runtimeLagrangeBasisTerm samples (tally index))).sum
    have htotal : |total| < (2 : ℤ) ^ interpolationProductAccumulatorWidth u r := by
      simpa [total] using habs
    have hnatCast : ((total.natAbs : ℕ) : ℤ) = |total| := by
      cases total with
      | ofNat n => simp
      | negSucc n => simp [Int.natAbs, abs_of_neg]
    have htotalNat : (total.natAbs : ℤ) <
        (2 : ℤ) ^ interpolationProductAccumulatorWidth u r := by
      rw [hnatCast]
      exact htotal
    exact_mod_cast htotalNat
  simpa [samples, degree, horder] using hnat

/-! Consumer adapter: use the checked basis-row identity to supply the ordered
coefficient-list premise of the generated numerator/division ABI theorem. The
remaining `hrepresentation` is exactly the explicit final-state sign,
magnitude, fixed-width, and fit certificate for the physical per-coefficient
fold. -/
theorem runtimeInterpolationBankDivisionParameters_eq_of_basis_scan_contracts
    (p : RuntimeInterpolationBankCarryInput) (d numeratorWidth quotientWidth
      denominatorWidth denominator : ℕ) (samples : Fin (d + 1) → ℤ)
    (term : Tally → Tally → ℤ)
    (hcount : runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1 =
      tally (d + 1))
    (hterm : ∀ coefficient node,
      term coefficient node = runtimeLagrangeBasisTerm samples coefficient node)
    (hrepresentation : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2
      let total := ((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧
        value state.2.2 = total.natAbs ∧ state.2.2.length = numeratorWidth ∧
        total.natAbs < 2 ^ numeratorWidth)
    (hdivisor : (runtimePreparedDivisionOutput
      (runtimeInterpolationBankPrepared p)).2.1 = short denominatorWidth denominator)
    (hquotientWidth : p.2.2 = tally quotientWidth) :
    runtimeInterpolationBankDivisionParameters p =
      ((signedLagrangeCoefficientStream samples).map
          (runtimeSignedNumeratorWord numeratorWidth),
        (short denominatorWidth denominator, tally quotientWidth)) := by
  let indices := Iter.lineup (tally (d + 1))
  have hrows :
      (Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (fun coefficient =>
          ((Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1)).map
            (term coefficient)).sum) = signedLagrangeCoefficientStream samples := by
    rw [hcount]
    calc
      indices.map (fun coefficient => (indices.map (term coefficient)).sum) =
          indices.map (fun coefficient => (indices.map
            (runtimeLagrangeBasisTerm samples coefficient)).sum) := by
        apply List.map_congr_left
        intro coefficient hcoefficient
        congr 1
        apply List.map_congr_left
        intro node hnode
        exact hterm coefficient node
      _ = signedLagrangeCoefficientStream samples :=
        runtimeLagrangeBasisRows_eq_signedCoefficientStream samples
  exact runtimeInterpolationBankDivisionParameters_eq_of_scan_contracts
    p numeratorWidth quotientWidth denominatorWidth denominator
    (signedLagrangeCoefficientStream samples) term hrows hrepresentation
    hdivisor hquotientWidth

/-- With the same per-update arithmetic contract, the decoded generated words
carry exactly the signed Section 6 numerator values in their runtime order.
This is the value-level scan theorem that the separate fixed-width and
canonical-sign certificate can refine to exact signed words. -/
theorem runtimeInterpolationBankGeneratedNumerators_signedValues_eq
    (p : RuntimeInterpolationBankCarryInput) (d : ℕ)
    (samples : Fin (d + 1) → ℤ) (term : Tally → Tally → ℤ)
    (hcount : runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1 =
      tally (d + 1))
    (hterm : ∀ coefficient node,
      term coefficient node = runtimeLagrangeBasisTerm samples coefficient node)
    (hzero : signedMagnitudeValue (runtimeInterpolationBankPrepared p).1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount
                  (runtimeInterpolationBankPrepared p).1),
                  (runtimeInterpolationBankPrepared p).1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2).2 + term coefficient node) :
    ((runtimePreparedDivisionOutput (runtimeInterpolationBankPrepared p)).2.2).map
        signedMagnitudeValue = signedLagrangeCoefficientStream samples := by
  have hscan := runtimePreparedDivisionOutput_numerators_eq_node_sums
    (runtimeInterpolationBankPrepared p) term hzero hstep
  have hrows :
      (Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (fun coefficient =>
          ((Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1)).map
            (term coefficient)).sum) = signedLagrangeCoefficientStream samples := by
    rw [hcount]
    calc
      (Iter.lineup (tally (d + 1))).map (fun coefficient =>
          ((Iter.lineup (tally (d + 1))).map (term coefficient)).sum) =
        (Iter.lineup (tally (d + 1))).map (fun coefficient =>
          ((Iter.lineup (tally (d + 1))).map
            (runtimeLagrangeBasisTerm samples coefficient)).sum) := by
              apply List.map_congr_left
              intro coefficient hcoefficient
              congr 1
              apply List.map_congr_left
              intro node hnode
              exact hterm coefficient node
      _ = signedLagrangeCoefficientStream samples :=
        runtimeLagrangeBasisRows_eq_signedCoefficientStream samples
  rw [hscan, hrows]

/-- Translate the checked per-step signed-value invariant into the exact
sign/magnitude contract consumed by the numerator-word emitter. Canonical
negative zero, the fixed register width, and the magnitude fit are explicit
per-row premises. -/
theorem runtimeInterpolationBankFinalRepresentation_of_step_contract
    (p : RuntimeInterpolationBankCarryInput) (numeratorWidth : ℕ)
    (term : Tally → Tally → ℤ)
    (hzero : signedMagnitudeValue (runtimeInterpolationBankPrepared p).1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount
                  (runtimeInterpolationBankPrepared p).1),
                  (runtimeInterpolationBankPrepared p).1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2).2 + term coefficient node)
    (hcanonical : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      runtimeAccumulatorCanonical
        (generatedLagrangeScanFold
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1))
          (runtimeLagrangeDataAt
            (Iter.lineup (runtimeLagrangeNodeCount
              (runtimeInterpolationBankPrepared p).1),
              (runtimeInterpolationBankPrepared p).1) coefficient)
          (runtimeInterpolationBankPrepared p).1.2).2)
    (hwidth : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2).2.2.length = numeratorWidth)
    (hfit : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum).natAbs <
          2 ^ numeratorWidth) :
    ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2
      let total := ((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧ value state.2.2 = total.natAbs ∧
        state.2.2.length = numeratorWidth ∧ total.natAbs < 2 ^ numeratorWidth := by
  intro coefficient hcoefficient
  let indices := Iter.lineup (runtimeLagrangeNodeCount
    (runtimeInterpolationBankPrepared p).1)
  let data := runtimeLagrangeDataAt
    (indices, (runtimeInterpolationBankPrepared p).1) coefficient
  let state := generatedLagrangeScanFold indices data
    (runtimeInterpolationBankPrepared p).1.2
  let total := (indices.map (term coefficient)).sum
  have hvalue : signedMagnitudeValue state.2 = total :=
    generatedLagrangeScanFold_value_of_step data
      (runtimeInterpolationBankPrepared p).1.2 indices (term coefficient) hzero
      (by
        intro pre node hnode
        exact hstep coefficient hcoefficient pre node hnode)
  have hsignmag := signedMagnitudeValue_eq_canonical_representation state.2 total
    (by simpa [state] using hcanonical coefficient hcoefficient)
    (by simpa [state, total, indices, data] using hvalue)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [state, total, indices, data] using hsignmag.1
  · simpa [state, total, indices, data] using hsignmag.2
  · simpa [state] using hwidth coefficient hcoefficient
  · exact hfit coefficient hcoefficient

/-- The final sign-canonicality condition can be discharged from the bounded
physical merge inequalities at every prefix. The zero accumulator created by
`runtimeInterpolationBankCarryInitialize` is canonical automatically. -/
theorem runtimeInterpolationBankFinalRepresentation_of_bounded_steps
    (p : RuntimeInterpolationBankCarryInput) (numeratorWidth : ℕ)
    (term : Tally → Tally → ℤ)
    (hzero : signedMagnitudeValue (runtimeInterpolationBankPrepared p).1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount
                  (runtimeInterpolationBankPrepared p).1),
                  (runtimeInterpolationBankPrepared p).1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2).2 + term coefficient node)
    (hbounds : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) →
        generatedLagrangeScanMagnitudeBounds
          (runtimeLagrangeDataAt
            (Iter.lineup (runtimeLagrangeNodeCount
              (runtimeInterpolationBankPrepared p).1),
              (runtimeInterpolationBankPrepared p).1) coefficient)
          (generatedLagrangeScanFold pre
            (runtimeLagrangeDataAt
              (Iter.lineup (runtimeLagrangeNodeCount
                (runtimeInterpolationBankPrepared p).1),
                (runtimeInterpolationBankPrepared p).1) coefficient)
            (runtimeInterpolationBankPrepared p).1.2) node)
    (hwidth : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2).2.2.length = numeratorWidth)
    (hfit : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum).natAbs <
          2 ^ numeratorWidth) :
    ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2
      let total := ((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧ value state.2.2 = total.natAbs ∧
        state.2.2.length = numeratorWidth ∧ total.natAbs < 2 ^ numeratorWidth := by
  apply runtimeInterpolationBankFinalRepresentation_of_step_contract
    p numeratorWidth term hzero hstep ?_ hwidth hfit
  intro coefficient hcoefficient
  let indices := Iter.lineup (runtimeLagrangeNodeCount
    (runtimeInterpolationBankPrepared p).1)
  let data := runtimeLagrangeDataAt
    (indices, (runtimeInterpolationBankPrepared p).1) coefficient
  have hinitial : signedMagnitudeCanonical (runtimeInterpolationBankPrepared p).1.2.2 := by
    intro h
    cases h
  have hcan := generatedLagrangeScanFold_canonical_of_bounds data
    (runtimeInterpolationBankPrepared p).1.2 indices hinitial
    (by
      intro pre node hnode
      exact hbounds coefficient hcoefficient pre node hnode)
  simpa [data, indices, runtimeAccumulatorCanonical,
    signedMagnitudeCanonical] using hcan

/-- Prefix-only version of the representation adapter. All arithmetic
obligations are restricted to decompositions of the actual `Iter.lineup`
schedule, so they can use the tight accumulator budget for prefixes up to the
true node count. -/
theorem runtimeInterpolationBankFinalRepresentation_of_prefix_contracts
    (p : RuntimeInterpolationBankCarryInput) (numeratorWidth : ℕ)
    (term : Tally → Tally → ℤ)
    (hzero : signedMagnitudeValue (runtimeInterpolationBankPrepared p).1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally) (suffix : List Tally),
        Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) = pre ++ node :: suffix →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount
                  (runtimeInterpolationBankPrepared p).1),
                  (runtimeInterpolationBankPrepared p).1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2).2 + term coefficient node)
    (hbounds : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally) (suffix : List Tally),
        Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) = pre ++ node :: suffix →
        generatedLagrangeScanMagnitudeBounds
          (runtimeLagrangeDataAt
            (Iter.lineup (runtimeLagrangeNodeCount
              (runtimeInterpolationBankPrepared p).1),
              (runtimeInterpolationBankPrepared p).1) coefficient)
          (generatedLagrangeScanFold pre
            (runtimeLagrangeDataAt
              (Iter.lineup (runtimeLagrangeNodeCount
                (runtimeInterpolationBankPrepared p).1),
                (runtimeInterpolationBankPrepared p).1) coefficient)
            (runtimeInterpolationBankPrepared p).1.2) node)
    (hwidth : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2).2.2.length = numeratorWidth)
    (hfit : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum).natAbs <
          2 ^ numeratorWidth) :
    ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      let state := generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2
      let total := ((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum
      state.2.1 = decide (total < 0) ∧ value state.2.2 = total.natAbs ∧
        state.2.2.length = numeratorWidth ∧ total.natAbs < 2 ^ numeratorWidth := by
  intro coefficient hcoefficient
  let indices := Iter.lineup (runtimeLagrangeNodeCount
    (runtimeInterpolationBankPrepared p).1)
  let data := runtimeLagrangeDataAt
    (indices, (runtimeInterpolationBankPrepared p).1) coefficient
  let state := generatedLagrangeScanFold indices data
    (runtimeInterpolationBankPrepared p).1.2
  let total := (indices.map (term coefficient)).sum
  have hvalue := generatedLagrangeScanFold_value_of_prefix_step
    data (runtimeInterpolationBankPrepared p).1.2 indices (term coefficient) hzero
    (by
      intro pre node suffix hdecomp
      exact hstep coefficient hcoefficient pre node suffix hdecomp)
  have hinitial : signedMagnitudeCanonical (runtimeInterpolationBankPrepared p).1.2.2 := by
    intro h
    cases h
  have hcanonical := generatedLagrangeScanFold_canonical_of_prefix_bounds
    data (runtimeInterpolationBankPrepared p).1.2 indices hinitial
    (by
      intro pre node suffix hdecomp
      exact hbounds coefficient hcoefficient pre node suffix hdecomp)
  have hsignmag := signedMagnitudeValue_eq_canonical_representation state.2 total
    (by simpa [state, data, indices, runtimeAccumulatorCanonical,
      signedMagnitudeCanonical] using hcanonical)
    (by simpa [state, data, indices, total] using hvalue)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [state, data, indices, total] using hsignmag.1
  · simpa [state, data, indices, total] using hsignmag.2
  · simpa [state] using hwidth coefficient hcoefficient
  · exact hfit coefficient hcoefficient

/-- Fully composed generated numerator ABI. The caller supplies the actual
per-update arithmetic invariant, canonical-register invariant, and numeric
register bounds; this theorem derives final signed words and the canonical
Section 6 coefficient order before entering division. -/
theorem runtimeInterpolationBankDivisionParameters_eq_of_step_contracts
    (p : RuntimeInterpolationBankCarryInput) (d numeratorWidth quotientWidth
      denominatorWidth denominator : ℕ) (samples : Fin (d + 1) → ℤ)
    (term : Tally → Tally → ℤ)
    (hcount : runtimeLagrangeNodeCount (runtimeInterpolationBankPrepared p).1 =
      tally (d + 1))
    (hterm : ∀ coefficient node,
      term coefficient node = runtimeLagrangeBasisTerm samples coefficient node)
    (hzero : signedMagnitudeValue (runtimeInterpolationBankPrepared p).1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1) →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount
                  (runtimeInterpolationBankPrepared p).1),
                  (runtimeInterpolationBankPrepared p).1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount
                    (runtimeInterpolationBankPrepared p).1),
                    (runtimeInterpolationBankPrepared p).1) coefficient)
                (runtimeInterpolationBankPrepared p).1.2).2 + term coefficient node)
    (hcanonical : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      runtimeAccumulatorCanonical
        (generatedLagrangeScanFold
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1))
          (runtimeLagrangeDataAt
            (Iter.lineup (runtimeLagrangeNodeCount
              (runtimeInterpolationBankPrepared p).1),
              (runtimeInterpolationBankPrepared p).1) coefficient)
          (runtimeInterpolationBankPrepared p).1.2).2)
    (hwidth : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (generatedLagrangeScanFold
        (Iter.lineup (runtimeLagrangeNodeCount
          (runtimeInterpolationBankPrepared p).1))
        (runtimeLagrangeDataAt
          (Iter.lineup (runtimeLagrangeNodeCount
            (runtimeInterpolationBankPrepared p).1),
            (runtimeInterpolationBankPrepared p).1) coefficient)
        (runtimeInterpolationBankPrepared p).1.2).2.2.length = numeratorWidth)
    (hfit : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1) →
      (((Iter.lineup (runtimeLagrangeNodeCount
        (runtimeInterpolationBankPrepared p).1)).map (term coefficient)).sum).natAbs <
          2 ^ numeratorWidth)
    (hdivisor : (runtimePreparedDivisionOutput
      (runtimeInterpolationBankPrepared p)).2.1 = short denominatorWidth denominator)
    (hquotientWidth : p.2.2 = tally quotientWidth) :
    runtimeInterpolationBankDivisionParameters p =
      ((signedLagrangeCoefficientStream samples).map
          (runtimeSignedNumeratorWord numeratorWidth),
        (short denominatorWidth denominator, tally quotientWidth)) := by
  have hrepresentation := runtimeInterpolationBankFinalRepresentation_of_step_contract
    p numeratorWidth term hzero hstep hcanonical hwidth hfit
  exact runtimeInterpolationBankDivisionParameters_eq_of_basis_scan_contracts
    p d numeratorWidth quotientWidth denominatorWidth denominator samples term
    hcount hterm hrepresentation hdivisor hquotientWidth

#print axioms runtimeLagrangeBasisTerm_row_sum
#print axioms runtimeLagrangeBasisRows_eq_signedCoefficientStream
#print axioms list_abs_sum_lt_log_envelope
#print axioms runtimeProductInterpolationNumeratorAbs_fits
#print axioms runtimeInterpolationBankDivisionParameters_eq_of_basis_scan_contracts
#print axioms runtimeInterpolationBankGeneratedNumerators_signedValues_eq
#print axioms signedMagnitudeValue_eq_canonical_representation
#print axioms runtimeInterpolationBankFinalRepresentation_of_step_contract
#print axioms runtimeInterpolationBankDivisionParameters_eq_of_step_contracts
#print axioms runtimeInterpolationBankFinalRepresentation_of_prefix_contracts

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
