/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimePreparedDivision
import AdaptiveInterpolationGeneratedFoldSemantics

/-! Semantic contract for the prepared runtime numerator stage. The premises
are exactly the initial-zero and per-update no-overflow/value obligations;
under those explicit conditions, the emitted signed words decode to the
coefficient-wise sums over the same retained, ordered node/sample bank. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem signedLagrangeAccumulation_coeff_eq_basis_sum
    {d coefficient : ℕ} (samples : Fin (d + 1) → ℤ) :
    (signedLagrangeAccumulation samples).coeff coefficient =
      ∑ j : Fin (d + 1),
        samples j * (lagrangeFactorialBasis j).coeff coefficient := by
  classical
  unfold signedLagrangeAccumulation
  simp

#print axioms signedLagrangeAccumulation_coeff_eq_basis_sum

theorem list_range_sum_eq_fin_sum {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]

#print axioms list_range_sum_eq_fin_sum

theorem signedLagrangeAccumulation_coeff_eq_range_sum
    {d coefficient : ℕ} (samples : Fin (d + 1) → ℤ) :
    (signedLagrangeAccumulation samples).coeff coefficient =
      ((List.range (d + 1)).map (fun j =>
        if hj : j < d + 1 then
          samples ⟨j, hj⟩ *
            (lagrangeFactorialBasis (⟨j, hj⟩ : Fin (d + 1))).coeff coefficient
        else 0)).sum := by
  let f (j : ℕ) :=
    if hj : j < d + 1 then
      samples ⟨j, hj⟩ *
        (lagrangeFactorialBasis (⟨j, hj⟩ : Fin (d + 1))).coeff coefficient
    else 0
  calc
    (signedLagrangeAccumulation samples).coeff coefficient =
        ∑ i : Fin (d + 1), samples i *
          (lagrangeFactorialBasis i).coeff coefficient :=
      signedLagrangeAccumulation_coeff_eq_basis_sum samples
    _ = ∑ i : Fin (d + 1), f i.val := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [f, Nat.lt_succ_iff.mp i.isLt]
    _ = ((List.range (d + 1)).map f).sum :=
      (list_range_sum_eq_fin_sum f).symm

#print axioms signedLagrangeAccumulation_coeff_eq_range_sum

theorem runtimePreparedDivisionOutput_numerators_eq_node_sums
    (p : RuntimePreparedDivisionInput) (term : Tally → Tally → ℤ)
    (hzero : signedMagnitudeValue p.1.2.2 = 0)
    (hstep : ∀ (coefficient : Tally),
      coefficient ∈ Iter.lineup (runtimeLagrangeNodeCount p.1) →
      ∀ (pre : List Tally) (node : Tally),
        node ∈ Iter.lineup (runtimeLagrangeNodeCount p.1) →
        signedMagnitudeValue
            (generatedLagrangeScanUpdate
              (runtimeLagrangeDataAt
                (Iter.lineup (runtimeLagrangeNodeCount p.1), p.1) coefficient)
              node
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount p.1), p.1) coefficient)
                p.1.2)).2 =
          signedMagnitudeValue
              (generatedLagrangeScanFold pre
                (runtimeLagrangeDataAt
                  (Iter.lineup (runtimeLagrangeNodeCount p.1), p.1) coefficient)
                p.1.2).2 + term coefficient node) :
    ((runtimePreparedDivisionOutput p).2.2).map signedMagnitudeValue =
      (Iter.lineup (runtimeLagrangeNodeCount p.1)).map
        (fun coefficient =>
          ((Iter.lineup (runtimeLagrangeNodeCount p.1)).map
            (term coefficient)).sum) := by
  let indices := Iter.lineup (runtimeLagrangeNodeCount p.1)
  have hdecode := runtimeLagrangeCoefficientWords_decode indices (indices, p.1)
  change ((indices.map (runtimeLagrangeCoefficientWord (indices, p.1))).map
      interpolationSignedDecode).map signedMagnitudeValue =
    indices.map (fun coefficient =>
      (indices.map (term coefficient)).sum)
  rw [hdecode]
  simp only [List.map_map]
  apply List.map_congr_left
  intro coefficient hcoefficient
  exact generatedLagrangeScanFold_value_of_step
    (runtimeLagrangeDataAt (indices, p.1) coefficient) p.1.2
    indices (term coefficient) hzero
    (by
      intro pre node hnode
      exact hstep coefficient hcoefficient pre node hnode)

#print axioms runtimePreparedDivisionOutput_numerators_eq_node_sums

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
