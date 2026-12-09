/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.ShiftedColumns
public import Submission.CatalanMeasure.GenD.Signed.Keyhole
public import Submission.CatalanMeasure.Parametric.RestrictedWeights

@[expose] public section

namespace CatalanMeasure.GenD.Signed.Keyhole

open Polynomial Finset CatalanMeasure.Parametric

private theorem cutoff (I : ℕ) (Q : ℝ[X]) (L : ℕ) (hL : Q.natDegree < L) :
    keyholeFunctional I Q = 4 * ∑ l ∈ range L, centralR l * Q.coeff (I+2*l) := by
  unfold keyholeFunctional
  congr 1
  apply sum_subset_zero_on_sdiff (range_mono (by omega))
  · intro i hi
    have h := mem_sdiff.mp hi
    have hl : Q.natDegree+1 ≤ i := by simpa using h.2
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · intro i hi
    rfl

/-- The whole transformed column is controlled by one application of the keyhole
bound to a single polynomial. Taking absolute values term by term would discard
the factor (X-d)^(n-1-k). -/
theorem keyhole_shiftedColumns (I : ℕ) {n : ℕ} (d : ℝ) (k : Fin n) (Q : ℝ[X]) :
    (∑ j : Fin n, shiftedColumnBasis n d j k * keyholeFunctional (I+j) Q) =
      keyholeFunctional (I+(n-1)) (Q*(X-C d)^(n-1-k)) := by
  classical
  let S := Q*(X-C d)^(n-1-k)
  let L := Q.natDegree + S.natDegree + 1
  have hL : Q.natDegree < L := by dsimp [L]; omega
  have hLS : S.natDegree < L := by dsimp [L]; omega
  change _ = keyholeFunctional _ S
  rw [cutoff _ _ L hLS]
  simp_rw [cutoff (I+_) Q L hL]
  conv_lhs =>
    enter [2, j]
    rw [← mul_assoc, mul_comm _ 4, mul_assoc, mul_sum]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro l _
  have hcoe : S.coeff (I+(n-1)+2*l) =
      ∑ j : Fin n, shiftedColumnBasis n d j k * Q.coeff (I+j+2*l) := by
    dsimp [S]
    rw [← reverse_shiftedColumnBasis d k, mul_sum, finsetSum_coeff]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, coeff_mul_X_pow']
    have hj := j.isLt
    rw [if_pos (by omega), show I+(n-1)+2*l-(n-1-j) = I+j+2*l by omega,
      mul_comm Q (C _), coeff_C_mul]
  rw [hcoe, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem restrictedWeight_shiftedColumns (P : Parameters) (N : ℕ) {n J : ℕ} (d : ℝ) (k : Fin n)
    (τ : Fin J → ℝ) (a : Fin J)
    (hdeg : ∀ e, P.H N ≤ e → (rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a).coeff e = 0) :
    (∑ j : Fin n, shiftedColumnBasis n d j k * restrictedWeight P N j τ a) =
      keyholeFunctional (P.b N + P.q N + (n-1))
        ((rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a * (X-1)^(P.q N)) *
          (X-C d)^(n-1-k)) / (rowCommonFactor P N).eval (τ a) := by
  simp only [restrictedWeight, polynomialFunctional_eq_keyhole P N _ _ hdeg, mul_div_assoc',
    ← sum_div]
  have hi (j : Fin n) : P.b N + (j : ℕ) + P.q N = P.b N + P.q N + j := by omega
  simp_rw [hi]
  rw [keyhole_shiftedColumns]

end CatalanMeasure.GenD.Signed.Keyhole
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
