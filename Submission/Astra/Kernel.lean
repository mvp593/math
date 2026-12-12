/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Newton
import Submission.CatalanMeasure.GenD.Signed.ShiftedKeyhole

namespace Astra
open Polynomial Finset CatalanMeasure CatalanMeasure.GenD.Signed.Keyhole CatalanMeasure.Parametric
noncomputable section
variable {p n m : ℕ}

def rev (n : ℕ) (R : ℝ[X]) := ∑ k : Fin n, C (R.coeff k) * X^(n-1-k)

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

theorem key_rev (I n : ℕ) (Q R : ℝ[X]) :
    (∑ j : Fin n, R.coeff j * keyholeFunctional (I+j) Q) =
      keyholeFunctional (I+(n-1)) (Q * rev n R) := by
  let S := Q * rev n R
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
      ∑ j : Fin n, R.coeff j * Q.coeff (I+j+2*l) := by
    dsimp [S,rev]
    rw [mul_sum, finsetSum_coeff]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, coeff_mul_X_pow']
    have hj := j.isLt
    rw [if_pos (by omega), show I+(n-1)+2*l-(n-1-j) = I+j+2*l by omega,
      mul_comm Q (C _), coeff_C_mul]
  rw [hcoe, mul_sum]
  apply sum_congr rfl
  intro j _; ring

theorem weight_rev (P : Parameters) (N n : ℕ) {J : ℕ} (τ : Fin J → ℝ) (a : Fin J)
    (hdeg : ∀ e, P.H N ≤ e → (rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a).coeff e = 0)
    (R : ℝ[X]) :
    (∑ j : Fin n, restrictedWeight P N j τ a * R.coeff j) =
      keyholeFunctional (P.b N + P.q N + (n-1))
        ((rowCommonFactor P N * OAI.InternalCatalan.quadBasis τ a * (X-1)^(P.q N)) * rev n R) /
          (rowCommonFactor P N).eval (τ a) := by
  simp_rw [mul_comm (restrictedWeight P N _ τ a)]
  simp only [restrictedWeight, polynomialFunctional_eq_keyhole P N _ _ hdeg, mul_div_assoc', ← sum_div]
  have hi (j : Fin n) : P.b N + (j : ℕ) + P.q N = P.b N + P.q N + j := by omega
  simp_rw [hi]
  rw [key_rev]

theorem rev_eval (R : ℝ[X]) (hr : R.natDegree < n) {z : ℂ} (hz : z ≠ 0) :
    ((rev n R).map (algebraMap ℝ ℂ)).eval z =
      z^(n-1) * (R.map (algebraMap ℝ ℂ)).eval z⁻¹ := by
  rw [eval_map,rev,eval₂_finsetSum,eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le hr),sum_range,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,coeff_map]
  have h : z^(n-1-k) * z^(k:ℕ) = z^(n-1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← h,inv_pow]; field_simp

def phys (s : Fin p → ℝ) := ∏ i, (1 + 3/4 * s i)
def profile (z : ℂ) := max 1 ((4/7 : ℝ) * ‖z-1‖)

theorem phys_nn {s : Fin p → ℝ} (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ phys s :=
  prod_nonneg fun i _ => by have := (hs i).1; positivity

theorem affine {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (z : ℂ) :
    ‖1 - (s:ℂ)*z‖ ≤ (1+3/4*s) * profile z := by
  have ha : 1 ≤ profile z := le_max_left _ _
  have hb : (4/7 : ℝ) * ‖z-1‖ ≤ profile z := le_max_right _ _
  calc
    _ = ‖((1-s:ℝ):ℂ) + (s:ℂ)*(1-z)‖ := by push_cast; ring_nf
    _ ≤ ‖((1-s:ℝ):ℂ)‖ + ‖(s:ℂ)*(1-z)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le),
        Real.norm_of_nonneg hs.1.le, norm_sub_rev]
      nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2.le),mul_le_mul_of_nonneg_left hb hs.1.le]

theorem rev_bound (h : p+m=n) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (j : Fin m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((rev n (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ phys s * profile z ^ n := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  rw [rev_eval _ (van_degree_lt h s j) hn, norm_mul, norm_pow,hz,one_pow,one_mul]
  simp only [van, Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow,eval_mul,eval_prod,eval_sub,eval_X,eval_C,eval_pow,norm_mul,
    norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,norm_prod]
  have he (i : Fin p) : ‖z⁻¹ - algebraMap ℝ ℂ (s i)‖ ≤ (1+3/4*s i) * profile z := by
    have eq : z * (z⁻¹ - algebraMap ℝ ℂ (s i)) = 1 - (s i:ℂ)*z := by
      rw [mul_sub,mul_inv_cancel₀ hn,mul_comm z]; rfl
    have hh := affine (hs i) z
    rw [← eq,norm_mul,hz,one_mul] at hh
    exact hh
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => he i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (phys_nn hs)
end
end Astra
#print axioms Astra.rev_bound
#print axioms Astra.weight_rev
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
