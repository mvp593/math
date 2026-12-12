/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Joint
namespace Astra
open Finset Matrix Polynomial Set OAI.InternalCatalan CatalanMeasure CatalanMeasure.Parametric
open CatalanMeasure.GenD.Analytic
noncomputable section
variable {N p m : ℕ}
namespace PairBasis
variable {n : ℕ}

def residualB (s : Fin p → ℝ) (W : Mat m n) (B : Fin m → ℝ[X]) : Mat m m :=
  of fun a i => ∑ j : Fin n, W a j * (van s * B i).coeff j

/-- Nonhomogeneous monic polynomials of the right degrees can replace all the residual
    monomials simultaneously, without changing the determinant. -/
theorem det_monic (s : Fin p → ℝ) (W : Mat m n) (B : Fin m → ℝ[X])
    (hm : ∀ i, (B i).Monic) (hd : ∀ i, (B i).natDegree = (i:ℕ)) :
    (residualB s W B).det = (residual s W).det := by
  let T : Mat m m := of fun j i => (B i).coeff j
  have hT : T.det = 1 := by
    rw [det_of_upperTriangular]
    · refine prod_eq_one fun i _ => ?_
      change (B i).coeff (i:ℕ) = 1
      exact (hd i) ▸ (hm i).coeff_natDegree
    · intro j i h
      exact coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact h)
  have hc (i : Fin m) (k : ℕ) : (van s * B i).coeff k =
      ∑ j : Fin m, (van s * X^(j:ℕ)).coeff k * T j i := by
    have e := (B i).as_sum_range_C_mul_X_pow' (show (B i).natDegree < m by rw [hd]; exact i.isLt)
    rw [Finset.sum_range] at e
    rw [e,Finset.mul_sum,finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,coeff_C_mul,mul_comm]; rfl
  have eq : residualB s W B = residual s W * T := by
    ext a i
    simp only [residualB,residual,mul_apply,of_apply,hc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact sum_comm
  rw [eq,det_mul,hT,mul_one]

theorem joint_basis {P : Parameters} (hP : Admissible P) (hN : 0 < N) (hpm : p+m=P.n N)
    (W : Mat m (P.n N)) (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hx0 : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1) (hy0 : ∀ j, y j ≠ 0)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) {Q : Fin m → ℝ}
    (B : Fin m → ℝ[X]) (hmB : ∀ i, (B i).Monic) (hdB : ∀ i, (B i).natDegree = (i:ℕ))
    (w : Fin m → ℝ) (hwpos : ∀ i, 0 < w i) (hwprod : ∏ i, w i = 1)
    (hweight : ∀ j i, |(rowCommonFactor P N).eval (realCoordinateInv (y j))| *
      ((m:ℝ) * |residualB s W B j i|) ≤ w i * (phys s * Q j)) :
    |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel W
      (realCoordinateInv ∘ x) s| ≤
      (∏ l, (1 + 3/4 * s l)) ^ m * (markedSheetFree P N hpm x y s * ∏ j, Q j) := by
  let c := fun j => |(rowCommonFactor P N).eval (realCoordinateInv (y j))|
  let C := ∏ j, c j
  have hc (j : Fin m) : 0 < c j := by
    apply abs_pos.mpr
    apply rowCommonFactor_eval_ne_zero_of P N
    · unfold realCoordinateInv
      exact div_ne_zero (mul_ne_zero (by norm_num) (hy0 j)) (by positivity)
    · exact (sub_pos.mp (one_sub_realCoordinateInv_pos (hy j))).ne
  have hC : 0 < C := prod_pos fun j _ => hc j
  have hp : 0 ≤ markedSheetFree P N hpm x y s := by
    unfold markedSheetFree
    exact div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (prod_nonneg fun j _ => paramRowNodeWeight_nonneg P N (hy j)))
      (paramPinPrincipal_nonneg P N x s hx hs)) hC.le
  let A : Mat m m := of fun j i => (w i)⁻¹ * residualB s W B j i
  have hA : A.det = (residualB s W B).det := by
    unfold A; rw [det_mul_row (fun i => (w i)⁻¹) (residualB s W B),prod_inv_distrib,hwprod,inv_one,one_mul]
  have hw (j : Fin m) : c j * (∑ i, |A j i|) ≤ phys s * Q j := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast j.pos
    apply le_of_mul_le_mul_left _ hm
    calc
      _ = ∑ i, c j * ((m:ℝ) * |A j i|) := by rw [← mul_sum,← mul_sum]; ring
      _ ≤ ∑ _i : Fin m, phys s * Q j := by
        apply sum_le_sum; intro i _
        rw [show A j i = (w i)⁻¹ * residualB s W B j i from rfl,abs_mul,abs_inv,abs_of_pos (hwpos i),
          mul_left_comm (m:ℝ),mul_left_comm (c j),inv_mul_le_iff₀ (hwpos i)]
        exact hweight j i
      _ = _ := by simp
  have hdet : C * |(residualB s W B).det| ≤ phys s ^ m * ∏ j, Q j := by
    rw [← hA]
    have h := abs_det_le_prod_col_sum A.transpose
    rw [det_transpose] at h
    refine (mul_le_mul_of_nonneg_left h hC.le).trans ?_
    have hh := prod_le_prod₀ (s := univ) (fun j _ => mul_nonneg (hc j).le
      (sum_nonneg fun i _ => abs_nonneg (A j i))) (fun j _ => hw j)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
    exact hh
  have hbase := original_poly_atoms_mixedDouble_le_of_vand hP hN hpm (fun j : Fin p => (j : ℕ))
    x y s hx hx0 hy hy0 hs (F := 1) (by change |(vandermonde s).det| ≤ _; rw [det_vandermonde, one_mul])
  rw [one_mul] at hbase
  have heq : markedSheetFree P N hpm x y s * C =
      |(markedLaurentMatrix (P.g N)
        (fun i => Fin.append x y (Fin.cast hpm.symm i))
        (fun i => Fin.addCases (fun _ => false) (fun _ => true) (Fin.cast hpm.symm i))).det| *
        (∏ j, paramRowNodeWeight P N (y j)) * paramPinPrincipal P N x s := by
    exact div_mul_cancel₀ _ hC.ne'
  rw [← heq] at hbase
  rw [joint_factor,abs_mul,← det_monic s W B hmB hdB]
  refine (mul_le_mul_of_nonneg_right hbase (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hdet hp).trans_eq ?_
  exact mul_left_comm _ _ _

#print axioms det_monic
#print axioms joint_basis
end PairBasis
end
end Astra
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
