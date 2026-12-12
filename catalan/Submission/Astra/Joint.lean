/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Mixed
import Submission.Astra.Kernel
import Submission.CatalanMeasure.GenD.Analytic.MarkedMixedMajorant

namespace Astra
open Finset Matrix Polynomial Set OAI.InternalCatalan CatalanMeasure CatalanMeasure.Parametric
open CatalanMeasure.GenD.Analytic
noncomputable section
variable {N p m : ℕ}

abbrev allG (P : Parameters) (N : ℕ) := paramPinColFun P N (fun k : Fin (P.n N) => k.val)

theorem joint_factor (P : Parameters) (h : p+m=P.n N) (W : Mat m (P.n N))
    (y : Fin m → ℝ) (s t : Fin p → ℝ) :
    joint h (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel W t s =
    mixedDoubleWithAtoms (paramPinRowFun P N) (originalPolyAtoms P N y)
      (paramPinColFun P N (fun i : Fin p => i.val)) paramPinKernel t s * (residual s W).det := by
  let b := fun i => (s i)^(P.b N) * (1-s i)^(P.q N)
  have he {k : ℕ} : (of fun i (j : Fin k) => paramPinColFun P N (fun l => l.val) j (s i)) =
      (of fun i (j : Fin k) => b i * (s i)^(j:ℕ)) := by
    ext i j
    simp only [of_apply,paramPinColFun,Parametric.filteredColumn,eval_mul,eval_pow,eval_X,
      eval_sub,eval_one,pow_add,b]; ring
  unfold joint allG mixedDoubleWithAtoms
  rw [he,he,newton_det, ← mul_assoc _ _ (residual s W).det]

theorem joint_le {P : Parameters} (hP : Admissible P) (hN : 0 < N) (hpm : p+m=P.n N)
    (W : Mat m (P.n N)) (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hx0 : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ∈ Ioo (-1 : ℝ) 1) (hy0 : ∀ j, y j ≠ 0)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) {Q : Fin m → ℝ}
    (w : Fin m → ℝ) (hwpos : ∀ i, 0 < w i) (hwprod : ∏ i, w i = 1)
    (hweight : ∀ j i, |(rowCommonFactor P N).eval (realCoordinateInv (y j))| *
      ((m:ℝ) * |residual s W j i|) ≤ w i * (phys s * Q j)) :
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
  let A : Mat m m := of fun j i => (w i)⁻¹ * residual s W j i
  have hA : A.det = (residual s W).det := by
    unfold A; rw [det_mul_row (fun i => (w i)⁻¹) (residual s W),prod_inv_distrib,hwprod,inv_one,one_mul]
  have hw (j : Fin m) : c j * (∑ i, |A j i|) ≤ phys s * Q j := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast j.pos
    apply le_of_mul_le_mul_left _ hm
    calc
      _ = ∑ i, c j * ((m:ℝ) * |A j i|) := by rw [← mul_sum,← mul_sum]; ring
      _ ≤ ∑ _i : Fin m, phys s * Q j := by
        apply sum_le_sum; intro i _
        rw [show A j i = (w i)⁻¹ * residual s W j i from rfl,abs_mul,abs_inv,abs_of_pos (hwpos i),
          mul_left_comm (m:ℝ),mul_left_comm (c j),inv_mul_le_iff₀ (hwpos i)]
        exact hweight j i
      _ = _ := by simp
  have hdet : C * |(residual s W).det| ≤ phys s ^ m * ∏ j, Q j := by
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
  rw [joint_factor,abs_mul]
  refine (mul_le_mul_of_nonneg_right hbase (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hdet hp).trans_eq ?_
  exact mul_left_comm _ _ _
end
end Astra
#print axioms Astra.joint_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
