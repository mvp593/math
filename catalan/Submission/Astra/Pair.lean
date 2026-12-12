/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Basis
namespace Astra.PairBasis
open Polynomial Finset
noncomputable section
variable {n m p : ℕ}

def Q (a b : ℝ) : ℝ[X] := X^2 + (C a * X + C b)
def B (a b : ℝ) (k : ℕ) (j : Fin m) : ℝ[X] := Q a b ^ k * X^(j.val-2*k)

theorem Qlow (a b : ℝ) : degree (C a * X + C b) < 2 := by
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (degree_mul_le _ _)
    exact lt_of_le_of_lt (add_le_add degree_C_le degree_X.le) (by norm_num)
  · exact degree_C_le.trans_lt (by norm_num)

theorem Qmonic (a b : ℝ) : (Q a b).Monic := monic_X_pow_add (by simpa using Qlow a b)
theorem Qdegree (a b : ℝ) : (Q a b).natDegree = 2 := by
  rw [Q,natDegree_add_eq_left_of_degree_lt (by simpa using Qlow a b),natDegree_X_pow]

theorem Bmonic (a b : ℝ) (k : ℕ) (j : Fin m) : (B a b k j).Monic :=
  ((Qmonic a b).pow k).mul (monic_X_pow _)

theorem Bdeg (a b : ℝ) (k : ℕ) (j : Fin m) (h : 2*k ≤ j.val) : (B a b k j).natDegree = j.val := by
  rw [B,natDegree_mul_X_pow _ (pow_ne_zero _ (Qmonic a b).ne_zero),natDegree_pow,Qdegree]; omega

theorem rev_pair (s : Fin p → ℝ) (hpm : p+m=n) (a b : ℝ) (k : ℕ) (j : Fin m) (hj : 2*k ≤ j.val)
    {z : ℂ} (hz : z ≠ 0) :
    ‖((rev n (van s * B a b k j)).map (algebraMap ℝ ℂ)).eval z‖ =
    ‖((rev n (van s * X^j.val)).map (algebraMap ℝ ℂ)).eval z‖ * ‖1+(a:ℂ)*z+(b:ℂ)*z^2‖^k := by
  have hdeg : (van s * B a b k j).natDegree < n := by
    rw [natDegree_mul (van_monic s).ne_zero (Bmonic _ _ _ _).ne_zero, van_degree, Bdeg a b k j hj]
    omega
  have he : ((B a b k j).map (algebraMap ℝ ℂ)).eval z⁻¹ =
      (z⁻¹)^j.val * (1+(a:ℂ)*z+(b:ℂ)*z^2)^k := by
    simp only [B,Q,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_X,eval_mul,eval_pow,eval_add,eval_C,eval_X]
    rw [show (z⁻¹)^2 + (algebraMap ℝ ℂ a * z⁻¹ + algebraMap ℝ ℂ b) =
        (z⁻¹)^2 * (1+(a:ℂ)*z+(b:ℂ)*z^2) by simp; field_simp; ring]
    rw [mul_pow,← pow_mul,mul_right_comm,← pow_add,Nat.add_sub_of_le hj]
  rw [rev_eval _ hdeg hz, rev_eval _ (van_degree_lt hpm s j) hz]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X,he,
    ← mul_assoc,norm_mul,norm_pow]

theorem on_circle {a b : ℝ} {z : ℂ} (hb : b*‖z‖^2=1) :
    ‖1+(a:ℂ)*z+(b:ℂ)*z^2‖ = |a + 2*b*z.re| * ‖z‖ := by
  have h : 1+(a:ℂ)*z+(b:ℂ)*z^2 = ((a+2*b*z.re:ℝ):ℂ)*z := by
    rw [Complex.sq_norm,Complex.normSq_apply] at hb
    apply Complex.ext <;> simp [sq] <;> linarith only [hb]
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]

#print axioms rev_pair
#print axioms on_circle
end
end Astra.PairBasis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
