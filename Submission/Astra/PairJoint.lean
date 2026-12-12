/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.PairWeight
namespace Astra.PairBasis
open Polynomial OAI.InternalCatalan Set Finset Filter CatalanMeasure.Parametric
open CatalanMeasure.GenD CatalanMeasure.GenD.Analytic CatalanMeasure.GenD.Signed
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData TerminalC ShiftedContour
noncomputable section
variable {N p m : ℕ}

def basis (N : ℕ) (i : Fin m) : ℝ[X] := if i.val < 2*N then X^i.val else B (11/32) 1 N i

def charge (N : ℕ) (i : Fin m) : ℝ := if i.val < 2*N then psi else fee

theorem charge_sum (hm : 2*N < m) : ∑ i : Fin m, charge N i = fee*m + 2996/1000*N := by
  have h : ∀ i : Fin m, charge N i = fee + (if i < (⟨2*N,hm⟩ : Fin m) then psi-fee else 0) := by
    intro i; unfold charge; change _ = fee + (if i.val < 2*N then psi-fee else 0)
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_filter]
  have e : (univ.filter fun i : Fin m => i < (⟨2*N,hm⟩ : Fin m)) = Finset.Iio ⟨2*N,hm⟩ := by ext; simp
  rw [e,sum_const,Fin.card_Iio,nsmul_eq_mul]
  norm_num [psi,fee]; ring

theorem joint_pair : ∀ᶠ N : ℕ in atTop, ∀ p m (h : p+m=P.n N), 2*N < m →
    ∀ (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ) (a : Fin m → Fin (J P N)),
    (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
    (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) →
    (∀ i, s i ∈ Ioo (0 : ℝ) 1) → (∀ j, realCoordinateInv (y j) = nodes N (a j)) →
    ∀ w : ℝ, fee*m + 2996/1000*N ≤ w*m →
    |joint h (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
      (nodesW P nodes N a) (realCoordinateInv ∘ x) s| ≤
      phys s ^ m * (markedSheetFree P N h x y s *
        ∏ j, (N:ℝ) * Real.exp ((w + δc (realCoordinateInv (y j))) * N)) := by
  filter_upwards [unit_weights,pair_weights,eventually_gt_atTop (0:ℕ)] with N hu hv hn
  intro p m h hm x y s a hx hx0 hy hy0 hs hcoord w hw
  let avg := (∑ i : Fin m, charge N i) / (m:ℝ)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hav : avg ≤ w := (div_le_iff₀ hm0).mpr (by rw [charge_sum hm]; exact hw)
  let wt : Fin m → ℝ := fun i => Real.exp ((charge N i-avg)*N)
  have hp : ∏ i, wt i = 1 := by
    unfold wt
    rw [← Real.exp_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [avg,mul_div_cancel₀ _ hm0.ne',sub_self,zero_mul,Real.exp_zero]
  refine joint_basis dc58.admissible hn h _ x y s hx hx0 hy hy0 hs
    (Q := fun j => (N:ℝ) * Real.exp ((w + δc (realCoordinateInv (y j))) * N))
    (basis N) ?_ ?_ wt (fun _ => Real.exp_pos _) hp ?_
  · intro i; unfold basis; split
    · exact monic_X_pow _
    · exact Bmonic _ _ _ _
  · intro i; unfold basis; split
    · rw [natDegree_X_pow]
    · exact Bdeg _ _ _ _ (by omega)
  intro j i
  rw [hcoord]
  refine le_trans (b := phys s * ((N:ℝ) * Real.exp ((charge N i + δc (nodes N (a j))) * N))) ?_ ?_
  · by_cases hi : i.val < 2*N
    · simpa only [residualB,Matrix.of_apply,basis,charge,if_pos hi,residual] using hu p m h s hs a j i
    · simpa only [residualB,Matrix.of_apply,basis,charge,if_neg hi] using hv p m h s hs a j i (le_of_not_gt hi)
  · unfold wt
    rw [mul_left_comm (Real.exp _) (phys s),mul_left_comm (Real.exp _) (N:ℝ),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hav (Nat.cast_nonneg (α:=ℝ) N)]))
      (Nat.cast_nonneg _)) (phys_nn hs)

#print axioms joint_pair
end
end Astra.PairBasis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
