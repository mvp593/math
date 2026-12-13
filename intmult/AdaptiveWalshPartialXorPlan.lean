/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshXorElimination
import OAI.Computability.NearSquareRoot.KernelPassPartial

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier
open KernelNormalization Matrix SynchronizedPair
open scoped BigOperators

private def prefixAxes (k r : ℕ) := (List.finRange k).map (Fin.castAdd r)

private theorem prefixAxes_length (k r : ℕ) : (prefixAxes k r).length = k := by simp [prefixAxes]

private theorem partialPrefixChart (k r : ℕ) :
    partialLocal (prefixAxes k r) = partialChart (splitBits k r) (splitBits k r) := by
  classical
  have nodup : (prefixAxes k r).Nodup := (List.nodup_finRange k).map (Fin.castAdd_injective _ _)
  rw [partial_tensor _ nodup]
  ext y x
  change (∏ a, (if a ∈ prefixAxes k r then bitWalsh else 1) (y a) (x a)) = _
  rw [Fin.prod_univ_add]
  have hl (i : Fin k) : Fin.castAdd r i ∈ prefixAxes k r := by simp [prefixAxes]
  have hr (i : Fin r) : Fin.natAdd k i ∉ prefixAxes k r := by
    simp only [prefixAxes, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j h
    have v := congrArg Fin.val h
    simp at v
    omega
  simp only [hl, hr, ↓reduceIte]
  let e := splitBits k r
  have main : (∏ i : Fin k, walsh (y (Fin.castAdd r i)) (x (Fin.castAdd r i))) =
      (w : ℂ)^k * character ((e y).1 ⬝ᵥ (e x).1) := axis_character _ _
  rw [main]
  unfold partialChart
  by_cases h : (e y).2 = (e x).2
  · have eq (i : Fin r) : y (Fin.natAdd k i) = x (Fin.natAdd k i) := congrFun h i
    simp [e] at h
    simp [h, eq, e, Matrix.one_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have z : (∏ j : Fin r, (1 : Matrix (ZMod 2) (ZMod 2) ℂ)
        (y (Fin.natAdd k j)) (x (Fin.natAdd k j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
    change ¬(splitBits k r y).2 = (splitBits k r x).2 at h
    simp only [z, mul_zero, h, ↓reduceIte]

private theorem pushAddress_submatrix {A : ℕ} (M : Local A)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits A) :
    pushAddress (⇑ey.symm) * M * pushAddress (⇑ex) = M.submatrix ey ex := by
  classical
  ext y x
  simp only [Matrix.mul_apply, pushAddress, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul, Matrix.submatrix_apply]
  simp [eq_comm, LinearEquiv.eq_symm_apply]

/-- Emit the address changes by bounded binary elimination and reserve one
child call for each selected coordinate. -/
def walshPartialXorPlan {A k r : ℕ} (h : A = k + r)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × Bits r) : Plan A 1 1 := by
  subst A
  let front := walshLinearXorPlan (ex.trans (splitBits k r).symm)
  let back := walshLinearXorPlan ((splitBits k r).trans ey.symm)
  exact (back.seq (fullConversion (prefixAxes k r))).seq front

theorem walshPartialXorPlan_calls {A k r : ℕ} (h : A = k + r)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × Bits r) : (walshPartialXorPlan h ey ex).calls = k := by
  subst A
  simp [walshPartialXorPlan, Plan.calls, walshLinearXorPlan_calls,
    calls_fullConversion, prefixAxes_length]

theorem walshPartialXorPlan_implements {A k r : ℕ} (h : A = k + r)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × Bits r) :
    Implements (walshPartialXorPlan h ey ex) (partialChart ey ex) := by
  subst A
  let base := splitBits k r
  let cy := ey.trans base.symm
  let cx := ex.trans base.symm
  have baseCorrect := implements_partial (prefixAxes k r)
  rw [partialPrefixChart] at baseCorrect
  have exec := ((walshLinearXorPlan_implements cy.symm).seq baseCorrect).seq (walshLinearXorPlan_implements cx)
  rw [pushAddress_submatrix] at exec
  have e : (partialChart base base).submatrix cy cx = partialChart ey ex := by
    ext y x
    have fy : base (cy y) = ey y := base.apply_symm_apply _
    have fx : base (cx x) = ex x := base.apply_symm_apply _
    simp only [partialChart, Matrix.submatrix_apply, fy, fx]
    split_ifs <;> rfl
  rw [e] at exec
  exact exec

#print axioms walshPartialXorPlan_implements
#print axioms walshPartialXorPlan_calls

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
