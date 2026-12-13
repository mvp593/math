/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCommon

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private width_le weight_bound from AdaptiveWalshChargedPrecision
open private queryWeight from AdaptiveWalshSharedPencil
open private Entry weight from AdaptiveWalshFreeMiddleExecution
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 1024
variable {k h : ℕ}

def massBound (k : ℕ) := (2:ℝ)^(2 * W k)

theorem coefficient_le (r : WalshRectangleAt k) :
    ‖(hermiteFractionValue (walshRectangleAtCoefficientWord k r) : ℂ)‖ ≤ massBound k := by
  let q := walshRectangleAtCoefficientWord k r
  have hd : (1 : ℝ) ≤ Bits.value q.2 := by exact_mod_cast (walshRectangleAtCoefficientWord_spec k r).2
  have hl : q.1.2.length ≤ 2 * W k := by
    have h₁ := walshRectangleAtCoefficientWord_width k r
    have h₂ := width_le k
    unfold q; omega
  change ‖(hermiteFractionValue q : ℂ)‖ ≤ _
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  simp only [hermiteFractionValue,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ Bits.value q.2),← Int.cast_abs,Grid.abs_whole,Int.cast_natCast]
  refine (div_le_self (by positivity) hd).trans ?_
  unfold massBound
  exact_mod_cast (Bits.value_lt q.1.2).le.trans (Nat.pow_le_pow_right (by decide) hl)

theorem scaled_le (r : WalshRectangleAt k) (b : Fin (walshShiftCount k)) (j : Fin (walshQueryCount k)) :
    ‖((queryWeight k b j * hermiteFractionValue (walshRectangleAtCoefficientWord k r) : ℚ) : ℂ)‖ ≤
      massBound k := by
  rw [Rat.cast_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (coefficient_le r)
  simp [queryWeight,norm_pow]
  norm_num

theorem factor_le (i : Index k) (q : Query k) : ‖(factor i q : ℂ)‖ ≤ massBound k := scaled_le _ _ _

theorem middle_le (f : Rect k) (e : Entry f) (r : Coord k h) :
    ‖(weight f (walshRectangleAtCoefficientWord k (.inr f)) e r : ℂ)‖ ≤ massBound k := by
  unfold weight
  split
  · rw [Rat.cast_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (scaled_le _ _ _)
    unfold freeBridgeSign
    rw [Rat.cast_prod,norm_prod]
    apply le_of_eq
    apply Finset.prod_eq_one
    intro i _; split <;> simp
  · rw [Rat.cast_zero,norm_zero]; unfold massBound; positivity

theorem common_length (k : ℕ) : (commonAxes k).length ≤ 32 * W k := by
  apply le_trans _ (weight_bound k)
  unfold commonAxes
  generalize commonOpsAt k = l
  induction l with
  | nil => exact le_rfl
  | cons op l ih =>
    unfold sourceAxes at *
    simp at ih
    cases op <;> simp [List.filterMap_append,chargedSpineWeight] <;> omega

theorem src_length (f : Rect k) (w : WalshFilmLabel k) : (sourceAxes (srcOps f w)).length ≤ 8 * W k ^ 2 := by
  apply (generatedSourceAxes_length_le k f w).trans
  split
  · exact VisitCountBound.commonAxes_le k
  · exact Nat.zero_le _

theorem dst_length (f : Rect k) (w : WalshFilmLabel k) : (sourceAxes (dstOps f w)).length ≤ 8 * W k ^ 2 := by
  apply (generatedTargetAxes_length_le k f w).trans
  split
  · exact VisitCountBound.commonAxes_le k
  · exact Nat.zero_le _

#print axioms factor_le
#print axioms middle_le
#print axioms common_length
#print axioms src_length
#print axioms dst_length
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
