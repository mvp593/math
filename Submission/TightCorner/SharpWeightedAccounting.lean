/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.WeightedAccounting
import Submission.OAI.Probability.MatroidProphet.Rounding

/-! Sharp geometric conversion of cumulative rank counts to rounded value.
Retaining `(B - 1) / B` rather than the coarse `1 / 2` is essential at the record. -/

namespace TightCorner
open OAI.MatroidProphet Finset

lemma beta_mul_sum_zpow_le (B : ℝ) (hB : 1 < B) (s : Finset ℤ) (l : ℤ)
    (hsl : ∀ i ∈ s, i ≤ l) :
    ((B - 1) / B) * (∑ i ∈ s, B ^ i) ≤ B ^ l := by
  have hp : 0 < B := zero_lt_one.trans hB
  have hd : 0 < B - 1 := sub_pos.mpr hB
  have hs := (sum_zpow_lt_upper B hB s (l+1) (fun i hi => by
    have := hsl i hi
    omega)).le
  rw [zpow_add_one₀ hp.ne'] at hs
  calc
    _ ≤ ((B - 1) / B) * (B ^ l * B / (B - 1)) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hd.le hp.le)
    _ = _ := by
      field_simp [hp.ne', hd.ne']
      <;> ring

/-- Each accepted element pays once for all analyzed levels at or below its level. -/
theorem sharp_cumulative_weight_bound {α : Type*} [DecidableEq α]
    (B : ℝ) (hB : 1 < B) (A : Finset α) (level : α → ℤ) (analyzed : Finset ℤ) :
    ((B - 1) / B) *
      (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => i ≤ level e)).card : ℝ)) ≤
      ∑ e ∈ A, B ^ level e := by
  classical
  have heq : (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => i ≤ level e)).card : ℝ)) =
      ∑ e ∈ A, ∑ i ∈ analyzed with i ≤ level e, B ^ i := by
    simp_rw [sum_filter]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_filter]
    simp [mul_comm]
  rw [heq, mul_sum]
  exact sum_le_sum fun e _ => beta_mul_sum_zpow_le B hB _ _
    (fun i hi => (mem_filter.mp hi).2)

theorem sharp_cumulative_option_weight_bound {α : Type*} [DecidableEq α]
    (B : ℝ) (hB : 1 < B) (A : Finset α) (level : α → Option ℤ) (analyzed : Finset ℤ) :
    ((B - 1) / B) *
      (∑ i ∈ analyzed, B ^ i * ((A.filter (fun e => ∃ j, level e = some j ∧ i ≤ j)).card : ℝ)) ≤
      ∑ e ∈ A, levelWeight B (level e) := by
  classical
  let P := A.filter (fun e => level e ≠ none)
  have hfilter (i : ℤ) : P.filter (fun e => i ≤ (level e).getD 0) =
      A.filter (fun e => ∃ j, level e = some j ∧ i ≤ j) := by
    ext e
    cases he : level e <;> simp [P, he]
  have hsum : (∑ e ∈ P, B ^ (level e).getD 0) = ∑ e ∈ A, levelWeight B (level e) := by
    unfold P
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    cases level e <;> simp [levelWeight]
  simpa only [hfilter, hsum] using
    sharp_cumulative_weight_bound B hB P (fun e => (level e).getD 0) analyzed

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
