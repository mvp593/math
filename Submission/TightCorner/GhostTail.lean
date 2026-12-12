/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.GhostLaw
import Submission.TightCorner.ChenFocalTailM

namespace TightCorner
open OAI.MatroidProphet Finset MeasureTheory
noncomputable section
variable {k : ℕ} (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))

def forcedErr (b : Fin k → ChenDCSeed) (P : Finset (Fin k)) : ℝ :=
  univ.inf' univ_nonempty (fun F : Finset (Fin k) =>
    chenMultiplicityExcess Q (chenFocalRoleEvent (aug b (P ∪ F)))) - (5 / 2) * P.card

def softErr (b : Fin k → ChenDCSeed) : ℝ :=
  univ.sup' univ_nonempty (forcedErr Q b)

theorem exists_aug_le (b : Fin k → ChenDCSeed) (P : Finset (Fin k)) :
    ∃ J, P ⊆ J ∧ chenMultiplicityExcess Q (chenFocalRoleEvent (aug b J)) ≤
       softErr Q b + (5 / 2) * P.card := by
  have h : forcedErr Q b P ≤ softErr Q b := le_sup' _ (mem_univ _)
  unfold forcedErr at h
  obtain ⟨F,_,hF⟩ := exists_mem_eq_inf' univ_nonempty (fun F : Finset (Fin k) =>
    chenMultiplicityExcess Q (chenFocalRoleEvent (aug b (P ∪ F))))
  rw [hF] at h
  exact ⟨P ∪ F, subset_union_left, sub_le_iff_le_add.mp h⟩

private theorem ghost_pos : 0 < (ghostRate : ℝ) := by norm_num [ghostRate, t, tau]
private theorem ghost_le : (ghostRate : ℝ) ≤ 1 := by norm_num [ghostRate, t, tau]

private def ghostTerm (x : ℝ) (l : ℕ) (b : Fin k → ChenDCSeed) : ℝ :=
  ((ghostRate : ℝ) ^ l)⁻¹ * bitsExpectation (fun _ => (ghostRate : ℝ)) univ (fun F =>
    if x + (5 / 2) * l < chenMultiplicityExcess Q (chenFocalRoleEvent (aug b F)) then 1 else 0)

private theorem term_nn (x : ℝ) (l : ℕ) (b : Fin k → ChenDCSeed) : 0 ≤ ghostTerm Q x l b := by
  have hr := ghost_pos
  apply mul_nonneg (by positivity)
  apply bitsExpectation_nonneg _ (fun _ => hr.le) (fun _ => ghost_le)
  intro S _
  split <;> norm_num

private theorem soft_ind (x : ℝ) (b : Fin k → ChenDCSeed) :
    (if x < softErr Q b then (1 : ℝ) else 0) ≤ ∑ l ∈ range (k+1), ghostTerm Q x l b := by
  split_ifs with hx
  · obtain ⟨P,_,hP⟩ := exists_mem_eq_sup' univ_nonempty (forcedErr Q b)
    unfold softErr at hx
    rw [hP, forcedErr, lt_sub_iff_add_lt] at hx
    have hm : P.card ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ P))
    refine le_trans ?_ (single_le_sum (f := fun l => ghostTerm Q x l b) (fun l _ => term_nn Q x l b) hm)
    unfold ghostTerm
    rw [le_inv_mul_iff₀ (pow_pos ghost_pos _), mul_one, ← ghost_cover P]
    apply bitsExpectation_mono _ (fun _ => ghost_pos.le) (fun _ => ghost_le)
    intro S _
    by_cases hS : P ⊆ S
    · have h := lt_of_lt_of_le hx (inf'_le _ (mem_univ S))
      rw [union_eq_right.mpr hS] at h
      rw [if_pos hS, if_pos h]
    · rw [if_neg hS]; split <;> norm_num
  · exact sum_nonneg (fun l _ => term_nn Q x l b)

private theorem ratio_le : (ghostRate : ℝ)⁻¹ * Real.exp (-((5 / 2) * (d : ℝ))) ≤ 255/256 := by
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ (5 / 2) * (d : ℝ) / 256 + 1 by norm_num [d])
    (Real.add_one_le_exp _) 256
  rw [← Real.exp_nat_mul, show (↑(256 : ℕ) : ℝ) * ((5 / 2) * (d : ℝ) / 256) = (5 / 2) * (d : ℝ) by norm_num; ring] at hp
  rw [Real.exp_neg, inv_mul_le_iff₀ ghost_pos, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by have := ghost_pos; positivity))
  norm_num [ghostRate, tau, t, d]

private theorem sum_ratio_le (n : ℕ) :
    (∑ l ∈ range n, ((ghostRate : ℝ)⁻¹ * Real.exp (-((5 / 2) * (d : ℝ)))) ^ l) ≤ Real.exp 8 := by
  let r := (ghostRate : ℝ)⁻¹ * Real.exp (-((5 / 2) * (d : ℝ)))
  have hr : 0 ≤ r := mul_nonneg (by exact inv_nonneg.mpr ghost_pos.le) (Real.exp_pos _).le
  have hs (m : ℕ) : (∑ l ∈ range m, r ^ l) ≤ 256 * (1 - r ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left (show r ≤ 255/256 from ratio_le) (pow_nonneg hr m)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 8
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact (hs n).trans (by linarith only [he, pow_nonneg hr n])

private theorem avg_sum {α : Type*} [Fintype α] (V : Finset ℕ) (f : ℕ → α → ℝ) :
    uniformAverage (fun b => ∑ l ∈ V, f l b) = ∑ l ∈ V, uniformAverage (f l) := by
  unfold uniformAverage
  rw [sum_comm, sum_div]

theorem soft_mean (Y : Finset (Fin k))
    (htail : ∀ x : ℝ, 0 ≤ x →
      (∫ b, if x < chenMultiplicityExcess Q
        (chenFocalRoleEvent (recordDCLayoutEquiv k (recordSeedEquiv k b)).1)
          then (1 : ℝ) else 0 ∂recordFairSeedMeasure k) ≤
        Real.exp (-(d : ℝ) * x + (alpha : ℝ) * k + (bY : ℝ) * Y.card)) :
    uniformAverage (softErr Q) ≤ ((alpha : ℝ) * k + (bY : ℝ) * Y.card + 9) / (d : ℝ) := by
  let A := (alpha : ℝ) * k + (bY : ℝ) * Y.card
  rw [uniformAverage_dc_eq_recordFairSeed, show A + 9 = A + 8 + 1 by ring]
  apply integral_le_of_exponential_indicator_tail Integrable.of_finite (measurable_of_countable _)
    (by norm_num [d]) (by
      have hu : 0 ≤ (alpha : ℝ) := by norm_num [alpha, u]
      have hbY : 0 ≤ (bY : ℝ) := by norm_num [bY, cub, u, w, v, rho, p, t]
      unfold A; positivity)
  intro x hx
  rw [← uniformAverage_dc_eq_recordFairSeed (fun b => if x < softErr Q b then (1:ℝ) else 0)]
  refine (uniformAverage_mono (soft_ind Q x)).trans ?_
  rw [avg_sum (range (k+1)) (ghostTerm Q x), ← add_assoc, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_ratio_le (k+1)) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  unfold ghostTerm
  rw [uniformAverage_mul_left, ghost_average (k := k) (fun event =>
    if x + (5 / 2) * l < chenMultiplicityExcess Q event then (1:ℝ) else 0), uniformAverage_dc_eq_recordFairSeed]
  refine (mul_le_mul_of_nonneg_left (htail (x + (5 / 2) * l) (by positivity))
    (inv_nonneg.mpr (pow_nonneg ghost_pos.le _))).trans ?_
  rw [mul_pow, inv_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
  apply le_of_eq
  congr 2
  unfold A
  ring

end
end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
