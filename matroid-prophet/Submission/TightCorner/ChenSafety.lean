/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Probability.MatroidProphet.SafeSamples

/-! The valid-birth part of Chen §3. The sharp half bound on squared hazards is
intentionally an explicit input; the upstream dyadic hazard bound is not a substitute. -/

namespace TightCorner

open OAI.MatroidProphet Finset

attribute [local instance] Classical.propDecidable

/-- If the expected squared hazards have mass at least a half, discarding the two
activation endpoints costs nothing for a nonloop outside the activation flat. -/
theorem half_le_safeEndpointCount_of_square_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (h : ℕ) (e : α) (he : e ∉ M.closure ∅)
    (heQ : e ∉ densityExpansion M hE κ (D h) (M.closure ∅))
    (hhalf : (1 : ℝ) / 2 ≤ ∑ i ∈ range (pathHorizon h + 1),
      bitsExpectation q univ (pathExitSquare M hE κ D G q e h i)) :
    (1 : ℝ) / 2 ≤ bitsExpectation q univ (fun C =>
      bitsExpectation q univ (safeEndpointCount M hE κ D G h e C)) := by
  let H := pathHorizon h
  let f := fun i => bitsExpectation q univ (pathExitSquare M hE κ D G q e h i)
  let g : ℕ → ℝ := fun i => bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
    if safeBirthEvent M hE κ D G h e (-(i:ℤ)) C T then 1 else 0))
  have hH : 1 ≤ H := pathHorizon_pos h
  have htime : activation h = -(H:ℤ) := by have ht := activation_add_horizon h; omega
  have hvalid : ∀ i ∈ range (H-1), f i ≤ g i := by
    intro i hi
    exact safeBirth_probability M hE κ D G hG q hq0 hq1 h e he i (by
      have hi' := mem_range.mp hi
      rw [htime]
      omega)
  have hgap : f (H-1) ≤ 0 := by
    have hb := pathExitSquare_le_birth_probability M hE κ D G hG q hq0 hq1 h e he (H-1)
    have ht : -((H-1:ℕ):ℤ) = activation h + 1 := by omega
    rw [ht] at hb
    simpa only [nominalBirth_not_activation_succ, ite_false, bitsExpectation_const] using hb
  have hbase : f H ≤ 0 := by
    have hb := pathExitSquare_le_birth_probability M hE κ D G hG q hq0 hq1 h e he H
    have hz : bitsExpectation q univ (fun C =>
        if nominalBirth M hE κ D (fun i => (C : Set α) ∩ (G i : Set α)) h e = -(H:ℤ)
          then 1 else 0) = 0 := by
      rw [← htime]
      simp only [nominalBirth_baseline_iff M hE κ D _ h e he, heQ, ite_false,
        bitsExpectation_const]
    exact hb.trans_eq hz
  have hsplit : (∑ i ∈ range (H+1), f i) = (∑ i ∈ range (H-1), f i) + f (H-1) + f H := by
    have hn : H+1 = (H-1+1)+1 := by omega
    rw [hn, sum_range_succ, sum_range_succ, Nat.sub_add_cancel hH]
  change (1 : ℝ) / 2 ≤ ∑ i ∈ range (H+1), f i at hhalf
  rw [hsplit] at hhalf
  have hfg := sum_le_sum (fun i hi => hvalid i hi)
  have heq : bitsExpectation q univ (fun C => bitsExpectation q univ
        (safeEndpointCount M hE κ D G h e C)) = ∑ i ∈ range (H-1), g i := by
    change bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ i ∈ range (H-1), if safeBirthEvent M hE κ D G h e (-(i:ℤ)) C T then 1 else 0)) = _
    simp_rw [bitsExpectation_sum]
    rfl
  rw [heq]
  linarith

/-- Telescoping the expected alive squared-hazard potential, written at a fixed
horizon. `step` is supplied by the conditional quadratic transaction bound and the
comparison of the next hazard with the depleted experiment; `exitMass` is one exit. -/
theorem half_le_squaredHazardSum (N : ℕ) (P first second : ℕ → ℝ)
    (step : ∀ i ∈ range N, first i - 2 * second i ≤ P (i + 1) - P i)
    (end_zero : P N = 0) (start_nonneg : 0 ≤ P 0)
    (exitMass : ∑ i ∈ range N, first i = 1) :
    (1 : ℝ) / 2 ≤ ∑ i ∈ range N, second i := by
  have htel (k : ℕ) : (∑ i ∈ range k, (P (i + 1) - P i)) = P k - P 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have hs := sum_le_sum step
  rw [htel, sum_sub_distrib, ← mul_sum, exitMass, end_zero] at hs
  linarith

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
