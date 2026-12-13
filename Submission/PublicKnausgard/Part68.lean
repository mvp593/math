/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69
import Submission.PublicKnausgard.Part16b

noncomputable section
/-- Simple-zero proportion from the extended Titan20 distinct-zero bound:
`2 * (857507306528506/1000000000000000) - 1 = 178753653264253/250000000000000`. -/
def candidateKappa : ℝ := 178753653264253 / 250000000000000
def currentRecordKappa : ℝ := 19 / 27

theorem candidate_strict_improvement : currentRecordKappa < candidateKappa := by
  norm_num [currentRecordKappa, candidateKappa]

private theorem simple_of_distinct (a b ε : ℝ)
    (hd : (857507306528506 / 1000000000000000 - ε / 2) * (Zeta23.Ncount a b : ℝ) ≤ Zeta23.N0star a b) :
    (candidateKappa - ε) * (Zeta23.Ncount a b : ℝ) ≤ Zeta23.Nsimple a b := by
  unfold candidateKappa
  linarith [ThirdMoment.two_N0star_le a b]

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ Zeta23.Nsimple T (2 * T) := by
  intro ε hε
  obtain ⟨T₀, h⟩ := (Distinct67.record32 _root_.riemannHypothesis).1 (ε / 2) (half_pos hε)
  exact ⟨T₀, fun T hT => simple_of_distinct T (2 * T) ε (h T hT)⟩

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ Zeta23.Nsimple 0 T := by
  intro ε hε
  obtain ⟨T₀, h⟩ := (Distinct67.record32 _root_.riemannHypothesis).2 (ε / 2) (half_pos hε)
  exact ⟨T₀, fun T hT => simple_of_distinct 0 T ε (h T hT)⟩
end
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
