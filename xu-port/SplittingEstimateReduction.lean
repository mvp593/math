import CandidateBridge

namespace PrimitiveRootPrimes

/-- The candidate exponent can be chosen below any fixed positive splitting
width. This reduction does not use the Xu splitting proof. -/
theorem target_of_archived_sources_and_splitting (sources : Artin.AcceptedSieveSources)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hsplit : ∀ b : ℤ, 1 < |b| → ∀ ε : ℝ, ε ≤ 1 → SingleFieldEstimate b ε δ) :
    Target := by
  apply target_of_estimates
  intro b hb hs
  obtain ⟨ε₀, hε₀, hcand⟩ := candidate_family_of_archived_sources sources hb hs
  let ε : ℝ := min (ε₀ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεle : ε ≤ ε₀ / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := min_le_right _ _
  have hεhalf : 2 * ε < 1 := by linarith
  have hεδ' : ε < δ := by linarith
  exact ⟨ε, δ, hε, hεhalf, hεδ',
    hcand ε hε (by linarith),
    hsplit b (abs_gt_one_of_admissible b hb hs) ε (by linarith)⟩

#print axioms target_of_archived_sources_and_splitting

end PrimitiveRootPrimes
