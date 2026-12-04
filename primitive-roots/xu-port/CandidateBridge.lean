import Artin.ManuscriptTheorem
import PrimitiveRootPrimes

namespace PrimitiveRootPrimes

/-- Exact count correspondence, before applying any analytic estimate. -/
theorem archived_structuredCandidateCount_eq (b : ℤ) (ε Y x : ℝ) :
    Artin.structuredCandidateCount b ε Y x = structuredCandidateCount b ε Y x := by
  classical
  unfold Artin.structuredCandidateCount Artin.filteredCard Artin.ambientPrimes
    structuredCandidateCount Artin.StructuredCandidate
  congr 2
  ext p
  simp only [Finset.mem_filter]

/-- The archived hypothesis gives a uniform range of valid exponents. -/
theorem candidate_family_of_archived_sources (sources : Artin.AcceptedSieveSources)
    {b : ℤ} (hb : b ≠ -1) (hs : ¬ IsSquare b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → CandidateEstimate b ε := by
  obtain ⟨A, Y₀, ε₀, hA, _, hε₀, h⟩ :=
    Artin.candidate_estimate_of_accepted_sources sources b ⟨hs, hb⟩
  refine ⟨ε₀, hε₀, fun ε hε hlt => candidateEstimate_of_structured_count (Y₀ := Y₀) hε hA ?_⟩
  simpa only [archived_structuredCandidateCount_eq] using fun Y hY hY1 => h ε Y hε hlt hY hY1

#print axioms archived_structuredCandidateCount_eq
#print axioms candidate_family_of_archived_sources

end PrimitiveRootPrimes
