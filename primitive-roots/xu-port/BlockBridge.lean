import Artin.BuchstabSieve
import ArtinPrimitiveRoots.Sieve.Block

namespace Artin.BuchstabSieve

/-- The two manuscript block-sieve estimates are Xu's finite block theorem. -/
theorem sourceLemma11_1 : SourceLemma11_1 := by
  intro η C₀ hη
  obtain ⟨C, hC, H₀, h⟩ := ArtinPrimitiveRoots.Sieve.lem_block η C₀ hη
  refine ⟨C, hC, H₀, ?_⟩
  intro A P w bad g X z hw hX hz hP hg
  simpa only [siftedMass, localProduct, blockRemainder, remainderSubsets, intersectionMass]
    using h ℕ A w hw z hz P hP bad X g hX hg.1 hg.2

#print axioms sourceLemma11_1

end Artin.BuchstabSieve
