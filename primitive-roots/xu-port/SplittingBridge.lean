import SplittingEstimateReduction
import ArtinPrimitiveRoots.Splitting

namespace PrimitiveRootPrimes

/-- The widened Xu splitting theorem closes the splitting hypothesis,
leaving only the manuscript's explicitly listed sieve inputs. -/
theorem target_of_archived_sources (sources : Artin.AcceptedSieveSources) : Target := by
  refine target_of_archived_sources_and_splitting sources (δ := 1 / 1000000)
    (by norm_num) (by norm_num) ?_
  intro b hb ε hε
  exact singleFieldEstimate_of_ncard_le_x hε (ArtinPrimitiveRoots.prop_splitting_le_x b hb)

#print axioms target_of_archived_sources

end PrimitiveRootPrimes
