import ArchivedSieveSources
import SplittingEstimateReduction
import ArtinPrimitiveRoots.Splitting.FieldBoundsOfHecke
import ArtinPrimitiveRoots.Splitting.ElementaryCountFromFieldBounds

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.HeckeBoundary

/-- The archived sieve sources and the Kummer descent reduce `Target` to the
zero-free strip for every Hecke continuation in the A2 endpoint. -/
theorem target_of_every_hecke_continuation_zero_free (h : EveryContinuationZeroFree) : Target := by
  refine target_of_archived_sources_and_splitting archived_accepted_sieve_sources
    (δ := δ₀) (by norm_num [δ₀]) (by norm_num [δ₀]) ?_
  intro b hb ε hε
  exact singleFieldEstimate_of_ncard_le_x hε <|
    ArtinPrimitiveRoots.prop_splitting_le_x_of_field_bounds b hb δ₀ (by norm_num [δ₀])
      (by norm_num [δ₀]) (ArtinPrimitiveRoots.Splitting.spl_field_bounds_of_hecke_zero_free
        (hecke_zero_free_of_every_continuation h) b hb)

#print axioms target_of_every_hecke_continuation_zero_free

end PrimitiveRootPrimes
