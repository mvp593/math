import ArchivedSieveSources
import SplittingBridge

/-- The exact primitive-root target with no explicit source assumptions. -/
theorem archived_sources_prove_target : PrimitiveRootPrimes.Target :=
  PrimitiveRootPrimes.target_of_archived_sources archived_accepted_sieve_sources

#print axioms archived_sources_prove_target
