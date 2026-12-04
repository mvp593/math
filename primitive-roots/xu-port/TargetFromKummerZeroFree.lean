import ArchivedSieveSources
import SplittingEstimateReduction
import ArtinPrimitiveRoots.Splitting.FieldBoundsFromZeroFree
import ArtinPrimitiveRoots.Splitting.ElementaryCountFromFieldBounds

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Splitting
open ArtinPrimitiveRoots.Ext.SplittingInputs

/-- With the archived sieve sources, only a uniform Kummer zero-free region is needed. -/
theorem target_of_kummer_zero_free (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hzero : ∀ (a : ℤ), 1 < |a| → ∀ (q : ℕ) [NeZero q], q.Prime → 5 ≤ q →
      ∀ s : ℂ, 1 - δ < s.re → s ≠ 1 →
        meromorphicOrderAt (dedekindZetaSharp (kummerField a q)) s ≤ 0) : Target := by
  refine target_of_archived_sources_and_splitting archived_accepted_sieve_sources hδ
    (hδ'.trans (by norm_num)) ?_
  intro a ha ε hε
  exact singleFieldEstimate_of_ncard_le_x hε <|
    ArtinPrimitiveRoots.prop_splitting_le_x_of_field_bounds a ha δ hδ hδ'
      (field_bounds_of_kummer_zero_free a ha δ (hzero a ha))

#print axioms target_of_kummer_zero_free

end PrimitiveRootPrimes
