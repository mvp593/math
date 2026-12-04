import ArtinPrimitiveRoots.Sieve.RoughDensity

open MeasureTheory

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Sieve

/-- The diagonal Buchstab integrand is integrable: on this compact interval
its defining series has a uniform finite cutoff, and each simplex term is
integrable by the chart representation. -/
theorem roughDensityDiagonalIntervalIntegrable {b : ℝ} (hb : 0 < b)
    (hbhalf : b < 1 / 2) :
    IntervalIntegrable (fun t : ℝ => roughDensity t (1 - t) / t)
      volume b (1 / 2) := by
  obtain ⟨N, hN, hcut, _hfinite⟩ := b_density_sol.finite_density_sum (γ := b) (w := 1) hb
  have hInt : ∀ j ∈ Finset.range N,
      IntervalIntegrable (fun t : ℝ => roughDensityTerm t (1 - t) j / t)
        volume b (1 / 2) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp [roughDensityTerm]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact b_density_sol.intervalIntegrable_roughDensityTerm_div hb (by linarith)
  have hsumInt : IntervalIntegrable
      (fun t : ℝ => ∑ j ∈ Finset.range N,
        roughDensityTerm t (1 - t) j / t) volume b (1 / 2) := by
    convert IntervalIntegrable.sum (Finset.range N) hInt using 1
    ext t
    simp
  have hpoint : ∀ t ∈ Set.Ioc b (1 / 2),
      roughDensity t (1 - t) / t =
        ∑ j ∈ Finset.range N, roughDensityTerm t (1 - t) j / t := by
    intro t ht
    have hγ : 0 < t := lt_of_lt_of_le hb ht.1.le
    have hmono : (N : ℝ) * b ≤ (N : ℝ) * t :=
      mul_le_mul_of_nonneg_left ht.1.le (by positivity)
    have hcutT : 1 - t < (N : ℝ) * t := by
      have hcut' : 1 < (N : ℝ) * b := by simpa using hcut
      linarith
    rw [b_density_sol.roughDensity_eq_sum_range_of_lt_mul hγ hN hcutT, Finset.sum_div]
  have hEq : (fun t : ℝ => roughDensity t (1 - t) / t) =ᵐ[
      volume.restrict (Set.Ioc b (1 / 2))]
      (fun t => ∑ j ∈ Finset.range N,
        roughDensityTerm t (1 - t) j / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hpoint t ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : b ≤ (1 / 2 : ℝ))]
  exact hsumInt.1.congr hEq.symm

end PrimitiveRootPrimes
