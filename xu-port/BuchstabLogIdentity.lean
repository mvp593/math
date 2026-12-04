import Artin.BuchstabPartition
import DensityPathContinuity
import DensityIntervalIntegrable
import RoughDensityBridge

open MeasureTheory

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Sieve

private theorem exp_image_log_interval {b : ℝ} (hb : 0 < b)
    (hbhalf : b < 1 / 2) :
    Real.exp '' Set.uIcc (Real.log b) (Real.log (1 / 2)) = Set.Icc b (1 / 2) := by
  rw [Set.uIcc_of_le (Real.log_le_log hb (by linarith))]
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_Icc]
    constructor
    · rw [← Real.exp_log hb]
      exact Real.exp_le_exp.mpr hu.1
    · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      exact Real.exp_le_exp.mpr hu.2
  · intro ht
    refine ⟨Real.log t, ?_, Real.exp_log (lt_of_lt_of_le hb ht.1)⟩
    rw [Set.mem_Icc]
    constructor
    · exact Real.log_le_log hb ht.1
    · exact Real.log_le_log (lt_of_lt_of_le hb ht.1) ht.2

theorem classicalBuchstabIntegralIdentity :
    ∀ b : ℝ, 0 < b → b < 1 / 2 →
      (∫ u in Real.log b..Real.log (1 / 2),
        Artin.BuchstabPartition.logKernel (u, u)) =
        Artin.MarkedSource.density b 1 - 1 := by
  intro b hb hbhalf
  let a := Real.log b
  let c := Real.log (1 / 2)
  let f : ℝ → ℝ := Real.exp
  let g : ℝ → ℝ := fun t => roughDensity t (1 - t) / t
  have hac : a ≤ c := Real.log_le_log hb (by linarith)
  have hImage : f '' Set.uIcc a c = Set.Icc b (1 / 2) := by
    simpa [a, c, f] using exp_image_log_interval hb hbhalf
  have hf : ContinuousOn f (Set.uIcc a c) := by
    simpa [f] using Real.continuousOn_exp (s := Set.uIcc a c)
  have hderiv : ∀ u ∈ Set.Ioo (min a c) (max a c),
      HasDerivWithinAt f (Real.exp u) (Set.Ioi u) u := by
    intro u hu
    simpa [f, min_eq_left hac, max_eq_right hac] using
      (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hOuter : ContinuousOn g (Set.Icc b (1 / 2)) := by
    simpa [g] using roughDensityDiagonalContinuous hb hbhalf
  have hgcont : ContinuousOn g (f '' Set.Ioo (min a c) (max a c)) := by
    apply hOuter.mono
    rintro t ⟨u, hu, rfl⟩
    have hu' : a < u ∧ u < c := by
      simpa [min_eq_left hac, max_eq_right hac] using hu
    rw [Set.mem_Icc]
    constructor
    · rw [← Real.exp_log hb]
      exact Real.exp_le_exp.mpr (le_of_lt hu'.1)
    · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      exact Real.exp_le_exp.mpr (le_of_lt hu'.2)
  have hg1 : IntegrableOn g (f '' Set.uIcc a c) volume := by
    rw [hImage]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hac])).mp
      (roughDensityDiagonalIntervalIntegrable hb hbhalf)
  have hcomp : ContinuousOn (fun u => (g ∘ f) u * Real.exp u)
      (Set.uIcc a c) := by
    have hf' : ContinuousOn f (Set.uIcc a c) := hf
    have hmap : Set.MapsTo f (Set.uIcc a c) (Set.Icc b (1 / 2)) := by
      rw [← hImage]
      intro u hu
      exact ⟨u, hu, rfl⟩
    have hgcomp : ContinuousOn (g ∘ f) (Set.uIcc a c) :=
      hOuter.comp hf' hmap
    change ContinuousOn (fun u => g (Real.exp u) * Real.exp u) (Set.uIcc a c)
    exact hgcomp.mul Real.continuousOn_exp
  have hg2 : IntegrableOn (fun u => (g ∘ f) u * Real.exp u)
      (Set.uIcc a c) volume := by
    rw [Set.uIcc_of_le hac]
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by
      simpa [Set.uIcc_of_le hac] using hcomp)
  have hsub := intervalIntegral.integral_comp_mul_deriv''' hf hderiv hgcont hg1 hg2
  have hleft : (∫ u in a..c, (g ∘ f) u * Real.exp u) =
      ∫ u in a..c, Artin.BuchstabPartition.logKernel (u, u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with u
    simp [a, c, f, g, Artin.BuchstabPartition.logKernel,
      archived_density_eq, Real.exp_ne_zero]
  have hright : (∫ t in b..(1 / 2), g t) =
      roughDensity b 1 - 1 := lem_density.1 b hb hbhalf
  calc
    (∫ u in Real.log b..Real.log (1 / 2),
        Artin.BuchstabPartition.logKernel (u, u)) =
        ∫ u in a..c, Artin.BuchstabPartition.logKernel (u, u) := by rfl
    _ = ∫ u in a..c, (g ∘ f) u * Real.exp u := hleft.symm
    _ = ∫ t in f a..f c, g t := hsub
    _ = ∫ t in b..(1 / 2), g t := by
      have hfa : f a = b := by dsimp [f, a]; exact Real.exp_log hb
      have hfc : f c = (1 / 2 : ℝ) := by
        dsimp [f, c]
        exact Real.exp_log (by norm_num)
      rw [hfa, hfc]
    _ = roughDensity b 1 - 1 := hright
    _ = Artin.MarkedSource.density b 1 - 1 := by rw [← archived_density_eq]

#print axioms classicalBuchstabIntegralIdentity

end PrimitiveRootPrimes
