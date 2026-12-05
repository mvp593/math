import Submission.GiraudinConfiguration
import Submission.GiraudinCardinality
import Submission.Interpolation

namespace Heilbronn.Giraudin

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

open Heilbronn.Interpolation OAI.Problem355 BigOSpeedrun.HeilbronnTriangle

/-- The exact Giraudin construction, cardinality estimates, and interpolation
prove the leaderboard target without auxiliary assumptions. -/
theorem giraudin_bound :
    Bound ((1 : ℚ) / 177022) := by
  have hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2) := by
    have hn := slabCountConstant_nonneg
    positivity
  obtain ⟨Rc, hconfig⟩ := exists_giraudin_configuration_for_large_prime hC
  let R := max 5 Rc
  have hα : 0 < giraudinAlpha := by norm_num [giraudinAlpha]
  have hpc : (0 : ℝ) < giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have ha : 0 < (giraudinPrimeConstant : ℝ)^59000 / 2 := by positivity
  have hb : 0 < Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^118000) := by
    apply Real.sqrt_pos.2
    positivity
  apply bound_of_giraudin_prime_configurations R
    ((giraudinPrimeConstant : ℝ)^59000 / 2)
    (Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^118000)) ha hb
  intro r hr hprime
  have hrc : Rc ≤ r := le_trans (Nat.le_max_right 5 Rc) hr
  obtain ⟨b, q, hbprime, hqprime, hbl, hbu, hqlo, hqhi,
      P, hcard, hsquare, harea⟩ := hconfig r hrc hprime
  have hsize := sampleCount_fixed_factor_bounds (by omega) (by omega)
    hbl hbu (Nat.le_of_lt hqlo) hqhi
    (realSampleSize_ge_two (by omega) (by omega) hbl hbu
      (Nat.le_of_lt hqlo) hqhi)
  refine ⟨P, ?_, ?_, hsquare, ?_⟩
  · simpa [hcard] using hsize.1
  · simpa [hcard] using hsize.2
  · simpa [hcard] using harea

#print axioms giraudin_bound

end Heilbronn.Giraudin
