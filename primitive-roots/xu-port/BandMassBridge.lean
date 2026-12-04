import Artin.ManuscriptSemiprime
import ArtinPrimitiveRoots.TypeII.Marked
import MarkedDefinitionsBridge

open Filter

namespace PrimitiveRootPrimes

private theorem band_mass_eventually {K : ℕ} (b : Artin.MarkedSource.Bands K) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin K,
      Real.log 2 / 2 ≤ b.mass x i ∧ b.mass x i ≤ 2 * Real.log 2 := by
  rw [Filter.eventually_all]
  intro i
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X, _, h⟩ := ArtinPrimitiveRoots.TypeII.band_mass (b.exponent i)
    (by linarith [b.lower i]) (by linarith [b.upper i]) (Real.log 2 / 2) (by positivity)
  filter_upwards [eventually_ge_atTop X] with x hx
  have habs := abs_le.mp (h x hx).1
  rw [archived_mass_eq]
  constructor <;> linarith [habs.1, habs.2]

theorem classicalBandMass : Artin.MarkedSource.ClassicalBandMass := by
  intro K b
  exact (band_mass_eventually b).mono fun _ h i => (h i).1

theorem classicalBandUpperMass : Artin.ManuscriptSemiprime.ClassicalBandUpperMass := by
  intro K b
  exact (band_mass_eventually b).mono fun _ h i => (h i).2

#print axioms classicalBandMass
#print axioms classicalBandUpperMass

end PrimitiveRootPrimes
