import Artin.BuchstabParameters
import Artin.BuchstabMR
import ArtinPrimitiveRoots.Sieve.RoughDensity
import ArtinPrimitiveRoots.TypeII.Rough

open MeasureTheory

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Sieve

private theorem measurableSimplex (n : ℕ) (γ w : ℝ) : MeasurableSet
    {t : Fin n → ℝ | (∀ i, γ ≤ t i) ∧ (∑ i, t i) ≤ w - γ} := by
  have h₁ : MeasurableSet (⋂ i : Fin n, {t : Fin n → ℝ | γ ≤ t i}) :=
    MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h₂ : MeasurableSet {t : Fin n → ℝ | (∑ i, t i) ≤ w - γ} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  convert h₁.inter h₂ using 1
  ext t
  simp

theorem archived_densityTerm_eq (γ w : ℝ) (j : ℕ) :
    Artin.MarkedSource.densityTerm γ w j = roughDensityTerm γ w j := by
  obtain _ | _ | j := j
  · simp [Artin.MarkedSource.densityTerm, roughDensityTerm]
  · simp [Artin.MarkedSource.densityTerm, roughDensityTerm]
  · simp only [Artin.MarkedSource.densityTerm, roughDensityTerm, Nat.succ_ne_zero,
      Nat.succ.injEq, ite_false, one_div]
    erw [integral_indicator (measurableSimplex (j + 1) γ w)]
    congr 1

theorem archived_density_eq (γ w : ℝ) : Artin.MarkedSource.density γ w = roughDensity γ w := by
  simp only [Artin.MarkedSource.density, roughDensity, archived_densityTerm_eq]

theorem classicalDensityContinuity : Artin.BuchstabMR.ClassicalDensityContinuity := by
  intro γ hγ
  have hmap : ContinuousOn (fun s : ℝ => (γ, s)) (Set.Ioi γ) :=
    continuousOn_const.prodMk continuousOn_id
  have h := ContinuousOn.comp ArtinPrimitiveRoots.TypeII.Rough.density_regularity.1 hmap
      (by intro s hs; exact ⟨hγ, hs⟩)
  convert h using 1
  funext s
  exact archived_density_eq γ s

theorem classicalBuchstabRapid : Artin.BuchstabParameters.ClassicalBuchstabRapid := by
  obtain ⟨b₀, hb₀, C, hC, h⟩ := lem_density.2
  exact ⟨C, 1/20, b₀, hC, by norm_num, hb₀, fun b hb hb' => by
    rw [archived_density_eq]
    exact h b hb hb'⟩

theorem archived_density_nonnegative {γ s : ℝ} (hγ : 0 < γ) (hs : γ ≤ s) :
    0 ≤ Artin.MarkedSource.density γ s := by
  apply tsum_nonneg
  intro j
  obtain _ | _ | j := j
  · simp [Artin.MarkedSource.densityTerm]
  · exact inv_nonneg.mpr (hγ.le.trans hs)
  · rw [Artin.MarkedSource.densityTerm]
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurableSimplex (j + 1) γ s)] with t ht
    exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.2]))
      (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hγ.le.trans (ht.1 i)))

#print axioms archived_density_eq
#print axioms classicalDensityContinuity
#print axioms classicalBuchstabRapid
#print axioms archived_density_nonnegative

end PrimitiveRootPrimes
