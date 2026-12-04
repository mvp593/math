import Artin.BuchstabPartition
import RoughDensityBridge
import ArtinPrimitiveRoots.TypeII.Rough

open Set

namespace PrimitiveRootPrimes

open ArtinPrimitiveRoots.Sieve

private theorem roughDensity_eq_inv_of_w_lt_two_gamma {γ w : ℝ}
    (hγ : 0 < γ) (hcut : w < 2 * γ) :
    roughDensity γ w = 1 / w := by
  rw [ArtinPrimitiveRoots.Sieve.b_density_sol.roughDensity_eq_sum_range_of_lt_mul
    hγ (by norm_num) hcut]
  simp [roughDensityTerm, Finset.sum_range_succ]

/-- The exact simplex density extends continuously to the entire positive
quadrant. On the strict region this is Xu's joint regularity theorem; wherever
`w ≤ γ`, the finite density sum is locally just its first term `1/w`. -/
theorem roughDensityContinuousOnPositiveQuadrant :
    ContinuousOn (fun p : ℝ × ℝ => roughDensity p.1 p.2)
      {p | 0 < p.1 ∧ 0 < p.2} := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 2 * p.1}
  have hSopen : IsOpen S := by
    change IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ {p | p.1 < p.2})
    exact (isOpen_Ioi.preimage (continuous_fst)).inter
      (isOpen_lt continuous_fst continuous_snd)
  have hTopen : IsOpen T := by
    change IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩
      ({p : ℝ × ℝ | 0 < p.2} ∩ {p | p.2 < 2 * p.1}))
    refine (isOpen_Ioi.preimage continuous_fst).inter ?_
    exact (isOpen_Ioi.preimage continuous_snd).inter
      (isOpen_lt continuous_snd (by fun_prop))
  have hS : ContinuousOn (fun p : ℝ × ℝ => roughDensity p.1 p.2) S := by
    exact ArtinPrimitiveRoots.TypeII.Rough.density_regularity.1.mono
      (by intro p hp; exact hp)
  have hTrecip : ContinuousOn (fun p : ℝ × ℝ => p.2⁻¹) T := by
    apply continuousOn_snd.inv₀
    intro p hp
    have hp' := hp.2.1
    exact ne_of_gt hp'
  have hTeq : Set.EqOn (fun p : ℝ × ℝ => roughDensity p.1 p.2)
      (fun p => p.2⁻¹) T := by
    intro p hp
    change roughDensity p.1 p.2 = p.2⁻¹
    simpa [one_div] using roughDensity_eq_inv_of_w_lt_two_gamma hp.1 hp.2.2
  have hT : ContinuousOn (fun p : ℝ × ℝ => roughDensity p.1 p.2) T :=
    hTrecip.congr hTeq
  have hUnion := hS.union_of_isOpen hT hSopen hTopen
  apply hUnion.mono
  intro p hp
  by_cases hlt : p.1 < p.2
  · exact Or.inl ⟨hp.1, hlt⟩
  · right
    refine ⟨hp.1, hp.2, ?_⟩
    have hle : p.2 ≤ p.1 := le_of_not_gt hlt
    have hp1 : 0 < p.1 := hp.1
    linarith

theorem classicalLogKernelContinuous {b : ℝ} (hb : 0 < b)
    (hbhalf : b < 1 / 2) :
    ContinuousOn Artin.BuchstabPartition.logKernel
      (Set.Icc (Real.log b) (Real.log (1 / 2)) ×ˢ
        Set.Icc (Real.log b) (Real.log (1 / 2))) := by
  let R := Set.Icc (Real.log b) (Real.log (1 / 2)) ×ˢ
    Set.Icc (Real.log b) (Real.log (1 / 2))
  let φ : ℝ × ℝ → ℝ × ℝ := fun z => (Real.exp z.1, 1 - Real.exp z.2)
  have hφ : ContinuousOn φ R := by
    have hleft : Continuous (fun z : ℝ × ℝ => Real.exp z.1) :=
      Real.continuous_exp.comp continuous_fst
    have hright : Continuous (fun z : ℝ × ℝ => Real.exp z.2) :=
      Real.continuous_exp.comp continuous_snd
    exact hleft.continuousOn.prodMk (continuousOn_const.sub hright.continuousOn)
  have hmap : Set.MapsTo φ R {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    intro z hz
    change z.1 ∈ Set.Icc (Real.log b) (Real.log (1 / 2)) ∧
      z.2 ∈ Set.Icc (Real.log b) (Real.log (1 / 2)) at hz
    rcases hz with ⟨hu, hv⟩
    have he1 : 0 < Real.exp z.1 := Real.exp_pos _
    have he2 : Real.exp z.2 ≤ 1 / 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      exact Real.exp_le_exp.mpr hv.2
    exact ⟨he1, by linarith⟩
  have hcomp := roughDensityContinuousOnPositiveQuadrant.comp hφ hmap
  apply hcomp.congr
  intro z hz
  change Artin.MarkedSource.density (Real.exp z.1) (1 - Real.exp z.2) =
    roughDensity (Real.exp z.1) (1 - Real.exp z.2)
  exact archived_density_eq _ _

end PrimitiveRootPrimes
