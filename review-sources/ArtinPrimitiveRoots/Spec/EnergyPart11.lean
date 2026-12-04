import ArtinPrimitiveRoots.Spec.EnergyPart10

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_cutoffEta_nonneg (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ energyAux_t2_cutoffEta δ hδ t := by
  dsimp [energyAux_t2_cutoffEta]
  linarith [(energyAux_t2_cutoffBump δ hδ).le_one (x := t)]

theorem energyAux_t2_cutoffEta_zero (δ : ℝ) (hδ : 0 < δ) {t : ℝ}
    (ht : t ∈ Metric.closedBall 0 (δ / 3)) : energyAux_t2_cutoffEta δ hδ t = 0 := by
  simp [energyAux_t2_cutoffEta, (energyAux_t2_cutoffBump δ hδ).one_of_mem_closedBall ht]

theorem energyAux_t2_cutoffEta_one (δ : ℝ) (hδ : 0 < δ) {t : ℝ}
    (ht : δ / 2 ≤ t) : energyAux_t2_cutoffEta δ hδ t = 1 := by
  let b := energyAux_t2_cutoffBump δ hδ
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hdist : b.rOut ≤ dist t 0 := by
    change δ / 2 ≤ dist t 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact ht
  rw [energyAux_t2_cutoffEta, b.zero_of_le_dist hdist]
  simp

def energyAux_t2_cutoffRecip (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  fun t => if 0 < t then energyAux_t2_cutoffEta δ hδ t / t else 0

theorem energyAux_t2_cutoffRecip_smooth (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (energyAux_t2_cutoffRecip δ hδ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < δ / 3
  · have hev : (energyAux_t2_cutoffRecip δ hδ) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      by_cases hspos : 0 < s
      · have hsball : s ∈ Metric.closedBall (0 : ℝ) (δ / 3) := by
          change dist s 0 ≤ δ / 3
          rw [Real.dist_eq, sub_zero, abs_of_pos hspos]
          exact hs.le
        simp [energyAux_t2_cutoffRecip, hspos, energyAux_t2_cutoffEta_zero δ hδ hsball]
      · simp [energyAux_t2_cutoffRecip, hspos]
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hev
  · have htpos : 0 < t := by
      have hδ3 : 0 < δ / 3 := by positivity
      exact lt_of_lt_of_le hδ3 (le_of_not_gt ht)
    have hquot : ContDiffAt ℝ ∞ (fun s : ℝ => energyAux_t2_cutoffEta δ hδ s / s) t :=
      (energyAux_t2_cutoffEta_smooth δ hδ).contDiffAt.div contDiff_id.contDiffAt htpos.ne'
    have hev : (energyAux_t2_cutoffRecip δ hδ) =ᶠ[nhds t]
        fun s => energyAux_t2_cutoffEta δ hδ s / s := by
      filter_upwards [isOpen_Ioi.mem_nhds htpos] with s hs
      change 0 < s at hs
      change (if 0 < s then energyAux_t2_cutoffEta δ hδ s / s else 0) =
        energyAux_t2_cutoffEta δ hδ s / s
      rw [if_pos hs]
    exact hquot.congr_of_eventuallyEq hev

theorem energyAux_t2_cutoffRecip_nonneg (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ energyAux_t2_cutoffRecip δ hδ t := by
  by_cases ht : 0 < t
  · simp [energyAux_t2_cutoffRecip, ht, div_nonneg (energyAux_t2_cutoffEta_nonneg δ hδ t) ht.le]
  · simp [energyAux_t2_cutoffRecip, ht]

theorem energyAux_t2_cutoffRecip_eq_inv (δ : ℝ) (hδ : 0 < δ) {t : ℝ}
    (ht : δ / 2 < t) : energyAux_t2_cutoffRecip δ hδ t = t⁻¹ := by
  have htpos : 0 < t := lt_trans (by positivity) ht
  rw [energyAux_t2_cutoffRecip, if_pos htpos, energyAux_t2_cutoffEta_one δ hδ ht.le]
  simp


theorem energyAux_t2_partition_of_compact (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (K : Set (X F)) (hK : IsCompact K) :
    ∃ ψ : X F → ℝ,
      IsSmoothRealX F ψ ∧ HasCompactSupportX F (fun z => (ψ z : ℂ)) ∧
      (∀ z, 0 ≤ ψ z) ∧
      (∀ z, ∃ U : Set (X F), IsOpen U ∧ z ∈ U ∧
        {γ : Γ | ∃ x ∈ U, ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0}.Finite) ∧
      (∃ U : Set (X F), IsOpen U ∧ orbitSaturation F Γ K ⊆ U ∧
        ∀ z ∈ U, ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1) := by
  classical
  obtain ⟨ψ₀, hψ₀smooth, hψ₀compact, hψ₀nonneg, U₀, hU₀, hKU₀, hψ₀pos⟩ :=
    energyAux_t2_compact_bump (F := F) K hK
  let P : X F → ℝ := energyAux_t2_periodize Γ ψ₀
  have hPsmooth : IsSmoothRealX F P := by
    simpa [P] using energyAux_t2_periodize_smooth Γ ψ₀ hψ₀smooth hψ₀compact
  have hPcont : Continuous P := by
    simpa [P] using energyAux_t2_periodize_continuous Γ ψ₀ hψ₀smooth hψ₀compact
  have hPnonneg : ∀ z, 0 ≤ P z := by
    intro z
    exact energyAux_t2_periodize_nonneg Γ ψ₀ hψ₀compact hψ₀nonneg z
  have hPpos : ∀ z ∈ K, 0 < P z := by
    intro z hz
    exact energyAux_t2_periodize_pos Γ ψ₀ hψ₀compact hψ₀nonneg (hψ₀pos z (hKU₀ hz))
  obtain ⟨δ, hδ, hδle⟩ :=
    hK.exists_forall_le' hPcont.continuousOn hPpos
  let ψ : X F → ℝ := fun z => ψ₀ z * energyAux_t2_cutoffRecip δ hδ (P z)
  have hPcoord : ContDiffOn ℝ ∞ (fun p : Coord F => P (ptX F p)) (posSet F) := by
    unfold IsSmoothRealX at hPsmooth
    simpa [P] using hPsmooth
  have hρcoord : ContDiffOn ℝ ∞
      (fun p : Coord F => energyAux_t2_cutoffRecip δ hδ (P (ptX F p))) (posSet F) :=
    (energyAux_t2_cutoffRecip_smooth δ hδ).comp_contDiffOn hPcoord
  have hψsmooth : IsSmoothRealX F ψ := by
    unfold IsSmoothRealX
    change ContDiffOn ℝ ∞
      (fun p : Coord F => ψ₀ (ptX F p) * energyAux_t2_cutoffRecip δ hδ (P (ptX F p)))
      (posSet F)
    exact hψ₀smooth.mul hρcoord
  have hψnonneg : ∀ z, 0 ≤ ψ z := by
    intro z
    exact mul_nonneg (hψ₀nonneg z) (energyAux_t2_cutoffRecip_nonneg δ hδ (P z))
  obtain ⟨K₀, hK₀, hψ₀support⟩ := hψ₀compact
  have hψ₀compact' : HasCompactSupportX F (fun z => (ψ₀ z : ℂ)) :=
    ⟨K₀, hK₀, hψ₀support⟩
  have hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)) := by
    refine ⟨K₀, hK₀, ?_⟩
    intro z hz
    apply hψ₀support
    intro hzero
    apply hz
    have hzeroR : ψ₀ z = 0 := Complex.ofReal_eq_zero.mp hzero
    simp [ψ, hzeroR]
  have hlocal := energyAux_t2_translate_locally_finite Γ ψ hψcompact
  let V : Set (X F) := {z | δ / 2 < P z}
  have hVopen : IsOpen V := by
    change IsOpen ((fun z => P z) ⁻¹' Set.Ioi (δ / 2))
    exact isOpen_Ioi.preimage hPcont
  have hVsat : orbitSaturation F Γ K ⊆ V := by
    rintro z ⟨γ, x, hx, rfl⟩
    change δ / 2 < energyAux_t2_periodize Γ ψ₀ ((γ : SL(2,𝓞 F)) • x)
    rw [energyAux_t2_periodize_smul Γ ψ₀ γ x]
    exact (half_lt_self hδ).trans_le (hδle x hx)
  refine ⟨ψ, hψsmooth, hψcompact, hψnonneg, hlocal, ⟨V, hVopen, hVsat, ?_⟩⟩
  intro z hz
  rcases energyAux_t2_periodize_eq_sum Γ ψ₀ hψ₀compact' z with ⟨T, hseedSum, hseedZero⟩
  have hnormalizedZero (γ : Γ) (hγ : γ ∉ T) :
      ψ ((γ : SL(2,𝓞 F)) • z) = 0 := by
    simp [ψ, hseedZero γ hγ]
  have hnormalizedSum : energyAux_t2_periodize Γ ψ z =
      ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z) := by
    rw [energyAux_t2_periodize]
    exact tsum_eq_sum (s := T) hnormalizedZero
  have hfactorSeed :
      (∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z) *
        energyAux_t2_cutoffRecip δ hδ (P ((γ : SL(2,𝓞 F)) • z))) =
        (∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z)) *
          energyAux_t2_cutoffRecip δ hδ (P z) := by
    calc
      (∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z) *
          energyAux_t2_cutoffRecip δ hδ (P ((γ : SL(2,𝓞 F)) • z))) =
        ∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z) * energyAux_t2_cutoffRecip δ hδ (P z) := by
        apply Finset.sum_congr rfl
        intro γ hγ
        rw [show P ((γ : SL(2,𝓞 F)) • z) = P z from by
          change energyAux_t2_periodize Γ ψ₀ ((γ : SL(2,𝓞 F)) • z) = energyAux_t2_periodize Γ ψ₀ z
          exact energyAux_t2_periodize_smul Γ ψ₀ γ z]
      _ = (∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z)) *
            energyAux_t2_cutoffRecip δ hδ (P z) := (Finset.sum_mul _ _ _).symm
  have hfactor :
      (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z)) =
        (∑ γ ∈ T, ψ₀ ((γ : SL(2,𝓞 F)) • z)) *
          energyAux_t2_cutoffRecip δ hδ (P z) := by
    simpa [ψ] using hfactorSeed
  change energyAux_t2_periodize Γ ψ z = 1
  rw [hnormalizedSum, hfactor, ← hseedSum]
  exact energyAux_t2_cutoffRecip_eq_inv δ hδ hz ▸
    mul_inv_cancel₀ (ne_of_gt (lt_trans (by positivity) hz))


end ArtinPrimitiveRoots.A1.Spec
