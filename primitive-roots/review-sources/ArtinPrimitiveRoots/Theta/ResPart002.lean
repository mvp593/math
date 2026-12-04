import ArtinPrimitiveRoots.Theta.ResPart001

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-RES -/

section Res

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

set_option maxHeartbeats 500000 in
theorem cprod_pole (T0 : Finset (FinPlace F)) :
    ∃ ε > 0, ∃ Ψ : ℂ → ℂ, AnalyticOnNhd ℂ Ψ (Metric.ball (1 / 6 : ℂ) ε) ∧ Ψ (1 / 6) ≠ 0 ∧
      ∀ s ∈ Metric.ball (1 / 6 : ℂ) ε, 1 / 6 < s.re → Ψ s = (s - 1 / 6) * cprod T0 s := by
  classical
  let m := resAux_resModulus T0
  let η : ClassFieldTheory.RayClassGroup m →* ℂˣ := 1
  let L : ℂ → ℂ := ArtinPrimitiveRoots.Hecke.LSeriesRay η
  obtain ⟨G, hGdiff, hGeq, hG1⟩ :=
    ArtinPrimitiveRoots.Hecke.LSeriesRay_trivial_continuation (K := F) m
  have habsc : LSeries.abscissaOfAbsConv (ArtinPrimitiveRoots.Hecke.coeff η) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact ArtinPrimitiveRoots.Hecke.LSeriesSummable_coeff η (s := (y : ℂ)) (by
      simpa using hy)
  have hLanalytic : AnalyticOnNhd ℂ L {z | 1 < z.re} := by
    have hsub : {z : ℂ | 1 < z.re} ⊆
        {z | LSeries.abscissaOfAbsConv (ArtinPrimitiveRoots.Hecke.coeff η) < z.re} := by
      intro z hz
      exact lt_of_le_of_lt habsc (by exact_mod_cast hz)
    simpa [L, ArtinPrimitiveRoots.Hecke.LSeriesRay] using!
      (LSeries_analyticOnNhd (ArtinPrimitiveRoots.Hecke.coeff η)).mono hsub
  have hLnonzero (z : ℂ) (hz : 1 < z.re) : L z ≠ 0 := by
    simpa [L] using
      (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le (η := η) hz).2.1
  have hprodPos : 0 < ∏ v ∈ m.finitePart.support,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro v hv
    have hN : (1 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hi : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hN
    linarith
  have hG1ne : G 1 ≠ 0 := by
    rw [hG1]
    exact_mod_cast (mul_ne_zero (NumberField.dedekindZeta_residue_ne_zero F)
      (ne_of_gt hprodPos))
  have hL2ne : L 2 ≠ 0 := hLnonzero 2 (by norm_num)
  let ε : ℝ := 1 / 12
  have hε : 0 < ε := by norm_num [ε]
  let Ψ : ℂ → ℂ := fun s => ((1 / 6 : ℂ) * G (6 * s)) / L (6 * s + 1)
  have hmap (s : ℂ) (hs : s ∈ Metric.ball (1 / 6 : ℂ) ε) : 1 < (6 * s + 1).re := by
    have hdist : dist s (1 / 6 : ℂ) < ε := Metric.mem_ball.mp hs
    have hreal : |s.re - (1 / 6 : ℝ)| < 1 / 12 := by
      have hle : |s.re - (1 / 6 : ℝ)| ≤ ‖s - (1 / 6 : ℂ)‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - (1 / 6 : ℂ))
      have hnorm : ‖s - (1 / 6 : ℂ)‖ < (1 / 12 : ℝ) := by
        simpa [Complex.dist_eq, ε] using hdist
      exact lt_of_le_of_lt hle hnorm
    have hsre : 1 / 12 < s.re := by
      have := (abs_lt.mp hreal).1
      linarith
    have hre : (6 * s + 1).re = 6 * s.re + 1 := by simp
    rw [hre]
    nlinarith
  have hGanalytic : AnalyticOnNhd ℂ G Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hGdiff
  have hGcomp : AnalyticOnNhd ℂ (fun s : ℂ => G (6 * s))
      (Metric.ball (1 / 6 : ℂ) ε) := by
    have haff : AnalyticOnNhd ℂ (fun s : ℂ => 6 * s) (Metric.ball (1 / 6 : ℂ) ε) := by
      fun_prop
    exact hGanalytic.comp haff (by intro s hs; simp)
  have hLcomp : AnalyticOnNhd ℂ (fun s : ℂ => L (6 * s + 1))
      (Metric.ball (1 / 6 : ℂ) ε) := by
    have haff : AnalyticOnNhd ℂ (fun s : ℂ => 6 * s + 1)
        (Metric.ball (1 / 6 : ℂ) ε) := by fun_prop
    exact hLanalytic.comp haff hmap
  have hconst : AnalyticOnNhd ℂ (fun _ : ℂ => (1 / 6 : ℂ))
      (Metric.ball (1 / 6 : ℂ) ε) := by fun_prop
  have hnum : AnalyticOnNhd ℂ (fun s : ℂ => (1 / 6 : ℂ) * G (6 * s))
      (Metric.ball (1 / 6 : ℂ) ε) := hconst.mul hGcomp
  have hΨ : AnalyticOnNhd ℂ Ψ (Metric.ball (1 / 6 : ℂ) ε) := by
    have hden : ∀ s ∈ Metric.ball (1 / 6 : ℂ) ε, L (6 * s + 1) ≠ 0 := by
      intro s hs
      exact hLnonzero (6 * s + 1) (hmap s hs)
    simpa [Ψ] using hnum.div hLcomp hden
  have hΨ0 : Ψ (1 / 6) ≠ 0 := by
    dsimp [Ψ]
    convert div_ne_zero
      (mul_ne_zero (show (1 / 6 : ℂ) ≠ 0 by norm_num) hG1ne) hL2ne using 1 <;> norm_num
  refine ⟨ε, hε, Ψ, hΨ, hΨ0, ?_⟩
  intro s hsball hs
  have hu : 1 < (6 * s).re := by
    have hre : (6 * s).re = 6 * s.re := by simp
    rw [hre]
    nlinarith
  have hu1 : 1 < (6 * s + 1).re := by
    have hre : (6 * s + 1).re = (6 * s).re + 1 := by simp
    rw [hre]
    linarith
  have hG := hGeq (6 * s) hu
  have hpart0 : L (6 * s) = zetaT0 T0 (6 * s) := by
    simpa [L, η, m] using resAux_resLSeries_eq_zetaT0 T0 (6 * s) hu
  have hpart1 : L (6 * s + 1) = zetaT0 T0 (6 * s + 1) := by
    simpa [L, η, m] using resAux_resLSeries_eq_zetaT0 T0 (6 * s + 1) hu1
  calc
    Ψ s = ((1 / 6 : ℂ) * G (6 * s)) / L (6 * s + 1) := rfl
    _ = ((1 / 6 : ℂ) * ((6 * s - 1) * L (6 * s))) / L (6 * s + 1) := by rw [hG]
    _ = (s - 1 / 6) * (L (6 * s) / L (6 * s + 1)) := by ring
    _ = (s - 1 / 6) * (zetaT0 T0 (6 * s) / zetaT0 T0 (6 * s + 1)) := by
      rw [hpart0, hpart1]
    _ = (s - 1 / 6) * cprod T0 s := by
      rw [cprod_eq_zeta_ratio T0 s hs]

/-- The residue of `cprod` at `1/6`. -/
def resCprod (T0 : Finset (FinPlace F)) : ℂ :=
  limUnder (𝓝[>] (1 / 6 : ℝ)) fun t : ℝ => ((t : ℂ) - 1 / 6) * cprod T0 (t : ℂ)

theorem resCprod_ne_zero (T0 : Finset (FinPlace F)) : resCprod T0 ≠ 0 := by
  obtain ⟨ε, hε, Ψ, hΨ, hΨ0, hΨeq⟩ := cprod_pole T0
  have hcenter : (1 / 6 : ℂ) ∈ Metric.ball (1 / 6 : ℂ) ε :=
    Metric.mem_ball_self hε
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 / 6 : ℝ))
      (𝓝 ((1 / 6 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 / 6 : ℝ)).mono_left
      (show 𝓝[>] (1 / 6 : ℝ) ≤ 𝓝 (1 / 6 : ℝ) from nhdsWithin_le_nhds)
  have hcastEq : ((1 / 6 : ℝ) : ℂ) = (1 / 6 : ℂ) := by norm_num
  have hcenterCast : ((1 / 6 : ℝ) : ℂ) ∈ Metric.ball (1 / 6 : ℂ) ε := by
    rw [hcastEq]
    exact hcenter
  have hlimΨ : Tendsto (fun t : ℝ => Ψ (t : ℂ)) (𝓝[>] (1 / 6 : ℝ))
      (𝓝 (Ψ (1 / 6))) := by
    have hcast' : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 / 6 : ℝ))
        (𝓝 (1 / 6 : ℂ)) := by simpa only [hcastEq] using hcast
    exact (hΨ (1 / 6) hcenter).continuousAt.tendsto.comp hcast'
  have hball : ∀ᶠ t : ℝ in 𝓝[>] (1 / 6 : ℝ), (t : ℂ) ∈ Metric.ball (1 / 6 : ℂ) ε :=
    hcast.eventually (Metric.isOpen_ball.mem_nhds hcenterCast)
  have hmatch : (fun t : ℝ => Ψ (t : ℂ)) =ᶠ[𝓝[>] (1 / 6 : ℝ)]
      (fun t : ℝ => ((t : ℂ) - 1 / 6) * cprod T0 (t : ℂ)) := by
    filter_upwards [hball, self_mem_nhdsWithin] with t htball ht
    exact hΨeq (t : ℂ) htball (by simpa using ht)
  have hlimCprod : Tendsto (fun t : ℝ => ((t : ℂ) - 1 / 6) * cprod T0 (t : ℂ))
      (𝓝[>] (1 / 6 : ℝ)) (𝓝 (Ψ (1 / 6))) := by
    exact hlimΨ.congr' hmatch
  have hres : resCprod T0 = Ψ (1 / 6) := by
    unfold resCprod
    exact hlimCprod.limUnder_eq
  rw [hres]
  exact hΨ0


end Res

end ArtinPrimitiveRoots.A1.Theta
