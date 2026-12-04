import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0620

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pWeightFourier_actual
    (sd : S.SelfDualMeasure A)
    (archLocal : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct archLocal y.2)
    (hBruhat : W0 ∈ S.BruhatSchwartz)
    (hcompact : HasCompactSupport W0) (hW0ne : ∃ y, W0 y ≠ 0) (y : S.FS) :
    ∃ arch : SData.ArchSchwartz F,
      S.fourier A sd.measure W0 y =
        referenceFourierScale (S := S) (μ := μ) sd *
          ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 (y.1 v)) *
            ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier arch y.2) := by
  classical
  let arch : SData.ArchSchwartz F := Classical.choose
    (pArchProduct_schwartz_of_bruhat (S := S) archLocal finite W0 hBruhat hTensor hW0ne)
  have harch : ∀ z, arch z = pArchProduct archLocal z :=
    Classical.choose_spec
      (pArchProduct_schwartz_of_bruhat (S := S) archLocal finite W0 hBruhat hTensor hW0ne)
  have hEq : W0 = S.tensorFunction arch finite := by
    funext x
    rw [hTensor x]
    simp [SData.tensorFunction, pArchProduct, harch]
    ring
  have hcompact' : HasCompactSupport (S.tensorFunction arch finite) := by
    simpa [hEq] using hcompact
  have hFourier := tensorFourier_actual (S := S) (μ := μ) (A := A)
    sd arch finite hcompact' y
  refine ⟨arch, ?_⟩
  rw [hEq]
  simpa [arch] using hFourier

noncomputable def pWeightFourierScale (sd : S.SelfDualMeasure A)
    (μ : ∀ v : FinPlace F, Theta.LocHaar v) : ℂ :=
  referenceFourierScale (S := S) (μ := μ) sd * pArchFourierScale (InfinitePlace F)

theorem pWeightFourier_local_actual
    (sd : S.SelfDualMeasure A)
    (archLocal : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct archLocal y.2)
    (hcompact : HasCompactSupport W0) (hW0ne : ∃ y, W0 y ≠ 0) (y : S.FS) :
    S.fourier A sd.measure W0 y = pWeightFourierScale (S := S) sd μ *
      ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (finite v).1 (y.1 v)) *
        ∏ w : InfinitePlace F,
          ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
            (archLocal w) (y.2 w)) := by
  classical
  obtain ⟨arch, harch⟩ := pArchProduct_schwartz_of_compactTensor
    archLocal finite W0 hTensor hcompact hW0ne
  have hGcompact : HasCompactSupport (pArchProduct archLocal) :=
    pArchProduct_hasCompactSupport archLocal finite W0 hTensor hcompact hW0ne
  have hArchEq : (arch : (InfinitePlace F → ℂ) → ℂ) = pArchProduct archLocal :=
    funext harch
  have hArchCompact : HasCompactSupport arch := by
    simpa [hArchEq] using hGcompact
  have hEq : W0 = S.tensorFunction arch finite := by
    funext x
    rw [hTensor x]
    simp [SData.tensorFunction, pArchProduct, harch]
    ring
  have hcompact' : HasCompactSupport (S.tensorFunction arch finite) := by
    simpa [hEq] using hcompact
  have hFourier := tensorFourier_actual (S := S) (μ := μ) (A := A)
    sd arch finite hcompact' y
  have hArchFourier := pComplexPiFourier_product archLocal arch harch hArchCompact y.2
  calc
    S.fourier A sd.measure W0 y =
        referenceFourierScale (S := S) (μ := μ) sd *
          ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 (y.1 v)) *
            ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier arch y.2) := by
              rw [hEq]
              exact hFourier
    _ = referenceFourierScale (S := S) (μ := μ) sd *
        ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (finite v).1 (y.1 v)) *
          (pArchFourierScale (InfinitePlace F) * ∏ w : InfinitePlace F,
            ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
              (archLocal w) (y.2 w))) := by rw [hArchFourier]
    _ = _ := by
      simp [pWeightFourierScale]
      ring

theorem mulHaarC_integral_comp_smul (a : ℝ) (ha : 0 < a) (f : ℂ → ℂ) :
    ∫ z, f ((a : ℂ) • z) ∂A1.Theta.mulHaarC = ∫ z, f z ∂A1.Theta.mulHaarC := by
  let q : ℂ → ℝ := Complex.normSq
  have hqscale (z : ℂ) : q ((a : ℂ) • z) = a ^ 2 * q z := by
    change Complex.normSq ((a : ℂ) * z) = a ^ 2 * Complex.normSq z
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    ring
  have hdensity : Measurable (fun z : ℂ => ENNReal.ofReal (q z)⁻¹) := by
    fun_prop
  have htop : ∀ᵐ z : ℂ ∂(volume : Measure ℂ), ENNReal.ofReal (q z)⁻¹ < ⊤ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  have htoReal (z : ℂ) : (ENNReal.ofReal (q z)⁻¹).toReal = (q z)⁻¹ := by
    by_cases hz : z = 0
    · subst z
      simp [q]
    · have hqpos : 0 < q z := Complex.normSq_pos.mpr hz
      rw [ENNReal.ofReal_inv_of_pos hqpos, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hqpos.le]
  unfold A1.Theta.mulHaarC
  rw [integral_withDensity_eq_integral_toReal_smul hdensity htop,
    integral_withDensity_eq_integral_toReal_smul hdensity htop]
  simp_rw [htoReal]
  have hqInv (z : ℂ) : (q z)⁻¹ = a ^ 2 * (q ((a : ℂ) • z))⁻¹ := by
    rw [hqscale]
    calc
      (q z)⁻¹ = (a ^ 2 * (a ^ 2)⁻¹) * (q z)⁻¹ := by
        rw [mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'), one_mul]
      _ = a ^ 2 * ((q z)⁻¹ * (a ^ 2)⁻¹) := by ring
      _ = a ^ 2 * (a ^ 2 * q z)⁻¹ := by rw [mul_inv_rev]
  calc
    (∫ z, (q z)⁻¹ • f ((a : ℂ) • z) ∂(volume : Measure ℂ)) =
        a ^ 2 • ∫ z, (q ((a : ℂ) • z))⁻¹ • f ((a : ℂ) • z)
          ∂(volume : Measure ℂ) := by
            rw [← integral_smul (a ^ 2)
              (fun z : ℂ => (q ((a : ℂ) • z))⁻¹ • f ((a : ℂ) • z))]
            apply integral_congr_ae
            filter_upwards with z
            rw [hqInv z]
            simp only [Complex.real_smul]
            rw [Complex.ofReal_mul]
            ac_rfl
    _ = a ^ 2 • ((a ^ 2)⁻¹ • ∫ z, (q z)⁻¹ • f z ∂(volume : Measure ℂ)) := by
          congr 1
          have hchange := Measure.integral_comp_smul (volume : Measure ℂ)
            (fun z => (q z)⁻¹ • f z) a
          simpa [Complex.finrank_real_complex,
            abs_of_pos (inv_pos.mpr (pow_pos ha 2)), smul_eq_mul] using hchange
    _ = ∫ z, (q z)⁻¹ • f z ∂(volume : Measure ℂ) := by
          have ha2 : (a ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 ha.ne'
          have hcancel : ((a ^ 2 : ℝ) : ℂ) * (((a ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul]
            simp [ha2]
          simp only [Complex.real_smul]
          rw [← mul_assoc, hcancel, one_mul]


end ArtinPrimitiveRoots.Proofs.a2_weights_p
