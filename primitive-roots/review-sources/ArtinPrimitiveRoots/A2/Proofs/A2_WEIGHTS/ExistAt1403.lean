import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0740
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1191
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1263
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1316
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1354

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

theorem pWeightM_factorization
    {H : HilbertData F} {Bd : BData S H} {ϑ : HeckeChar F}
    {bc : BalancedChoices D S H Bd} {v0 : InfinitePlace F}
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
    (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct arch y.2)
    (hcompact : HasCompactSupport W0) (hW0ne : ∃ y, W0 y ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun y : S.FS => S.fourier A sd.measure W0 y *
      (S.absS y : ℂ) ^ s) (R.sheets.mul) ∧
    (∫ y : S.FS, S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s ∂(R.sheets.mul)) =
      pSheetMulScale * pWeightFourierScale sd μ *
        ((∏ v : S.Sf, ∫ z : v.1.adicCompletion F,
          ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier v.1 A (μ v.1) (finite v).1 z *
            (absFin v.1 z : ℂ) ^ s ∂Theta.mulHaarFin (μ v.1)) *
          ∏ w : InfinitePlace F, ∫ z : ℂ,
            ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) z *
              (Complex.normSq z : ℂ) ^ s ∂Theta.mulHaarC) := by
  classical
  let fFin : ∀ v : S.Sf, v.1.adicCompletion F → ℂ := fun v z =>
    ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
      v.1 A (μ v.1) (finite v).1 z * (absFin v.1 z : ℂ) ^ s
  let fArch : ∀ w : InfinitePlace F, ℂ → ℂ := fun w z =>
    ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) z *
      (Complex.normSq z : ℂ) ^ s
  have hFinInt : ∀ v : S.Sf, Integrable (fFin v) (Theta.mulHaarFin (μ v.1)) := by
    intro v
    let f : v.1.adicCompletion F → ℂ := (finite v).1
    let ft : v.1.adicCompletion F → ℂ :=
      ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier v.1 A (μ v.1) f
    obtain ⟨k, hperiod⟩ := ArtinPrimitiveRoots.Proofs.a2_weights.finiteTest_exists_period_ball
      v.1 f (finite v).2.2.2 (finite v).2.2.1
    have hftCompact : HasCompactSupport ft :=
      ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier_hasCompactSupport_of_period
        v.1 A (μ v.1) f k hperiod
    have hftCont : Continuous ft :=
      (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier_isLocallyConstant
        v.1 A (μ v.1) f (finite v).2.2.1).continuous
    simpa [fFin, ft, f] using
      pFiniteCpow_integrable v.1 (μ v.1) ft hftCont hftCompact s hs
  have hArchInt : ∀ w : InfinitePlace F, Integrable (fArch w) Theta.mulHaarC := by
    intro w
    dsimp [fArch]
    exact pComplexCpow_integrable
      (ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w)) s hs
  have hProductInt := pMulHaarS_integrable_prod fFin fArch hFinInt hArchInt
  have hProductIntegral := pMulHaarS_integral_prod fFin fArch hFinInt hArchInt
  have hPoint (y : S.FS) :
      S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s =
        pWeightFourierScale sd μ *
          ((∏ v : S.Sf, fFin v (y.1 v)) * ∏ w : InfinitePlace F, fArch w (y.2 w)) := by
    have hFourier := pWeightFourier_local_actual (S := S) (μ := μ) (A := A)
      sd arch finite W0 hTensor hcompact hW0ne y
    have hFinCombine :
        (∏ v : S.Sf,
          ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 (y.1 v) *
              (absFin v.1 (y.1 v) : ℂ) ^ s) =
          (∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 (y.1 v)) *
            ∏ v : S.Sf, (absFin v.1 (y.1 v) : ℂ) ^ s := by
      simp only [Finset.prod_mul_distrib]
    have hArchCombine :
        (∏ w : InfinitePlace F,
          ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
            (arch w) (y.2 w) * (Complex.normSq (y.2 w) : ℂ) ^ s) =
          (∏ w : InfinitePlace F,
            ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
              (arch w) (y.2 w)) *
            ∏ w : InfinitePlace F, (Complex.normSq (y.2 w) : ℂ) ^ s := by
      simp only [Finset.prod_mul_distrib]
    have hfinNonneg (v : S.Sf) : 0 ≤ absFin v.1 (y.1 v) := by
      rw [Theta.absFin_eq_norm]
      exact norm_nonneg _
    have harchNonneg (w : InfinitePlace F) : 0 ≤ Complex.normSq (y.2 w) :=
      Complex.normSq_nonneg _
    have hfinBase : 0 ≤ ∏ v : S.Sf, absFin v.1 (y.1 v) := by
      apply Finset.prod_nonneg
      intro v hv
      exact hfinNonneg v
    have harchBase : 0 ≤ ∏ w : InfinitePlace F, Complex.normSq (y.2 w) := by
      apply Finset.prod_nonneg
      intro w hw
      exact harchNonneg w
    have hSabs : S.absS y =
        (∏ v : S.Sf, absFin v.1 (y.1 v)) * ∏ w : InfinitePlace F, Complex.normSq (y.2 w) := rfl
    have hfinPow :
        ((∏ v : S.Sf, absFin v.1 (y.1 v) : ℝ) : ℂ) ^ s =
          ∏ v : S.Sf, (absFin v.1 (y.1 v) : ℂ) ^ s := by
      simpa using pCpow_finset_prod_aux (Finset.univ : Finset S.Sf)
        (fun v : S.Sf => absFin v.1 (y.1 v)) (by intro v hv; exact hfinNonneg v) s hs
    have harchPow :
        ((∏ w : InfinitePlace F, Complex.normSq (y.2 w) : ℝ) : ℂ) ^ s =
          ∏ w : InfinitePlace F, (Complex.normSq (y.2 w) : ℂ) ^ s := by
      simpa using pCpow_finset_prod_aux (Finset.univ : Finset (InfinitePlace F))
        (fun w : InfinitePlace F => Complex.normSq (y.2 w))
        (by intro w hw; exact harchNonneg w) s hs
    have hSabsPow : (S.absS y : ℂ) ^ s =
        (∏ v : S.Sf, (absFin v.1 (y.1 v) : ℂ) ^ s) *
          ∏ w : InfinitePlace F, (Complex.normSq (y.2 w) : ℂ) ^ s := by
      rw [hSabs, pCpow_mul_nonneg_aux _ _ hfinBase harchBase s hs, hfinPow, harchPow]
    rw [hFourier, hSabsPow]
    calc
      _ = pWeightFourierScale sd μ *
          ((∏ v : S.Sf,
            ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
              v.1 A (μ v.1) (finite v).1 (y.1 v)) *
            ∏ w : InfinitePlace F,
              ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
                (arch w) (y.2 w)) *
          ((∏ v : S.Sf, (absFin v.1 (y.1 v) : ℂ) ^ s) *
            ∏ w : InfinitePlace F, (Complex.normSq (y.2 w) : ℂ) ^ s) := by ring
      _ = pWeightFourierScale sd μ *
          ((∏ v : S.Sf,
            ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
              v.1 A (μ v.1) (finite v).1 (y.1 v) * (absFin v.1 (y.1 v) : ℂ) ^ s) *
            ∏ w : InfinitePlace F,
              ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
          (arch w) (y.2 w) * (Complex.normSq (y.2 w) : ℂ) ^ s) := by
            rw [hFinCombine, hArchCombine]
            ring
      _ = _ := by
        rfl
  have hGlobalInt : Integrable
      (fun y : S.FS => S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s)
      (Theta.mulHaarS S μ) := by
    have heq : (fun y : S.FS => S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s) =
        fun y => pWeightFourierScale sd μ *
          ((∏ v : S.Sf, fFin v (y.1 v)) * ∏ w : InfinitePlace F, fArch w (y.2 w)) :=
      funext hPoint
    rw [heq]
    simpa [mul_comm] using hProductInt.const_mul (pWeightFourierScale sd μ)
  have hIntegralTheta :
      ∫ y : S.FS, S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s
        ∂Theta.mulHaarS S μ =
        pWeightFourierScale sd μ *
          ((∏ v : S.Sf, ∫ z, fFin v z ∂Theta.mulHaarFin (μ v.1)) *
            ∏ w : InfinitePlace F, ∫ z, fArch w z ∂Theta.mulHaarC) := by
    calc
      _ = ∫ y : S.FS, pWeightFourierScale sd μ *
          ((∏ v : S.Sf, fFin v (y.1 v)) * ∏ w : InfinitePlace F, fArch w (y.2 w))
          ∂Theta.mulHaarS S μ := by
            apply integral_congr_ae
            filter_upwards with y
            exact hPoint y
      _ = pWeightFourierScale sd μ *
          ∫ y : S.FS, (∏ v : S.Sf, fFin v (y.1 v)) * ∏ w : InfinitePlace F, fArch w (y.2 w)
            ∂Theta.mulHaarS S μ := by rw [integral_const_mul]
      _ = _ := by rw [hProductIntegral]
  have hIntR : Integrable
      (fun y : S.FS => S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s) R.sheets.mul := by
    rw [R.sheets.mul_eq]
    have hpi0 : ENNReal.ofReal Real.pi ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)
    have hpiTop : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
    apply (integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr hpiTop)
      (ENNReal.inv_ne_top.mpr hpi0)).2
    exact hGlobalInt
  have hScaleR :
      ∫ y : S.FS, S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s ∂(R.sheets.mul) =
        pSheetMulScale *
          ∫ y : S.FS, S.fourier A sd.measure W0 y * (S.absS y : ℂ) ^ s
            ∂Theta.mulHaarS S μ := by
    rw [R.sheets.mul_eq, integral_smul_measure]
    simp [pSheetMulScale, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  constructor
  · exact hIntR
  · rw [hScaleR, hIntegralTheta]
    simp [fFin, fArch]
    ring


end ArtinPrimitiveRoots.Proofs.a2_weights_p
