import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions
import ArtinPrimitiveRoots.A2.Poisson.MissingPart017

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
variable (η : HeckeChar F) (U : FrequencyData S D η)
theorem poissonAux_po_weightV0_mellin_convergent (σ : ℝ) (hσ : 0 < σ)
    (hSpec : WeightSpec R sd W) (hdecay : WeightDecay R sd W)
    (hSmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (weightV0 R sd W) (Set.Ioi 0)) :
    MellinConvergent (weightV0 R sd W) (σ : ℂ) := by
  have hdecay0 := hdecay
  let g : S.FS → ℝ := fun y => ‖weightFourier sd W y‖ * S.absS y ^ σ
  rcases hdecay with ⟨_, _, _, _, hMoment⟩
  have hMomentσ : Integrable g R.sheets.mul := hMoment σ hσ
  have hMomentσpos : 0 < ∫ y, g y ∂(R.sheets.mul) :=
    poissonAux_po_weightFourier_moment_pos (R := R) (sd := sd) (W := W) σ hσ hSpec hdecay0
  have hGcomplex : Integrable (fun y : S.FS => (g y : ℂ)) R.sheets.mul := hMomentσ.ofReal
  let kfun : ℝ → ℂ := fun T =>
    (∫ y, (g y : ℂ) ∂(R.sheets.sheet T)) / (T : ℂ)
  have hDis := R.sheets.disintegrate (fun y : S.FS => (g y : ℂ)) hGcomplex
  have hLeftRe : Complex.re (∫ y, (g y : ℂ) ∂(R.sheets.mul)) =
      ∫ y, g y ∂(R.sheets.mul) := by
    calc
      _ = ∫ y, Complex.re (g y : ℂ) ∂(R.sheets.mul) := (integral_re hGcomplex).symm
      _ = ∫ y, g y ∂(R.sheets.mul) := by simp
  have hLeftNe : (∫ y, (g y : ℂ) ∂(R.sheets.mul)) ≠ 0 := by
    intro hz
    have hz' := congrArg Complex.re hz
    rw [hLeftRe] at hz'
    simp at hz'
    linarith
  have hkIntegrable : IntegrableOn kfun (Set.Ioi (0 : ℝ)) := by
    by_contra hk
    have hzero : (∫ T in Set.Ioi (0 : ℝ), kfun T ∂volume) = 0 := integral_undef hk
    apply hLeftNe
    calc
      (∫ y, (g y : ℂ) ∂(R.sheets.mul)) =
          ∫ T in Set.Ioi (0 : ℝ), kfun T ∂volume := hDis
      _ = 0 := hzero
  have hprofile (T : ℝ) (hT : 0 < T) :
      ‖(T : ℂ) ^ ((σ : ℂ) - 1) • weightV0 R sd W T‖ ≤ ‖kfun T‖ := by
    by_cases hFourInt : Integrable (weightFourier sd W) (R.sheets.sheet T)
    · have hNormInt := hFourInt.norm
      have hSupport : ∀ᵐ y ∂(R.sheets.sheet T), S.absS y = T := by
        filter_upwards [R.sheets.sheet_support T hT] with y hy
        exact hy.2
      have hGae : g =ᵐ[R.sheets.sheet T] fun y => T ^ σ * ‖weightFourier sd W y‖ := by
        filter_upwards [hSupport] with y hy
        simp [g, hy, mul_comm]
      have hGInt : Integrable g (R.sheets.sheet T) := by
        have hConst := hNormInt.const_mul (T ^ σ)
        have hConst' : Integrable (fun y => T ^ σ * ‖weightFourier sd W y‖)
            (R.sheets.sheet T) := by simpa [mul_comm] using hConst
        exact hConst'.congr hGae.symm
      have hGval : (∫ y, g y ∂(R.sheets.sheet T)) =
          T ^ σ * ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T) := by
        calc
          _ = ∫ y, T ^ σ * ‖weightFourier sd W y‖ ∂(R.sheets.sheet T) :=
            integral_congr_ae hGae
          _ = T ^ σ * ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T) := by
            rw [integral_const_mul]
      have hGcomplexVal : (∫ y, (g y : ℂ) ∂(R.sheets.sheet T)) =
          ((∫ y, g y ∂(R.sheets.sheet T) : ℝ) : ℂ) := by
        exact integral_ofReal
      have hkval : kfun T =
          (((T ^ σ * ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T)) / T : ℝ) : ℂ) := by
        dsimp [kfun]
        rw [hGcomplexVal, hGval, Complex.ofReal_div]
      have hnorm : ‖weightV0 R sd W T‖ ≤
          ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T) := by
        unfold weightV0
        exact norm_integral_le_integral_norm (weightFourier sd W)
      calc
        _ = T ^ (σ - 1) * ‖weightV0 R sd W T‖ := by
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hT]
          simp [Complex.sub_re]
        _ ≤ T ^ (σ - 1) *
              ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T) :=
          mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hT.le _)
        _ = (T ^ σ * ∫ y, ‖weightFourier sd W y‖ ∂(R.sheets.sheet T)) / T := by
          rw [Real.rpow_sub hT σ 1, Real.rpow_one]
          ring
        _ = ‖kfun T‖ := by
          rw [hkval]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          positivity
    · have hVzero : weightV0 R sd W T = 0 := by
        unfold weightV0
        exact integral_undef hFourInt
      simp [hVzero]
  have hpowCont : ContinuousOn (fun T : ℝ =>
      (T : ℂ) ^ ((σ : ℂ) - 1)) (Set.Ioi (0 : ℝ)) := by
    exact continuousOn_of_forall_continuousAt fun T hT =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hT))
  have hMellinAES : AEStronglyMeasurable
      (fun T : ℝ => (T : ℂ) ^ ((σ : ℂ) - 1) • weightV0 R sd W T)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact (hpowCont.mul hSmooth.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hBound : ∀ᵐ (T : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(T : ℂ) ^ ((σ : ℂ) - 1) • weightV0 R sd W T‖ ≤ ‖kfun T‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact hprofile T hT
  change IntegrableOn (fun T : ℝ =>
    (T : ℂ) ^ ((σ : ℂ) - 1) • weightV0 R sd W T) (Set.Ioi 0)
  exact Integrable.mono' hkIntegrable.norm hMellinAES hBound

theorem poissonAux_po_weightV0_inversion (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T)
    (hdecay : WeightDecay R sd W)
    (hconv : MellinConvergent (weightV0 R sd W) (σ : ℂ))
    (hVert : Complex.VerticalIntegrable (mellin (weightV0 R sd W)) σ)
    (hcont : ContinuousAt (weightV0 R sd W) T) :
    weightV0 R sd W T = vertical σ (fun z => weightM R sd W z * (T : ℂ) ^ (-z)) := by
  have hInv := mellinInv_mellin_eq σ (weightV0 R sd W) hT hconv hVert hcont
  symm
  calc
    vertical σ (fun z => weightM R sd W z * (T : ℂ) ^ (-z)) =
        mellinInv σ (mellin (weightV0 R sd W)) T := by
      unfold vertical mellinInv
      simp only [RCLike.real_smul_eq_coe_mul, smul_eq_mul]
      have hCoeff : (1 / (2 * Real.pi) : ℂ) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
        norm_cast
      rw [hCoeff]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      have hz : 0 < (σ + t * Complex.I).re := by simpa using hσ
      rw [poissonAux_po_weightM_eq_mellin (R := R) (sd := sd) (W := W)
        (σ + t * Complex.I) hz hdecay]
      ring
    _ = weightV0 R sd W T := hInv




end Poisson

end ArtinPrimitiveRoots.A2
