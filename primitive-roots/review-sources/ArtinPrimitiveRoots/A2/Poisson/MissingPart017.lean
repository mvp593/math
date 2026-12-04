import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions
import ArtinPrimitiveRoots.A2.Poisson.MissingPart016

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
/-- po:finite-poisson-transform, 05:267–282: no coprimality hypothesis on s,I. -/
theorem po_finite_poisson_transform : ∀ (s I : S.ExtIdeal) (a : Fˣ),
  S.IsGen (a : F) I.1 → Bd.Allowed a → ∀ h : S.R,
    (∑ᶠ m : ResidueRing R.exterior (R.exterior.mul s I),
      (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m.out : F)) *
        chiIdealPow D I.1 (m.out : F) 1 *
          S.e A (S.diag ((h : F) * (m.out : F) / ((bc.gen s : F) * (a : F))))) =
      (qI s.1 ^ (1 / 2 : ℝ) : ℝ) * finiteFactor R s I a (h : F) ∧
    ‖finiteFactor R s I a (h : F)‖ ≤ qI s.1 * qI I.1 ∧
    ∀ γ : Gamma S, finiteFactor R s I a (((γ.1 : Fˣ) : F) * (h : F)) = finiteFactor R s I a (h : F) := by
  classical
  intro s I a ha hallowed h
  exact ⟨poissonAux_po_finite_poisson_identity R s I a ha hallowed h,
    poissonAux_po_finiteFactor_norm_le R s I a ha (h : F),
    fun γ => poissonAux_po_finiteFactor_gamma_invariant R s I a ha hallowed h γ⟩
variable (η : HeckeChar F) (U : FrequencyData S D η)
def poissonOrbitTerm (X Y Z : ℝ)
    (p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × U.U × S.ExtIdeal) : ℂ :=
  let c := p.1
  let n := p.2.1
  let s := p.2.2.1
  let u := p.2.2.2.1
  let r := p.2.2.2.2
  gamma D S A 2 c.1 (cgen R c) * ϑ.idealValue (Aideal R c n).1 *
    (qI c.1 ^ (-(1 / 2 : ℝ)) / qI n.1 / qI (Aideal R c n).1 : ℝ) *
      (PG (qI (Aideal R c n).1 / Z) : ℂ) * W.W1 (qI s.1 / Y) *
        finiteFactor R s (Aideal R c n) (Agen R c n) ((U.repr u : F) * (bc.gen r : F) ^ 6) *
          weightV0 R sd W (X * U.q u * qI r.1 ^ 6 / qI (Aideal R c n).1)


theorem poissonAux_po_weightFourier_cpow_sheet_integral (T : ℝ) (hT : 0 < T) (z : ℂ) :
    (∫ y, weightFourier sd W y * (S.absS y : ℂ) ^ z ∂(R.sheets.sheet T)) =
      (T : ℂ) ^ z * weightV0 R sd W T := by
  have hEq : (fun y : S.FS =>
      weightFourier sd W y * (S.absS y : ℂ) ^ z) =ᵐ[R.sheets.sheet T]
      fun y => (T : ℂ) ^ z * weightFourier sd W y := by
    filter_upwards [R.sheets.sheet_support T hT] with y hy
    rw [hy.2]
    ring
  calc
    (∫ y, weightFourier sd W y * (S.absS y : ℂ) ^ z ∂(R.sheets.sheet T)) =
        ∫ y, (T : ℂ) ^ z * weightFourier sd W y ∂(R.sheets.sheet T) :=
      integral_congr_ae hEq
    _ = (T : ℂ) ^ z * weightV0 R sd W T := by
      rw [integral_const_mul]
      rfl

theorem poissonAux_po_weightM_eq_mellin_of_integrable (z : ℂ)
    (hF : Integrable (fun y : S.FS =>
      weightFourier sd W y * (S.absS y : ℂ) ^ z) R.sheets.mul) :
    weightM R sd W z = mellin (weightV0 R sd W) z := by
  have hdis := R.sheets.disintegrate
    (fun y : S.FS => weightFourier sd W y * (S.absS y : ℂ) ^ z) hF
  have hline : ∀ T ∈ Set.Ioi (0 : ℝ),
      (∫ y, weightFourier sd W y * (S.absS y : ℂ) ^ z ∂(R.sheets.sheet T)) /
        (T : ℂ) = (T : ℂ) ^ (z - 1) * weightV0 R sd W T := by
    intro T hT
    have hT' : 0 < T := hT
    rw [poissonAux_po_weightFourier_cpow_sheet_integral (R := R) (sd := sd) (W := W) T hT' z]
    have hpow : (T : ℂ) ^ (z - 1) = (T : ℂ) ^ z / (T : ℂ) := by
      rw [Complex.cpow_sub z 1 (Complex.ofReal_ne_zero.mpr hT.ne'), Complex.cpow_one]
    rw [hpow]
    ring
  calc
    weightM R sd W z =
        ∫ y, weightFourier sd W y * (S.absS y : ℂ) ^ z ∂(R.sheets.mul) := rfl
    _ = ∫ T in Set.Ioi (0 : ℝ),
          (∫ y, weightFourier sd W y * (S.absS y : ℂ) ^ z ∂(R.sheets.sheet T)) /
            (T : ℂ) := hdis
    _ = mellin (weightV0 R sd W) z := by
      unfold mellin
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      simpa only [smul_eq_mul] using hline T hT

theorem poissonAux_po_weightM_integrand_integrable (z : ℂ) (hz : 0 < z.re)
    (hdecay : WeightDecay R sd W)
    (hFour : AEStronglyMeasurable (weightFourier sd W) R.sheets.mul) :
    Integrable (fun y : S.FS =>
      weightFourier sd W y * (S.absS y : ℂ) ^ z) R.sheets.mul := by
  rcases hdecay with ⟨_, _, _, _, hMoment⟩
  have hMajorant : Integrable
      (fun y : S.FS => ‖weightFourier sd W y‖ * S.absS y ^ z.re) R.sheets.mul :=
    hMoment z.re hz
  have hAbsS (y : S.FS) : 0 ≤ S.absS y := by
    rw [SData.absS]
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro v hv
      unfold absFin
      split_ifs <;> positivity
    · apply Finset.prod_nonneg
      intro w hw
      exact Complex.normSq_nonneg _
  have hPowerCont : Continuous (fun y : S.FS => (S.absS y : ℂ) ^ z) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hbase : 0 ≤ (S.absS y : ℂ).re := by simpa using hAbsS y
    exact (Complex.continuousAt_cpow_of_re_pos (Or.inl hbase) hz).comp
      (((Complex.continuous_ofReal.comp (poissonAux_po_absS_continuous S)).continuousAt).prodMk
        continuousAt_const)
  have hPower : Measurable (fun y : S.FS => (S.absS y : ℂ) ^ z) := hPowerCont.measurable
  refine Integrable.mono' hMajorant (hFour.mul hPower.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_nonneg (hAbsS y) (ne_of_gt hz)]

theorem poissonAux_po_weightM_eq_mellin (z : ℂ) (hz : 0 < z.re)
    (hdecay : WeightDecay R sd W) :
    weightM R sd W z = mellin (weightV0 R sd W) z := by
  have hF := poissonAux_po_weightM_integrand_integrable (R := R) (sd := sd) (W := W) z hz hdecay
    (poissonAux_po_weightFourier_aestronglyMeasurable (R := R) (sd := sd) (W := W))
  exact poissonAux_po_weightM_eq_mellin_of_integrable (R := R) (sd := sd) (W := W) z hF

theorem poissonAux_po_weightV0_vertical_integrable (σ : ℝ) (hσ : 0 < σ)
    (hdecay : WeightDecay R sd W) :
    Complex.VerticalIntegrable (mellin (weightV0 R sd W)) σ := by
  have hdecay0 := hdecay
  rcases hdecay with ⟨hDiffM, _, hMDecay, _, _⟩
  obtain ⟨C, hC, hMbound⟩ := hMDecay σ σ 2 hσ le_rfl (by norm_num)
  let line : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hmaps : Set.MapsTo line Set.univ {z : ℂ | 0 < z.re} := by
    intro t ht
    simp [line, hσ]
  have hcontM : Continuous (fun t : ℝ => weightM R sd W (line t)) := by
    apply continuousOn_univ.mp
    exact hDiffM.continuousOn.comp hline.continuousOn hmaps
  have hEqFun : (fun t : ℝ => mellin (weightV0 R sd W) (line t)) =
      fun t => weightM R sd W (line t) := by
    funext t
    have ht : 0 < (line t).re := by simp [line, hσ]
    exact (poissonAux_po_weightM_eq_mellin (R := R) (sd := sd) (W := W) (line t) ht hdecay0).symm
  change Integrable (fun t : ℝ => mellin (weightV0 R sd W) (line t)) volume
  rw [hEqFun]
  have hpow (t : ℝ) : (1 + |t|) ^ (-(2 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      calc
        1 + t ^ 2 = 1 + |t| ^ 2 := by rw [sq_abs]
        _ ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    calc
      (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity) 2, Real.rpow_two]
      _ ≤ (1 + t ^ 2)⁻¹ := by
        simpa only [one_div] using
          (one_div_le_one_div_of_le (a := 1 + t ^ 2) (b := (1 + |t|) ^ 2)
            (by positivity) hsq)
  have hBound (t : ℝ) : ‖weightM R sd W (line t)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    have h := hMbound σ t le_rfl le_rfl
    simpa [line] using h.trans
      (mul_le_mul_of_nonneg_left (hpow t) (le_of_lt hC))
  have hmajor : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) volume := by
    simpa [mul_comm] using integrable_inv_one_add_sq.const_mul C
  refine Integrable.mono' hmajor hcontM.stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards with t
  exact hBound t

theorem poissonAux_po_weightFourier_moment_pos (σ : ℝ) (hσ : 0 < σ)
    (hSpec : WeightSpec R sd W) (hdecay : WeightDecay R sd W) :
    0 < ∫ y, (‖weightFourier sd W y‖ * S.absS y ^ σ) ∂(R.sheets.mul) := by
  rcases hdecay with ⟨_, _, _, _, hMoment⟩
  have hInt := hMoment σ hσ
  have hnonneg : ∀ y, 0 ≤ ‖weightFourier sd W y‖ * S.absS y ^ σ := by
    intro y
    have hS : 0 ≤ S.absS y := by
      rw [SData.absS]
      apply mul_nonneg
      · apply Finset.prod_nonneg
        intro v hv
        unfold absFin
        split_ifs <;> positivity
      · apply Finset.prod_nonneg
        intro w hw
        exact Complex.normSq_nonneg _
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hS _)
  by_contra hpos
  have hzero : (∫ y, (‖weightFourier sd W y‖ * S.absS y ^ σ) ∂(R.sheets.mul)) = 0 := by
    have hle : (∫ y, (‖weightFourier sd W y‖ * S.absS y ^ σ) ∂(R.sheets.mul)) ≤ 0 :=
      le_of_not_gt hpos
    exact le_antisymm hle (integral_nonneg_of_ae (Filter.Eventually.of_forall hnonneg))
  have hzeroAE :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hInt).mp hzero
  have hpowZero :
      (fun y : S.FS => weightFourier sd W y * (S.absS y : ℂ) ^ (1 / 6 : ℂ)) =ᵐ[R.sheets.mul]
        0 := by
    filter_upwards [hzeroAE] with y hy
    by_cases hy0 : S.absS y = 0
    · simp [hy0, Complex.zero_cpow (by norm_num : (1 / 6 : ℂ) ≠ 0)]
    · have hyPos : 0 < S.absS y := lt_of_le_of_ne (by
        rw [SData.absS]
        apply mul_nonneg
        · apply Finset.prod_nonneg
          intro v hv
          unfold absFin
          split_ifs <;> positivity
        · apply Finset.prod_nonneg
          intro w hw
          exact Complex.normSq_nonneg _) (Ne.symm hy0)
      have hpow : 0 < S.absS y ^ σ := Real.rpow_pos_of_pos hyPos σ
      have hnorm : ‖weightFourier sd W y‖ = 0 := by
        have hprod := mul_eq_zero.mp hy
        rcases hprod with hprod | hprod
        · exact hprod
        · exact (hpow.ne' hprod).elim
      have hFour : weightFourier sd W y = 0 := norm_eq_zero.mp hnorm
      simp [hFour]
  have hMzero : weightM R sd W (1 / 6) = 0 := by
    unfold weightM
    rw [integral_congr_ae hpowZero]
    simp
  exact hSpec.2 hMzero


end Poisson

end ArtinPrimitiveRoots.A2
