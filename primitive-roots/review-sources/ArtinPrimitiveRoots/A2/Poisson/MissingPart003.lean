import ArtinPrimitiveRoots.A2.Poisson.MissingPart002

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
theorem poissonAux_po_weights_decay (W : PoissonWeights (S := S)) :
    WeightDecay R sd W := by
  classical
  unfold WeightDecay
  by_cases hW0ne : ∃ y, W.W0 y ≠ 0
  · refine ⟨poissonAux_po_weightM_differentiable (R := R) (sd := sd) W hW0ne,
      poissonAux_po_weightW1hat_differentiable W,
      poissonAux_po_weightM_verticalDecay (R := R) (sd := sd) W hW0ne,
      poissonAux_po_weightW1hat_verticalDecay W, ?_⟩
    intro σ hσ
    have hInt := (poissonAux_po_weightM_factorization (R := R) (sd := sd)
      W hW0ne (σ : ℂ) (by simpa only [Complex.ofReal_re] using hσ)).1.norm
    have hAbs (y : S.FS) : 0 ≤ S.absS y := by
      unfold SData.absS
      refine mul_nonneg (Finset.prod_nonneg fun v _ => ?_)
        (Finset.prod_nonneg fun w _ => Complex.normSq_nonneg (y.2 w))
      rw [Theta.absFin_eq_norm]
      exact norm_nonneg _
    apply hInt.congr
    filter_upwards [] with y
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_nonneg
      (y := (σ : ℂ)) (hAbs y) (by simpa only [Complex.ofReal_re] using hσ.ne'),
      Complex.ofReal_re]
  · have hW0zero (y : S.FS) : W.W0 y = 0 := by
      by_contra h
      exact hW0ne ⟨y, h⟩
    have hFourier (y : S.FS) : weightFourier sd W y = 0 := by
      simp only [weightFourier, SData.fourier, hW0zero, zero_mul, integral_zero]
    have hM : weightM R sd W = fun _ : ℂ => 0 := by
      funext z
      simp only [weightM, hFourier, zero_mul, integral_zero]
    refine ⟨?_, poissonAux_po_weightW1hat_differentiable W, ?_,
      poissonAux_po_weightW1hat_verticalDecay W, ?_⟩
    · rw [hM]
      exact (differentiable_const (0 : ℂ)).differentiableOn
    · intro l r A0 hl hlr hA0
      refine ⟨1, zero_lt_one, ?_⟩
      intro σ τ hσl hσr
      rw [hM]
      simp only [norm_zero, one_mul]
      exact Real.rpow_nonneg (by positivity : 0 ≤ 1 + |τ|) (-A0)
    · intro σ hσ
      simp only [hFourier, norm_zero, zero_mul]
      exact ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩

-- The inherited factorization package keeps its Haar implementation private.
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))

theorem poissonAux_po_weights_witness :
    ∃ W : PoissonWeights (S := S), WeightSpec R sd W := by
  classical
  obtain ⟨W1, hW1s, hW1c, hW1p, hW1nn, hW1ne⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_weights_sol.exists_positive_W1
  obtain ⟨g, hgc, hgu, hgnn, hgAdd, hgMoment⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_weights_sol.exists_positive_arch_factor
  obtain ⟨f, hfc, hfu, hfAdd, hfMoment⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_weights_sol.exists_cancelled_arch_factor
  choose fin hfinCont hfinCompact hfinLC hfinUnit hfinOne hfinMoment using
    (fun v : S.Sf => ArtinPrimitiveRoots.Proofs.a2_weights_sol.exists_finite_unit_factor
      v.1 (μ v.1))
  let finite : ∀ v : S.Sf, S.FiniteTest v := fun v =>
    ⟨fin v, hfinCont v, hfinCompact v, hfinLC v⟩
  let arch : InfinitePlace F → SchwartzMap ℂ ℂ := fun w => if w = v0 then f else g
  have harchCompact (w : InfinitePlace F) : HasCompactSupport (arch w) := by
    dsimp [arch]
    split <;> assumption
  have harchUnit (w : InfinitePlace F) : ∀ z ∈ tsupport (arch w), z ≠ 0 := by
    dsimp [arch]
    split <;> assumption
  have harchMoment (w : InfinitePlace F) :
      (∫ z : ℂ, arch w z * (Complex.normSq z : ℂ) ^ (-(1 / 6 : ℂ))) ≠ 0 := by
    by_cases hw : w = v0
    · simpa only [arch, if_pos hw] using hfMoment
    · simp only [arch, if_neg hw]
      intro h
      rw [h] at hgMoment
      simpa using hgMoment
  have harchNonzero (w : InfinitePlace F) : ∃ z, arch w z ≠ 0 := by
    by_contra! h
    have := harchMoment w
    simp only [h, zero_mul, integral_zero, ne_eq, not_true_eq_false] at this
  choose z hz using harchNonzero
  let G : (InfinitePlace F → ℂ) → ℂ := fun x => ∏ w : InfinitePlace F, arch w (x w)
  let KA : Set (InfinitePlace F → ℂ) := {x | ∀ w, x w ∈ tsupport (arch w)}
  have hKA : IsCompact KA := isCompact_pi_infinite harchCompact
  have hGA : tsupport G ⊆ KA := by
    apply closure_minimal ?_ hKA.isClosed
    intro x hx w
    apply subset_closure
    apply Function.mem_support.mpr
    exact (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hx)) w (Finset.mem_univ w)
  have hGc : HasCompactSupport G := hKA.of_isClosed_subset (isClosed_tsupport _) hGA
  have hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    dsimp [G]
    fun_prop
  let globalArch : SData.ArchSchwartz F := hGc.toSchwartzMap hGs
  let W0 : S.FS → ℂ := fun y =>
    (∏ v : S.Sf, (finite v).1 (y.1 v)) * ∏ w : InfinitePlace F, arch w (y.2 w)
  let KF : Set (∀ v : S.Sf, v.1.adicCompletion F) :=
    {x | ∀ v, x v ∈ tsupport (fin v)}
  have hKF : IsCompact KF := isCompact_pi_infinite hfinCompact
  have hK : IsCompact (KF ×ˢ KA) := hKF.prod hKA
  have hWts : tsupport W0 ⊆ KF ×ˢ KA := by
    apply closure_minimal ?_ hK.isClosed
    intro y hy
    have hy' := mul_ne_zero_iff.mp (Function.mem_support.mp hy)
    constructor
    · intro v
      exact subset_closure (Function.mem_support.mpr
        ((Finset.prod_ne_zero_iff.mp hy'.1) v (Finset.mem_univ v)))
    · intro w
      exact subset_closure (Function.mem_support.mpr
        ((Finset.prod_ne_zero_iff.mp hy'.2) w (Finset.mem_univ w)))
  have hWc : HasCompactSupport W0 := hK.of_isClosed_subset (isClosed_tsupport _) hWts
  have hWunit : ∀ y ∈ tsupport W0, IsUnit y := by
    intro y hy
    obtain ⟨hyF, hyA⟩ := hWts hy
    apply Prod.isUnit_iff.mpr
    constructor
    · apply Pi.isUnit_iff.mpr
      intro v
      exact isUnit_iff_ne_zero.mpr (hfinUnit v (y.1 v) (hyF v))
    · apply Pi.isUnit_iff.mpr
      intro w
      exact isUnit_iff_ne_zero.mpr (harchUnit w (y.2 w) (hyA w))
  have hWbr : W0 ∈ S.BruhatSchwartz := by
    have hEq : W0 = S.tensorFunction globalArch finite := by
      funext y
      change _ = G y.2 * _
      simp only [W0, G, mul_comm]
    rw [hEq]
    exact Submodule.subset_span ⟨(globalArch, finite), rfl⟩
  let W : PoissonWeights (S := S) :=
    { W1 := W1, W1_smooth := hW1s, W1_compact := hW1c,
      W1_positive_support := hW1p, W1_nonnegative := hW1nn, W1_nonzero := hW1ne,
      arch := arch, finite := finite, W0 := W0, W0_tensor := fun _ => rfl,
      W0_Bruhat := hWbr, W0_compact := hWc, W0_units := hWunit }
  have hWne : ∃ y, W.W0 y ≠ 0 := by
    refine ⟨(1, z), ?_⟩
    change (∏ v : S.Sf, fin v 1) * (∏ w : InfinitePlace F, arch w (z w)) ≠ 0
    simp only [hfinOne, Finset.prod_const_one, one_mul]
    exact Finset.prod_ne_zero_iff.mpr (fun w _ => hz w)
  have hFourier0 : weightFourier sd W 0 = 0 := by
    have hFactor : S.fourier A sd.measure W0 0 =
        ArtinPrimitiveRoots.Proofs.a2_weights_p.pWeightFourierScale sd μ *
          ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 0) *
            ∏ w : InfinitePlace F,
              ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) 0) :=
      (po_weights_sol_private% pWeightFourier_local_actual)
        sd arch finite W0 (fun _ => rfl) hWc hWne 0
    change S.fourier A sd.measure W0 0 = 0
    rw [hFactor]
    have hLocal0 : ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
        (arch v0) 0 = 0 := by
      rw [ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz_eq_integral]
      simpa [arch, psiC] using hfAdd
    have hProd : (∏ w : InfinitePlace F,
        ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ v0)
      exact hLocal0
    rw [hProd, mul_zero, mul_zero]
  have hMFin (v : S.Sf) : poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v (1 / 6) ≠ 0 := by
    obtain ⟨c, hc, hFE⟩ :=
      ArtinPrimitiveRoots.Proofs.a2_weights.finiteLocalFunctionalEquation_all v.1 A (μ v.1)
    have hEq := hFE (fin v) (hfinCont v) (hfinCompact v) (hfinLC v)
      (1 / 6) (by norm_num) (by norm_num)
    change (∫ y, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
      v.1 A (μ v.1) (fin v) y * (absFin v.1 y : ℂ) ^ (1 / 6)
        ∂Theta.mulHaarFin (μ v.1)) ≠ 0
    rw [hEq]
    exact mul_ne_zero hc (hfinMoment v)
  have hMArch (w : InfinitePlace F) : poissonAux_poArchMellinLocal W w (1 / 6) ≠ 0 := by
    have hDensity (q : ℂ → ℂ) (s : ℂ) :
        (∫ y, q y * (Complex.normSq y : ℂ) ^ s ∂Theta.mulHaarC) =
          ∫ y, q y * (Complex.normSq y : ℂ) ^ (s - 1) := by
      have hne : ∀ᵐ y : ℂ ∂volume, y ≠ 0 := by simp [ae_iff]
      have htop : ∀ᵐ y : ℂ ∂volume,
          ENNReal.ofReal ((Complex.normSq y)⁻¹) < ⊤ := by
        filter_upwards with y
        exact ENNReal.ofReal_lt_top
      rw [Theta.mulHaarC]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) htop]
      apply integral_congr_ae
      filter_upwards [hne] with y hy
      have hq : 0 < Complex.normSq y := Complex.normSq_pos.mpr hy
      have hden : (ENNReal.ofReal ((Complex.normSq y)⁻¹)).toReal =
          (Complex.normSq y)⁻¹ := by simp [hq.le]
      have hpow : (Complex.normSq y : ℂ) ^ (s - 1) =
          (Complex.normSq y : ℂ) ^ s / (Complex.normSq y : ℂ) := by
        rw [Complex.cpow_sub s 1 (Complex.ofReal_ne_zero.mpr hq.ne'), Complex.cpow_one]
      rw [hden, Complex.real_smul]
      simp only [Complex.ofReal_inv]
      rw [hpow]
      ring
    change (∫ y, ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
      (arch w) y * (Complex.normSq y : ℂ) ^ (1 / 6) ∂Theta.mulHaarC) ≠ 0
    rw [hDensity]
    rw [ArtinPrimitiveRoots.Proofs.a2_weights.complexLocalTateEquation_volume
      (arch w) (1 / 6) (by norm_num) (by norm_num)]
    exact mul_ne_zero ArtinPrimitiveRoots.Proofs.a2_weights.complexTateFactor_sixth_ne_zero
      (harchMoment w)
  have hScale : poissonAux_poWeightMScale sd μ ≠ 0 := by
    unfold poissonAux_poWeightMScale
    apply mul_ne_zero
    · unfold ArtinPrimitiveRoots.Proofs.a2_weights_p.pSheetMulScale
      apply Complex.ofReal_ne_zero.mpr
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]
      exact inv_ne_zero Real.pi_pos.ne'
    · letI : MeasurableSpace S.FS := borel S.FS
      letI : BorelSpace S.FS := ⟨rfl⟩
      let ν : Measure S.FS := (po_weights_sol_private% referenceAddHaar) S μ
      letI : Measure.IsAddHaarMeasure ν :=
        (po_weights_sol_private% referenceAddHaar_isHaar) S μ
      letI : Measure.IsAddHaarMeasure sd.measure := sd.isHaar
      let νA : Measure (InfinitePlace F → ℂ) := Measure.pi fun _ => volume
      letI : Measure.IsAddHaarMeasure νA :=
        (po_weights_sol_private% pArchVolumeMeasure_isHaar) (InfinitePlace F)
      letI : Measure.IsAddHaarMeasure
          (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) :=
        ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar_isAddHaar
      change ((Measure.addHaarScalarFactor sd.measure ν).toReal : ℂ) *
        ((Measure.addHaarScalarFactor
          (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) νA).toReal : ℂ) ≠ 0
      apply mul_ne_zero <;> apply Complex.ofReal_ne_zero.mpr
      · exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure sd.measure ν).ne'
      · exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
          (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) νA).ne'
  refine ⟨W, hFourier0, ?_⟩
  rw [(poissonAux_po_weightM_factorization (R := R) (sd := sd) W hWne (1 / 6) (by norm_num)).2]
  exact mul_ne_zero hScale (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => hMFin v)
    (Finset.prod_ne_zero_iff.mpr fun w _ => hMArch w))


end Poisson

end ArtinPrimitiveRoots.A2
