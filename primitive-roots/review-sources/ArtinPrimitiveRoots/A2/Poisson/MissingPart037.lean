import ArtinPrimitiveRoots.A2.Poisson.MissingPart036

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

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
variable (HC : EulerCorrection R η U)
variable (HA : HeckeAnalysis F)
theorem poissonAux_po_frequency_orbit_classification (x : S.R) (hx : (x : F) ≠ 0) :
    ∃! ur : U.U × S.ExtIdeal, ∃ γ : Gamma S,
      (x : F) = ((γ.1 : Fˣ) : F) * (U.repr ur.1 : F) * (bc.gen ur.2 : F) ^ 6 := by
  obtain ⟨ur, ⟨ε, a, ha, hxa⟩, huniq⟩ := U.decomposition x hx
  obtain ⟨τ, hτ⟩ := poissonAux_euler_generators_unit_ratio ur.2.1 (a : F) (bc.gen ur.2 : F)
    ha (bc.gen_spec ur.2).1
  let γ : Gamma S := ⟨(ε * τ) ^ 6, ⟨ε * τ, rfl⟩⟩
  refine ⟨ur, ⟨γ, ?_⟩, ?_⟩
  · rw [hxa, hτ]
    simp only [γ, Subgroup.coe_pow, Subgroup.coe_mul, Units.val_pow_eq_pow_val,
      Units.val_mul]
    ring
  · intro ur' hrep
    obtain ⟨γ', hxγ⟩ := hrep
    obtain ⟨ε', hε'⟩ := γ'.property
    have hε6 : ε' ^ 6 = γ'.1 := by
      simpa [sixthPowerOnUS] using hε'
    have hγval : ((γ'.1 : Fˣ) : F) = ((ε' : Fˣ) : F) ^ 6 := by
      rw [← hε6]
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    apply huniq ur'
    refine ⟨ε', bc.gen ur'.2, (bc.gen_spec ur'.2).1, ?_⟩
    rw [hxγ, hγval]
    ring

def poissonAux_po_probeWeights (W : PoissonWeights (S := S)) :
    ArtinPrimitiveRoots.Proofs.a2_probe_sol.ProbeWeights (S := S) where
  W1 := W.W1
  W1_smooth := W.W1_smooth
  W1_compact := W.W1_compact
  W1_positive_support := W.W1_positive_support
  W1_nonnegative := W.W1_nonnegative
  W1_nonzero := W.W1_nonzero
  arch := W.arch
  finite := W.finite
  W0 := W.W0
  W0_tensor := W.W0_tensor
  W0_Bruhat := W.W0_Bruhat
  W0_compact := W.W0_compact
  W0_units := W.W0_units

/-- po:poisson-orbits, 05:284–350, including the V₀ Mellin dictionary. -/
theorem po_poisson_orbits : WeightSpec R sd W →
  (ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (weightV0 R sd W) (Set.Ioi 0)) ∧
  (∀ z : ℂ, 0 < z.re → mellin (weightV0 R sd W) z = weightM R sd W z) ∧
  (∀ σ T : ℝ, 0 < σ → 0 < T →
    weightV0 R sd W T = vertical σ (fun z => weightM R sd W z * (T : ℂ) ^ (-z))) ∧
  ∀ X Y Z, 0 < X → 0 < Y → 0 < Z →
    Summable (fun p => ‖poissonOrbitTerm R sd W η U X Y Z p‖) ∧
    probe R W X Y Z = ((X ^ (1 / 2 : ℝ) / Y : ℝ) : ℂ) * ∑' p, poissonOrbitTerm R sd W η U X Y Z p := by
  intro hSpec
  have hdecay : WeightDecay R sd W := (po_weights_exist R sd).2 W
  have hSmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (weightV0 R sd W) (Set.Ioi 0) := by
    exact poissonAux_po_weightV0_smooth R sd W hSpec
  refine ⟨hSmooth, ?_, ?_, ?_⟩
  · intro z hz
    exact (poissonAux_po_weightM_eq_mellin (R := R) (sd := sd) (W := W) z hz hdecay).symm
  · intro σ T hσ hT
    have hconv := poissonAux_po_weightV0_mellin_convergent (R := R) (sd := sd) (W := W)
      σ hσ hSpec hdecay hSmooth
    have hVert := poissonAux_po_weightV0_vertical_integrable (R := R) (sd := sd) (W := W)
      σ hσ hdecay
    have hcont : ContinuousAt (weightV0 R sd W) T :=
      hSmooth.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hT)
    exact poissonAux_po_weightV0_inversion (R := R) (sd := sd) (W := W)
      σ T hσ hT hdecay hconv hVert hcont
  · let W' := poissonAux_po_probeWeights W
    have hspec' : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadWeightSpec R sd W' := hSpec
    have hcoset : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadCosetContract sd W' :=
      fun I a ha b k => poissonAux_po_weight_coset_poisson R sd W I a ha b k
    have hfinite : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadFiniteContract R :=
      ⟨fun s I a ha hallowed h => po_finite_poisson_transform R s I a ha hallowed h,
        fun s m => poissonAux_po_finiteGaussAt_norm_le R s (bc.gen s) (bc.gen_spec s).1 m⟩
    have hsheets : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadSheetsContract R sd W' :=
      ⟨poissonAux_po_weightFourier_sheet_integrable R sd W,
        poissonAux_po_weightFourier_sheet_norm_decay_two R sd W⟩
    have hclass : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadClassContract (bc := bc) η U :=
      fun x hx => poissonAux_po_frequency_orbit_classification (η := η) (U := U) x hx
    have hratio : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadRatioContract (S := S) :=
      poissonAux_euler_generators_unit_ratio
    exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.orbit_expansion
      R sd W' η U hspec' hcoset hfinite hsheets hclass hratio

theorem poissonAux_po_gamma_norm_le_sqrt (c : S.SqfExtIdeal) :
    ‖gamma D S A 2 c.1 (cgen R c)‖ ≤ qI c.1 ^ ((1 : ℝ) / 2) := by
  classical
  let I : S.ExtIdeal := R.exterior.ofSqf c
  let a : Fˣ := bc.gen I
  have hIext : S.IsExterior c.1 := c.2.1
  have ha : S.IsGen (a : F) I.1 := by
    simpa [I, a, R.exterior.ofSqf_val] using (bc.gen_spec (R.exterior.ofSqf c)).1
  have hqpos : 0 < Ideal.absNorm c.1 :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨c.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
        simpa [Ideal.zero_eq_bot] using hIext.1)⟩
  let Q : Type := 𝓞 F ⧸ c.1
  letI : Finite Q := (Ideal.absNorm_ne_zero_iff c.1).mp hqpos.ne'
  letI : Fintype Q := Fintype.ofFinite Q
  let g (x : Q) : ℂ :=
    chiIdealPow D c.1 (algebraMap (𝓞 F) F x.out) 2 *
      S.e A (S.diag (algebraMap (𝓞 F) F x.out / (a : F)))
  have hg (x : Q) : ‖g x‖ ≤ 1 := by
    dsimp [g]
    have hχ : ‖chiIdealPow D c.1 (algebraMap (𝓞 F) F x.out) 2‖ ≤ 1 :=
      poissonAux_po_chiIdealPow_norm_le_one D c.1 (algebraMap (𝓞 F) F x.out) 2
    let xr : S.R := algebraMap (𝓞 F) S.R x.out
    have hphase := poissonAux_po_e_residue_norm_one I a ha xr R
    have harg : ((xr : F) : F) / (a : F) =
        algebraMap (𝓞 F) F x.out / (a : F) := by
      simp [xr]
    rw [harg] at hphase
    rw [norm_mul]
    exact mul_le_one₀ hχ (norm_nonneg _) hphase.le
  have hsum : ‖∑ᶠ x : Q, g x‖ ≤ (Ideal.absNorm c.1 : ℝ) := by
    calc
      _ = ‖∑ x : Q, g x‖ := by
        congr 1
        exact finsum_eq_finsetSum_of_support_subset g (s := Finset.univ)
          (by intro x hx; simp)
      _ ≤ ∑ x : Q, ‖g x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Q, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg x
      _ = (Fintype.card Q : ℝ) := by simp
      _ = (Ideal.absNorm c.1 : ℝ) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let q : ℝ := Ideal.absNorm c.1
  have hq : 0 < q := Nat.cast_pos.mpr hqpos
  have hscale : 0 ≤ q ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hq.le _
  have hgammaEq : gamma D S A 2 c.1 (cgen R c) =
      ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ᶠ x : Q, g x := by
    simp [gamma, q, g, I, a, cgen, Q, hqpos.ne']
  rw [hgammaEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale]
  calc
    q ^ (-(1 / 2 : ℝ)) * ‖∑ᶠ x : Q, g x‖ ≤
        q ^ (-(1 / 2 : ℝ)) * q := mul_le_mul_of_nonneg_left (by simpa [q] using hsum) hscale
    _ = q ^ ((1 : ℝ) / 2) := by
      calc
        q ^ (-(1 / 2 : ℝ)) * q = q ^ (-(1 / 2 : ℝ)) * q ^ (1 : ℝ) := by
          congr 1
          exact (Real.rpow_one q).symm
        _ = q ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hq]
        _ = q ^ ((1 : ℝ) / 2) := by congr 1 <;> ring
    _ = qI c.1 ^ ((1 : ℝ) / 2) := by simp [q, qI]

theorem poissonAux_po_qI_ext_pos (I : S.ExtIdeal) : 0 < qI I.1 := by
  unfold qI
  have h := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
      simpa [Ideal.zero_eq_bot] using I.2.1)⟩
  exact_mod_cast h

theorem poissonAux_po_qI_sqf_pos (c : S.SqfExtIdeal) : 0 < qI c.1 := by
  unfold qI
  have h := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨c.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
      simpa [Ideal.zero_eq_bot] using c.2.1.1)⟩
  exact_mod_cast h

theorem poissonAux_po_ideal_norm_pos (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < qI I := by
  unfold qI
  have h := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hI)⟩
  exact_mod_cast h

theorem poissonAux_po_qI_ext_ge_one (I : S.ExtIdeal) : 1 ≤ qI I.1 := by
  unfold qI
  have hpos : 0 < Ideal.absNorm I.1 :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
        simpa [Ideal.zero_eq_bot] using I.2.1)⟩
  have hNat : 1 ≤ Ideal.absNorm I.1 := Nat.one_le_iff_ne_zero.mpr hpos.ne'
  exact_mod_cast hNat

theorem poissonAux_po_HeckeChar_idealValue_norm_le_one (χ : HeckeChar F)
    (hχ : ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1) (I : Ideal (𝓞 F)) :
    ‖χ.idealValue I‖ ≤ 1 := by
  classical
  unfold HeckeChar.idealValue
  apply poissonAux_po_multiset_map_prod_norm_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · unfold HeckeChar.primeValue
    split_ifs with hUnram
    · have hχ' := hχ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F ⟨P, h.1, h.2⟩
        (toLoc ⟨P, h.1, h.2⟩ (Units.mk0 (unif ⟨P, h.1, h.2⟩)
          (unif_ne_zero ⟨P, h.1, h.2⟩))))
      have hnorm : ‖((χ.loc ⟨P, h.1, h.2⟩
          (toLoc ⟨P, h.1, h.2⟩ (Units.mk0 (unif ⟨P, h.1, h.2⟩)
            (unif_ne_zero ⟨P, h.1, h.2⟩))) : ℂˣ) : ℂ)‖ = 1 := by
        simpa [HeckeChar.loc] using hχ'
      simpa [h, HeckeChar.primeValue, hUnram] using hnorm.le
    · simp [h, hUnram]
  · simp [h]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
