import ArtinPrimitiveRoots.A2.Poisson.MissingProbeLow
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart024
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart041
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart044

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

variable (ZD : ZeroDensityData η U HA)
variable (DE : DyadEnumeration η U)
/-- `zf:probe-asymptotic`, 06:647–681, for the actual probe and exact principal scalar. The
corrected probe-low route consumes the split Gauss data from `sol-gate-a2b`. -/
theorem zf_probe_asymptotic
    (hSplit : GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η) :
  EulerHypotheses R η → (∀ v hv p, eulerNeighborhood p →
    ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) → WeightSpec R sd W → ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z, Z0 ≤ Z →
  ‖probe R W (Z ^ a) (Z ^ b) Z - principalConstant R sd W HA * principalSignal R η U HA HC Z‖ ≤
    C * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) := by
  intro hEuler hloc hWeight
  obtain ⟨hqsum, hCountable, hDE, hPart⟩ := zeroFreeAux_frequency_absolute_dyads (η := η) (U := U)
  obtain ⟨DE⟩ := hDE
  obtain ⟨Cr, Zr, hCr, hZr, hRows⟩ := zf_row_sum
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (DE := DE) hEuler
  obtain ⟨hc0, Cp, Zp, hCp, hZp, hPrincipal⟩ := zf_principal_row
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (HA := HA) (HC := HC)
      hEuler hloc hWeight
  let Z0 : ℝ := max Zp Zr
  refine ⟨2 * Cp + Cr, Z0, by linarith, hZp.trans (le_max_left _ _), ?_⟩
  intro Z hZ
  have hZZp : Zp ≤ Z := (le_max_left _ _).trans hZ
  have hZZr : Zr ≤ Z := (le_max_right _ _).trans hZ
  have hZ2 : 2 ≤ Z := hZp.trans hZZp
  have hZ1 : 1 ≤ Z := by linarith
  have hp := hPrincipal Z hZZp
  have hr := (hRows Z hZZr).2
  have hExact := zeroFreeAux_probe_eq_principal_add_dyads
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (HA := HA) (HC := HC)
      (DE := DE) hEuler hWeight Z hZ2
  have hSubtract : probe R W (Z ^ a) (Z ^ b) Z -
      principalConstant R sd W HA * principalSignal R η U HA HC Z =
        principalRw R sd W η U HA HC Z + principalRz R sd W η U HA HC Z +
          ∑' j : ℕ, nonprincipalDyad R sd W η U DE ((2 : ℝ) ^ j) Z := by
    rw [hExact, hp.1]
    ring
  have hPower : Z ^ ((7 / 15 - 5 / 10000 : ℝ)) ≤
      Z ^ ((7 / 15 - 4 / 10000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
  rw [hSubtract]
  calc
    _ ≤ ‖principalRw R sd W η U HA HC Z‖ + ‖principalRz R sd W η U HA HC Z‖ +
        ‖∑' j : ℕ, nonprincipalDyad R sd W η U DE ((2 : ℝ) ^ j) Z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ Cp * Z ^ ((7 / 15 - 5 / 10000 : ℝ)) +
        Cp * Z ^ ((7 / 15 - 5 / 10000 : ℝ)) + Cr * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) :=
      add_le_add (add_le_add hp.2.1 hp.2.2) hr
    _ ≤ Cp * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) +
        Cp * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) + Cr * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hPower hCp.le)
        (mul_le_mul_of_nonneg_left hPower hCp.le)) (le_refl _)
    _ = _ := by ring
include U in
theorem zeroFreeAux_principalLS_half_plane_inputs (hEuler : EulerHypotheses R η) :
    DifferentiableOn ℂ (HA.LS S η) {s : ℂ | 1 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → HA.LS S η s ≠ 0) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖(HA.LS S η s)⁻¹‖ ≤ B := by
  have hcomplete : DifferentiableOn ℂ (HA.L η) {s : ℂ | 1 < s.re} := by
    by_cases hη1 : η = 1
    · subst η
      apply HA.2.2.2.1.mono
      intro s hs
      change 1 < s.re at hs
      change s ≠ 1
      intro hEq
      have hRe := congrArg Complex.re hEq
      norm_num at hRe
      linarith
    · obtain ⟨C, hC⟩ := HA.2.2.1 η hEuler.1 hη1
      have hEq : C.value = HA.L η := hC
      rw [← hEq]
      exact C.differentiable.differentiableOn.mono fun s hs => Set.mem_univ s
  have hdiff : DifferentiableOn ℂ (HA.LS S η) {s : ℂ | 1 < s.re} := by
    unfold HeckeAnalysis.LS
    exact hcomplete.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) η).differentiableOn
  obtain ⟨f, hf⟩ := U.omega_primitive U.one
  have hωη : U.omega U.one = η := by
    rw [U.omega_induces_twist, U.kummer_one]
    apply ContinuousMonoidHom.ext
    intro x
    change η x * ((1 : ℂˣ)⁻¹) = η x
    simp
  rw [hωη] at hf
  obtain ⟨m, ψ, hmod, hseries⟩ :=
    zeroFreeAux_primitive_heckeLSeries_eq_ray η hEuler.1 f hf
  have hraw (s : ℂ) (hs : 1 < s.re) : HA.L η s = Hecke.LSeriesRay ψ s :=
    (HA.2.1 η s hs).trans (hseries s hs)
  have hfactor (s : ℂ) (hs : 1 < s.re) (v : FinPlace F) :
      1 - η.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) _
    have hlt : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    have hnorm : ‖η.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      calc
        _ = ‖η.primeValue v‖ * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (zeroFreeAux_primeValue_norm_le_one η hEuler.1 v) (norm_nonneg _)
        _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by rw [one_mul, hpow]
        _ < 1 := hlt
    intro hzero
    have heq := sub_eq_zero.mp hzero
    have heqnorm := congrArg norm heq
    simp only [norm_one] at heqnorm
    linarith
  have hnonzero (s : ℂ) (hs : 1 < s.re) : HA.LS S η s ≠ 0 := by
    unfold HeckeAnalysis.LS
    apply mul_ne_zero
    · rw [hraw s hs]
      exact (Hecke.norm_LSeriesRay_le ψ hs).2.1
    · exact Finset.prod_ne_zero_iff.mpr fun v hv => hfactor s hs v
  let ψ0 : ClassFieldTheory.RayClassGroup
      (⟨0, ∅⟩ : ClassFieldTheory.RayClassModulus F) →* ℂˣ := 1
  let Cζ : ℝ := ∑' n : ℕ, ‖LSeries.term (Hecke.coeff ψ0) (2 : ℂ) n‖
  have hCζ : 0 ≤ Cζ := tsum_nonneg fun n => norm_nonneg _
  have hζbound (σ : ℝ) (hσ : 2 ≤ σ) : (NumberField.dedekindZeta F σ).re ≤ Cζ := by
    have hσ1 : 1 < (σ : ℂ).re := by simpa using lt_of_lt_of_le (by norm_num) hσ
    have hsum2 := (Hecke.LSeriesSummable_coeff (K := F) ψ0 (s := (2 : ℂ)) (by norm_num)).norm
    have hsumσ := (Hecke.LSeriesSummable_coeff (K := F) ψ0 (s := (σ : ℂ)) hσ1).norm
    calc
      (NumberField.dedekindZeta F σ).re ≤ ‖NumberField.dedekindZeta F σ‖ := Complex.re_le_norm _
      _ = ‖Hecke.LSeriesRay ψ0 (σ : ℂ)‖ := by
        rw [Hecke.LSeriesRay_trivial_eq_dedekindZeta]
      _ ≤ ∑' n : ℕ, ‖LSeries.term (Hecke.coeff ψ0) (σ : ℂ) n‖ := norm_tsum_le_tsum_norm hsumσ
      _ ≤ Cζ := by
        apply hsumσ.tsum_le_tsum _ hsum2
        intro n
        exact LSeries.norm_term_le_of_re_le_re (Hecke.coeff ψ0) (by simpa using hσ) n
  obtain ⟨hCF, hFbound⟩ := zeroFreeAux_omittedEulerFactors_inv_bound (S := S) η hEuler.1
  refine ⟨hdiff, hnonzero, Cζ * zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1,
    by positivity, ?_⟩
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have hsδ : 1 + δ1 ≤ s.re :=
    (by norm_num [δ1] : 1 + δ1 ≤ (2 : ℝ)).trans hs
  have hfactorInv := (hFbound s hsδ).2
  have hRayInv : ‖(Hecke.LSeriesRay ψ s)⁻¹‖ ≤ Cζ :=
    (Hecke.norm_LSeriesRay_le ψ hs1).2.2.trans (hζbound s.re hs)
  have hLSfactor : HA.LS S η s = Hecke.LSeriesRay ψ s *
      ∏ v ∈ S.Sf, (1 - η.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    unfold HeckeAnalysis.LS
    rw [hraw s hs1]
  calc
    ‖(HA.LS S η s)⁻¹‖ = ‖(Hecke.LSeriesRay ψ s)⁻¹‖ *
        ‖(∏ v ∈ S.Sf, (1 - η.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ := by
      rw [hLSfactor, mul_inv, norm_mul]
    _ ≤ Cζ * zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) :=
      mul_le_mul hRayInv hfactorInv (norm_nonneg _) hCζ
    _ ≤ Cζ * zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1 := by linarith

/-- `zf:f-bounds`, 06:682–707. Both endpoints and continuity are included. The corrected
`prop:probe-low` dependency carries `GaussSplit` (`sol-gate-a2b`). -/
theorem zf_f_bounds
    (hSplit : GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η) :
  EulerHypotheses R η → (∀ v hv p, eulerNeighborhood p →
    ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) → WeightSpec R sd W →
  ContinuousOn (principalSignal R η U HA HC) (Set.Ioi 0) ∧
  (∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z, Z0 ≤ Z →
    ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ ((7 / 15 - 1 / 20000 : ℝ))) ∧
  ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∀ Z, 0 < Z → Z ≤ 1 →
    ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ A0 := by
  intro hEuler hloc hWeight
  have hH := po_H_eta_properties (R := R) (η := η) (U := U) (HC := HC) hEuler hloc
  have hHdiff : DifferentiableOn ℂ (Heta R η U HC) {s : ℂ | 998 / 1000 < s.re} :=
    hH.1.mono (by intro s hs; change 998 / 1000 < s.re at hs; change 998 / 1000 - 1 / 100000 < s.re; linarith)
  obtain ⟨BH, hBH, hHbound⟩ := hH.2.2
  have hHb : ∃ B : ℝ, ∀ s : ℂ, 998 / 1000 < s.re → ‖Heta R η U HC s‖ ≤ B :=
    ⟨BH, fun s hs => hHbound s (by linarith)⟩
  have hL := zeroFreeAux_principalLS_half_plane_inputs (R := R) (η := η) (U := U) (HA := HA) hEuler
  obtain ⟨BL, hBL, hLbound⟩ := hL.2.2
  have hLb : ∃ B : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖(HA.LS S η s)⁻¹‖ ≤ B := ⟨BL, hLbound⟩
  have hcont : ContinuousOn (principalSignal R η U HA HC) (Set.Ioi 0) :=
    fEta_continuousOn_of_bounds _ _ hHdiff hL.1 hL.2.1 hHb hLb
  have hsmall : ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∀ Z,
      0 < Z → Z ≤ 1 → ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ A0 :=
    ArtinPrimitiveRoots.Proofs.a2_pasym_sol.fEta_small_bounds_of_bounds
      _ _ hHdiff hL.1 hL.2.1 hHb hLb
  have hc0 : principalConstant R sd W HA ≠ 0 :=
    (zf_principal_row (R := R) (sd := sd) (W := W) (η := η) (U := U)
      (HA := HA) (HC := HC) hEuler hloc hWeight).1
  have hc0norm : 0 < ‖principalConstant R sd W HA‖ := norm_pos_iff.mpr hc0
  obtain ⟨CL, hCL, hLow⟩ := prop_probe_low (R := R) (W := W) η hSplit
    (1 / 100000) (by norm_num)
  obtain ⟨CErr, Z0, hCErr, hZ0, hErr⟩ :=
    zf_probe_asymptotic (R := R) (sd := sd) (W := W) (η := η) (U := U)
      (HA := HA) (HC := HC) hSplit hEuler hloc hWeight
  have hlarge : ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z, Z0 ≤ Z →
      ‖principalSignal R η U HA HC Z‖ ≤ C * Z ^ ((7 / 15 - 1 / 20000 : ℝ)) := by
    refine ⟨(CL + CErr) / ‖principalConstant R sd W HA‖, Z0,
      div_pos (add_pos hCL hCErr) hc0norm, hZ0, ?_⟩
    intro Z hZ
    have hZ2 : 2 ≤ Z := hZ0.trans hZ
    have hZ1 : 1 ≤ Z := (by norm_num : (1 : ℝ) ≤ 2).trans hZ2
    have hLowPower : Z ^ ((933 / 2000 : ℝ) + 1 / 100000) ≤
        Z ^ ((7 / 15 - 1 / 20000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    have hErrPower : Z ^ ((7 / 15 - 4 / 10000 : ℝ)) ≤
        Z ^ ((7 / 15 - 1 / 20000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    have hprod : ‖principalConstant R sd W HA‖ * ‖principalSignal R η U HA HC Z‖ ≤
        (CL + CErr) * Z ^ ((7 / 15 - 1 / 20000 : ℝ)) := by
      calc
        _ = ‖principalConstant R sd W HA * principalSignal R η U HA HC Z‖ :=
          (norm_mul _ _).symm
        _ ≤ ‖probe R W (Z ^ a) (Z ^ b) Z‖ +
            ‖probe R W (Z ^ a) (Z ^ b) Z -
              principalConstant R sd W HA * principalSignal R η U HA HC Z‖ := by
          exact norm_le_insert (probe R W (Z ^ a) (Z ^ b) Z)
            (principalConstant R sd W HA * principalSignal R η U HA HC Z)
        _ ≤ CL * Z ^ ((933 / 2000 : ℝ) + 1 / 100000) +
            CErr * Z ^ ((7 / 15 - 4 / 10000 : ℝ)) :=
          add_le_add (hLow Z hZ2) (hErr Z hZ)
        _ ≤ CL * Z ^ ((7 / 15 - 1 / 20000 : ℝ)) +
            CErr * Z ^ ((7 / 15 - 1 / 20000 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hLowPower hCL.le)
            (mul_le_mul_of_nonneg_left hErrPower hCErr.le)
        _ = _ := by ring
    have hdiv : ‖principalSignal R η U HA HC Z‖ ≤
        ((CL + CErr) * Z ^ ((7 / 15 - 1 / 20000 : ℝ))) /
          ‖principalConstant R sd W HA‖ :=
      (le_div_iff₀ hc0norm).2 (by simpa only [mul_comm] using hprod)
    calc
      ‖principalSignal R η U HA HC Z‖ ≤
          ((CL + CErr) * Z ^ ((7 / 15 - 1 / 20000 : ℝ))) /
            ‖principalConstant R sd W HA‖ := hdiv
      _ = _ := by ring
  exact ⟨hcont, hlarge, hsmall⟩

end ZeroFree

end ArtinPrimitiveRoots.A2
