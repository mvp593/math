import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.EndpointRayDeletion
import ArtinPrimitiveRoots.A2.Reflection.MissingSetup
import ArtinPrimitiveRoots.A2.Poisson.MissingPart004
import ArtinPrimitiveRoots.A2.Coherence
import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.SelfDualMeasure
import ArtinPrimitiveRoots.A1.AddCharExists
import ArtinPrimitiveRoots.Hecke.Dictionary
import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability
import ArtinPrimitiveRoots.A2.Proofs.QS_ANALYTIC.RNDict
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup

set_option autoImplicit false
set_option maxHeartbeats 800000

open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory
open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A2 ArtinPrimitiveRoots.Hecke
open ArtinPrimitiveRoots.A1.Theta
open scoped Classical nonZeroDivisors
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_zf_top

private theorem balancedChoices_nonempty
    {F : Type} [Field F] [NumberField F]
    {CE : ℕ} {condη : Ideal (𝓞 F)}
    (D : FieldData F) (S : SData F CE condη) (H : HilbertData F)
    (Bd : BData S H) : Nonempty (BalancedChoices D S H Bd) := by
  classical
  obtain ⟨K, hK, hKn, hgen⟩ := BData.exists_balanced D Bd
  let gen : S.ExtIdeal → Fˣ := fun I => Classical.choose (hgen I.1 I.2)
  have hgenSpec (I : S.ExtIdeal) :
      S.IsGen (gen I : F) I.1 ∧ Bd.Allowed (gen I) ∧
        S.diag (gen I : F) * S.ell D (idealNorm I.1)⁻¹ (by
          have hnorm : 0 < Ideal.absNorm I.1 :=
            Ideal.absNorm_pos_of_nonZeroDivisors
              ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
                (by simpa [Ideal.zero_eq_bot] using I.2.1)⟩
          have hnormR : 0 < (Ideal.absNorm I.1 : ℝ) := by exact_mod_cast hnorm
          exact inv_pos.mpr (by simpa [idealNorm] using hnormR)) ∈ K := by
    have hspec := Classical.choose_spec (hgen I.1 I.2)
    exact ⟨hspec.1, hspec.2.1, by simpa [idealNorm] using hspec.2.2⟩
  exact ⟨{
    Kbal := K
    Kbal_compact := hK
    Kbal_normOne := hKn
    gen := gen
    gen_spec := fun I => ⟨(hgenSpec I).1, (hgenSpec I).2.1⟩
    gen_balanced := fun I => (hgenSpec I).2.2 }⟩

theorem endpointAssemblyData_nonempty
    (n : ℕ) [NeZero n] (h12 : 12 ∣ n)
    (m : RayClassModulus (CyclotomicField n ℚ))
    (η : RayClassGroup m →* ℂˣ) :
    Nonempty (EndpointAssemblyData n h12 m η) := by
  classical
  obtain ⟨C, Q0, hC, hQ0, hAbsolute⟩ := po_H_local_bounds_absolute
  obtain ⟨Q1, hQ01, hQdecay⟩ := po_H_cutoff_from_constants C Q0
  let v0 : InfinitePlace (CyclotomicField n ℚ) := Classical.choice inferInstance
  let D : FieldData (CyclotomicField n ℚ) := cyclotomicFieldData n h12 v0.embedding
  let cond : Ideal (𝓞 (CyclotomicField n ℚ)) := modulusIdeal m
  have hcond : cond ≠ ⊥ := by exact modulusIdeal_ne_bot m
  let S : SData (CyclotomicField n ℚ) Q1 cond :=
    Classical.choice (SData.nonempty Q1 cond hcond)
  let H : HilbertData (CyclotomicField n ℚ) := Classical.choice (HilbertData.nonempty D)
  let Bd : BData S H := Classical.choice (BData.nonempty D S H)
  let bc : BalancedChoices D S H Bd := Classical.choice (balancedChoices_nonempty D S H Bd)
  let A : AddCharData (CyclotomicField n ℚ) := Classical.choice (AddCharData.nonempty D)
  obtain ⟨χ, hχfinite, hχcond, hχprime⟩ :=
    ArtinPrimitiveRoots.Dictionary.exists_heckeChar_of_rayClass m η
  have hModSupport : m.finitePart.support ⊆ S.Sf := by
    intro v hv
    have hpow : modulusIdeal m ≤ v.asIdeal ^ m.finitePart v := by
      change (∏ w ∈ m.finitePart.support, w.asIdeal ^ m.finitePart w) ≤ _
      exact (Ideal.prod_le_inf (s := m.finitePart.support)
        (f := fun w => w.asIdeal ^ m.finitePart w)).trans (Finset.inf_le hv)
    have hpos : 0 < m.finitePart v :=
      Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    have hvdiv : modulusIdeal m ≤ v.asIdeal :=
      hpow.trans (Ideal.pow_le_self (Nat.ne_of_gt hpos))
    exact S.cond_mem v (by simpa [cond] using hvdiv)
  have hχunram : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ S.Sf → χ.UnramifiedAt v := by
    intro v hvS
    have hvmod : v ∉ m.finitePart.support := fun h => hvS (hModSupport h)
    exact (hχprime v hvmod).1
  obtain ⟨Λ, G, hGfinite, hΛunit, hΛangular, hθB, hGaussData⟩ :=
    ArtinPrimitiveRoots.A1.gauss_characters D S A H Bd
  have hΛunram : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ S.Sf → Λ.UnramifiedAt v := by
    intro v hv
    exact (hGaussData v hv).1
  have hGunram : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ S.Sf → G.UnramifiedAt v := by
    intro v hv
    exact (hGaussData v hv).2.1
  have hGauss : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ S.Sf →
      ∀ p : (CyclotomicField n ℚ)ˣ, S.IsGen (p : CyclotomicField n ℚ) v.asIdeal →
        Bd.Allowed p →
        gamma D S A 1 v.asIdeal (p : CyclotomicField n ℚ) *
          gamma D S A 2 v.asIdeal (p : CyclotomicField n ℚ) =
            -(Λ.primeValue v * G.primeValue v) := by
    intro v hv p hpgen hpAllowed
    exact ((hGaussData v hv).2.2 p hpgen hpAllowed).2.2
  have hGaussFull : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ S.Sf →
      Λ.UnramifiedAt v ∧ G.UnramifiedAt v ∧
        ∀ p : (CyclotomicField n ℚ)ˣ, S.IsGen (p : CyclotomicField n ℚ) v.asIdeal →
          Bd.Allowed p →
            gamma D S A 1 v.asIdeal (p : CyclotomicField n ℚ) *
              gamma D S A 2 v.asIdeal (p : CyclotomicField n ℚ) =
                -(Λ.primeValue v * G.primeValue v) := by
    intro v hv
    exact ⟨hΛunram v hv, hGunram v hv, fun p hpgen hpAllowed =>
      hGauss v hv p hpgen hpAllowed⟩
  have hVartheta := ArtinPrimitiveRoots.A1.vartheta_S D S A H Bd χ Λ G
    hχunram hΛunram hGunram hχfinite hGfinite hΛunit hΛangular hGauss
  obtain ⟨R⟩ := ArtinPrimitiveRoots.A2.reflectionSetup_exists D S H Bd A bc
    (fun v => Classical.choice (LocHaar.nonempty v)) v0 χ Λ G hχfinite hχunram
      hΛunit hΛangular hGfinite hGaussFull
  let μ : ∀ v : FinPlace (CyclotomicField n ℚ), LocHaar v :=
    fun v => Classical.choice (LocHaar.nonempty v)
  let U : FrequencyData S D χ :=
    Classical.choice (FrequencyData.nonempty S D χ hχfinite)
  haveI : IsTotallyComplex (CyclotomicField n ℚ) := D.isTotallyComplex
  let HA : HeckeAnalysis (CyclotomicField n ℚ) :=
    Classical.choice (ArtinPrimitiveRoots.A2.heckeAnalysis_exists _)
  let HC : EulerCorrection R χ U := canonicalEulerCorrection R χ U
  let sd : S.SelfDualMeasure A := Classical.choice
    (sDataSelfDualMeasure_exists D S A μ)
  obtain ⟨W, hWeightSpec⟩ := (po_weights_exist R sd).1
  have hEuler : EulerHypotheses R χ := by
    refine ⟨hχfinite, hχunram, ?_⟩
    intro v hv
    let I : S.ExtIdeal := R.exterior.prime v hv
    have hI : I.1 = v.asIdeal := R.exterior.prime_val v hv
    have hgen := bc.gen_spec I
    have hgen' : S.IsGen (bc.gen I : CyclotomicField n ℚ) v.asIdeal := by
      rw [← hI]
      exact hgen.1
    have hp : primeGen R v = bc.gen I := by simp [primeGen, hv, I]
    simpa [hp] using hVartheta.2.2.2 v hv (bc.gen I) hgen' hgen.2
  have hBound := hAbsolute (CyclotomicField n ℚ) Q1 cond D S H Bd A
    (vartheta Λ G χ) bc μ v0 R χ U hEuler
  have hLocalSmall := ArtinPrimitiveRoots.A2.po_H_principal_cutoff R χ U C Q0 Q1
    hEuler hBound hQ01 (Nat.le_refl Q1) hQdecay
  let split : GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A)
      (ϑ := vartheta Λ G χ) χ := gaussSplit_of_data χ Λ G hχfinite hχunram
        hΛunit hΛangular hGfinite hGaussFull
  have hInputs := principal_mellin_inputs R sd W χ U HA HC
    split hEuler hLocalSmall hWeightSpec
  exact ⟨{
    CE := Q1
    D := D
    S := S
    H := H
    Bd := Bd
    bc := bc
    A := A
    v0 := v0
    μ := μ
    χ := χ
    χ_finite := hχfinite
    χ_conductor := hχcond
    χ_prime := hχprime
    modulusSupport_subset := hModSupport
    χ_unramified := hχunram
    Λ := Λ
    G := G
    G_finite := hGfinite
    Λ_unitary := hΛunit
    Λ_angular := hΛangular
    gauss := hGauss
    R := R
    U := U
    HA := HA
    HC := HC
    sd := sd
    W := W
    split := split
    euler := hEuler
    localSmall := hLocalSmall
    weightSpec := hWeightSpec
    inputs := hInputs }⟩

theorem thm_hecke_zero_free_assembly
    (n : ℕ) [NeZero n] (h12 : 12 ∣ n)
    (m : RayClassModulus (CyclotomicField n ℚ))
    (η : RayClassGroup m →* ℂˣ) (Λ : ℂ → ℂ)
    (hΛ : DifferentiableOn ℂ Λ
      ({s : ℂ | 1 - a2Delta0 < s.re} \ {s | η = 1 ∧ s = 1}))
    (hL : ∀ s : ℂ, 1 < s.re → Λ s = Hecke.LSeriesRay η s) :
    ∀ s : ℂ, 1 - a2Delta0 < s.re → (η ≠ 1 ∨ s ≠ 1) → Λ s ≠ 0 := by
  classical
  obtain ⟨d⟩ := endpointAssemblyData_nonempty n h12 m η
  let RD := rayDeletion_from_context d
  exact ArtinPrimitiveRoots.A2.boundary_from_mellin
    ArtinPrimitiveRoots.A2.mellin_identification_narrow n h12 d.χ m η d.HA
    (Heta d.R d.χ d.U d.HC) d.inputs RD Λ hΛ hL

end ArtinPrimitiveRoots.Proofs.a2_zf_top
