import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.EndpointRayLocal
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

theorem liftedRayChar_primeValue_eq
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η)
    (v : FinPlace (CyclotomicField n ℚ)) (hv : v ∉ d.S.Sf) :
    charValue (liftedRayChar d) v.asIdeal = charValue η v.asIdeal := by
  classical
  let mS := enlargedModulus d
  have hsup : mS.finitePart.support = d.S.Sf := enlargedModulus_support d
  have hvM : v ∉ m.finitePart.support := fun h => hv (d.modulusSupport_subset h)
  have hcopM : Hecke.IsCoprimeTo m v.asIdeal := by
    refine ⟨v.ne_bot, ?_⟩
    change ∀ w, w ∈ m.finitePart.support →
      FractionalIdeal.count _ w
        ((Hecke.idealUnit v.asIdeal v.ne_bot : NumberFieldFractionalIdealGroup _ ) :
          FractionalIdeal (nonZeroDivisors (𝓞 (CyclotomicField n ℚ))) (CyclotomicField n ℚ)) = 0
    intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hv (d.modulusSupport_subset hw)
    simpa [Hecke.idealUnit] using
      (FractionalIdeal.count_maximal_coprime (CyclotomicField n ℚ) w (Ne.symm hwv))
  have hcopS : Hecke.IsCoprimeTo mS v.asIdeal :=
    (heckeCoprime_iff_isPrimeTo mS v.asIdeal v.ne_bot).2 (by
      rw [Ideal.isPrimeTo_iff]
      refine ⟨v.ne_bot, fun w hw hdiv => ?_⟩
      have hle : v.asIdeal ≤ w.asIdeal := Ideal.dvd_iff_le.mp hdiv
      have hEq : v.asIdeal = w.asIdeal :=
        v.isMaximal.eq_of_le w.isPrime.ne_top hle
      have hEq' : w = v := HeightOneSpectrum.ext hEq.symm
      subst w
      exact hv (by simpa [hsup] using hw))
  have hproj :
      rayClassProjection_local (modulus_le_enlarged d)
          (Hecke.rayClass mS v.asIdeal hcopS) =
        Hecke.rayClass m v.asIdeal hcopM := by
    simp [rayClassProjection_local, Hecke.rayClass, mS, hcopS, hcopM]
    rfl
  have hcopS' : Hecke.IsCoprimeTo (enlargedModulus d) v.asIdeal := by
    simpa [mS] using hcopS
  have hproj' : rayClassProjection_local (modulus_le_enlarged d)
        (Hecke.rayClass (enlargedModulus d) v.asIdeal hcopS') =
      Hecke.rayClass m v.asIdeal hcopM := by
    simpa [mS] using hproj
  simp only [liftedRayChar, Hecke.charValue, dif_pos hcopM, dif_pos hcopS',
    MonoidHom.comp_apply]
  rw [hproj']

theorem liftedRaySeries_eq_incompleteHeckeLSeries
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) {s : ℂ} (hs : 1 < s.re) :
    Hecke.LSeriesRay (liftedRayChar d) s =
      ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S d.χ s := by
  classical
  let f := heckeIdealWeight d.χ
  let Sset : Set (FinPlace (CyclotomicField n ℚ)) := d.S.Sf
  let fS := Hecke.EulerProduct.IdealArithmeticFunction.supportedPart f
    Ssetᶜ
  let mS := enlargedModulus d
  let ηS := liftedRayChar d
  have hsup : mS.finitePart.support = d.S.Sf := enlargedModulus_support d
  have hχS : ∀ v : FinPlace (CyclotomicField n ℚ), v ∉ mS.finitePart.support →
      d.χ.UnramifiedAt v ∧ d.χ.primeValue v = Hecke.charValue ηS v.asIdeal := by
    intro v hv
    have hvS : v ∉ d.S.Sf := by simpa [hsup] using hv
    have hvM : v ∉ m.finitePart.support :=
      fun h => hvS (d.modulusSupport_subset h)
    refine ⟨d.χ_unramified v hvS, ?_⟩
    calc
      d.χ.primeValue v = Hecke.charValue η v.asIdeal := (d.χ_prime v hvM).2
      _ = Hecke.charValue ηS v.asIdeal :=
        (liftedRayChar_primeValue_eq d v hvS).symm
  have hvalue (I : Ideal (𝓞 (CyclotomicField n ℚ))) (hI : I ≠ ⊥) :
      fS ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ = Hecke.charValue ηS I := by
    have hcop := heckeCoprime_iff_isPrimeTo mS I hI
    by_cases hc : Ideal.IsPrimeTo I Sset
    · have hcRay : Hecke.IsCoprimeTo mS I := hcop.mpr (by simpa [hsup] using hc)
      change Hecke.EulerProduct.IdealArithmeticFunction.supportedPart f Ssetᶜ
        ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ = _
      have hc' : Ideal.IsPrimeTo I (Ssetᶜ)ᶜ := by simpa using hc
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl
        hc']
      exact (ArtinPrimitiveRoots.Dictionary.idealValue_eq_charValue ηS d.χ hχS I hcRay)
    · have hcRay : ¬ Hecke.IsCoprimeTo mS I := by
        intro h
        exact hc (by simpa [hsup] using hcop.mp h)
      change Hecke.EulerProduct.IdealArithmeticFunction.supportedPart f Ssetᶜ
        ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ = _
      have hnc' : ¬ Ideal.IsPrimeTo I (Ssetᶜ)ᶜ := by simpa using hc
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_not_isPrimeTo_compl
        hnc']
      unfold Hecke.charValue
      split_ifs with hcop
      · exact False.elim (hcRay (by simpa [mS] using hcop))
      · rfl
  have hχsum := heckeIdealWeight_summable d.χ d.χ_finite hs
  have hχsumS := Hecke.EulerProduct.summable_idealTerm_supportedPart hχsum
    Ssetᶜ
  have hcoeff (N : ℕ) :
      Hecke.EulerProduct.normCoeff (CyclotomicField n ℚ) fS N = Hecke.coeff ηS N := by
    rw [Hecke.EulerProduct.normCoeff_eq_sum_normFiber]
    by_cases hN : N = 0
    · subst N
      rw [Hecke.EulerProduct.normFiber_zero]
      unfold Hecke.coeff
      simp only [Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro I hI
      have hnorm : Ideal.absNorm I = 0 := by
        simpa only [Set.mem_setOf_eq] using
          (Ideal.finite_setOfPred_absNorm_eq
            (S := 𝓞 (CyclotomicField n ℚ)) 0).mem_toFinset.mp hI
      have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hnorm
      subst I
      simp [Hecke.charValue, Hecke.IsCoprimeTo]
    · let F0 := Ideal.finite_setOfPred_absNorm_eq
        (S := 𝓞 (CyclotomicField n ℚ)) N
      change (∑ I ∈ Hecke.EulerProduct.normFiber (CyclotomicField n ℚ) N, fS I) =
        ∑ I ∈ F0.toFinset, Hecke.charValue ηS I
      refine Finset.sum_bij (fun I _ => (I : Ideal (𝓞 (CyclotomicField n ℚ)))) ?_ ?_ ?_ ?_
      · intro I hI
        exact F0.mem_toFinset.mpr
          ((Hecke.EulerProduct.mem_normFiber (CyclotomicField n ℚ)).mp hI)
      · intro I hI J hJ hEq
        exact Subtype.ext hEq
      · intro J hJ
        have hnorm : Ideal.absNorm J = N := by
          simpa only [Set.mem_setOf_eq] using F0.mem_toFinset.mp hJ
        have hJ0 : J ≠ ⊥ := by
          intro hJbot
          subst J
          simp at hnorm
          exact hN hnorm.symm
        refine ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩,
          (Hecke.EulerProduct.mem_normFiber (CyclotomicField n ℚ)).mpr hnorm, rfl⟩
      · intro I hI
        exact hvalue (I : Ideal (𝓞 (CyclotomicField n ℚ)))
          (nonZeroDivisors.coe_ne_zero I)
  have hcoeffFun :
      Hecke.EulerProduct.normCoeff (CyclotomicField n ℚ) fS = Hecke.coeff ηS :=
    funext hcoeff
  have hLcoeff : Hecke.LSeriesRay ηS s =
      LSeries
        (Hecke.EulerProduct.normCoeff (CyclotomicField n ℚ) fS) s := by
    unfold Hecke.LSeriesRay
    rw [← hcoeffFun]
  have hSupport : Function.support
      (fun I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ =>
        Hecke.EulerProduct.idealTerm fS s I) ⊆
      {I | Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset} := by
    intro I hI
    have hval : fS I ≠ 0 := by
      intro hzero
      apply hI
      simp [Hecke.EulerProduct.idealTerm, hzero]
    have hprime := Hecke.EulerProduct.IdealArithmeticFunction.isPrimeTo_compl_of_supportedPart_apply_ne_zero
      hval
    change Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset
    simpa using hprime
  have hsubtype :
      (∑' I : {I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ //
          Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset},
        Hecke.EulerProduct.idealTerm fS s I.1) =
      ∑' I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰,
        Hecke.EulerProduct.idealTerm fS s I :=
    tsum_subtype_eq_of_support_subset hSupport
  let T : Type := {I : Ideal (𝓞 (CyclotomicField n ℚ)) //
    I ≠ ⊥ ∧ ∀ v ∈ d.S.Sf, ¬ I ≤ v.asIdeal}
  let e : {I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ //
      Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset} ≃ T := {
    toFun := fun I => ⟨(I.1 : Ideal (𝓞 (CyclotomicField n ℚ))),
      ⟨nonZeroDivisors.coe_ne_zero I.1, fun v hv hle =>
        (Ideal.isPrimeTo_iff.mp I.2).2 v hv (Ideal.dvd_iff_le.mpr hle)⟩⟩
    invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩,
      (Ideal.isPrimeTo_iff).2 ⟨I.2.1, fun v hv hdiv =>
        I.2.2 v hv (Ideal.dvd_iff_le.mp hdiv)⟩⟩
    left_inv := by intro I; cases I; rfl
    right_inv := by intro I; cases I; rfl }
  let g : T → ℂ := fun I => d.χ.idealValue I.1 *
    ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
  have hterm (I : {I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ //
      Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset}) :
      g (e I) = Hecke.EulerProduct.idealTerm fS s I.1 := by
    have hcop' : Ideal.IsPrimeTo (I.1 : Ideal (𝓞 (CyclotomicField n ℚ)))
        (Ssetᶜ)ᶜ := by simpa only [compl_compl] using I.2
    have hfSχ : fS I.1 = d.χ.idealValue (I.1 : Ideal (𝓞 (CyclotomicField n ℚ))) := by
      change Hecke.EulerProduct.IdealArithmeticFunction.supportedPart
        (heckeIdealWeight d.χ) Ssetᶜ I.1 = _
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl hcop']
      rfl
    change d.χ.idealValue (I.1 : Ideal (𝓞 (CyclotomicField n ℚ)) ) *
        ((Ideal.absNorm (I.1 : Ideal (𝓞 (CyclotomicField n ℚ))) : ℕ) : ℂ) ^ (-s) =
      Hecke.EulerProduct.idealTerm fS s I.1
    rw [Hecke.EulerProduct.idealTerm_def, Complex.cpow_neg,
      ← div_eq_mul_inv, ← hfSχ]
  calc
    Hecke.LSeriesRay ηS s =
        LSeries
          (Hecke.EulerProduct.normCoeff (CyclotomicField n ℚ) fS) s := hLcoeff
    _ = ∑' I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰,
          Hecke.EulerProduct.idealTerm fS s I :=
        Hecke.EulerProduct.LSeries_normCoeff hχsumS
    _ = ∑' I : {I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ //
          Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset},
          Hecke.EulerProduct.idealTerm fS s I.1 := hsubtype.symm
    _ = ∑' I : T, g I := by
          calc
            _ = ∑' I : {I : (Ideal (𝓞 (CyclotomicField n ℚ)))⁰ //
                Ideal.IsPrimeTo (I : Ideal (𝓞 (CyclotomicField n ℚ))) Sset},
                g (e I) := tsum_congr fun I => (hterm I).symm
            _ = ∑' I : T, g I := Equiv.tsum_eq e g
    _ = ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S d.χ s := rfl


end ArtinPrimitiveRoots.Proofs.a2_zf_top
