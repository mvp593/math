import ArtinPrimitiveRoots.Hecke.Elementary.EulerProduct.Analytic
import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability
import ArtinPrimitiveRoots.A2.ZeroFree.MissingEulerFactors
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart048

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

section DensityCoherence
variable {D : FieldData F} {S : SData F CE condη} (η : HeckeChar F)
  (fd : FrequencyData S D η) (HA : HeckeAnalysis F)

section A2DeletionProofs
open ClassFieldTheory
open scoped nonZeroDivisors
theorem zeroFreeAux_a2del_idealValue_prime (χ : HeckeChar F) (v : FinPlace F) :
    χ.idealValue v.asIdeal = χ.primeValue v := by
  classical
  have hirr : Irreducible v.asIdeal :=
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  unfold HeckeChar.idealValue
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
    normalize_eq]
  simp [v.isPrime, v.ne_bot]

theorem zeroFreeAux_a2del_idealValue_eq_charValue
    (χ : HeckeChar F) (f : Ideal (𝓞 F))
    (hf : IsPrimitiveConductor χ f)
    {m : RayClassModulus F} (ψ : RayClassGroup m →* ℂˣ)
    (hmod : ArtinPrimitiveRoots.Dictionary.modulusIdeal m = f)
    (hprime : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal = χ.primeValue v) :
    ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      χ.idealValue I = ArtinPrimitiveRoots.Hecke.charValue ψ I := by
  intro I hI
  by_cases hc : ArtinPrimitiveRoots.Hecke.IsCoprimeTo m I
  · have hprimeFull : ∀ v : FinPlace F, v ∉ m.finitePart.support →
        χ.UnramifiedAt v ∧ χ.primeValue v =
          ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal := by
      intro v hv
      have hexp : A1.idealExp v f = 0 := by
        rw [← hmod, ArtinPrimitiveRoots.Dictionary.idealExp_modulusIdeal]
        exact Finsupp.notMem_support_iff.mp hv
      exact ⟨zeroFreeAux_a2del_unramified_of_conductorDvd χ f hf.2.1 v hexp,
        (hprime v hv).symm⟩
    exact ArtinPrimitiveRoots.Dictionary.idealValue_eq_charValue ψ χ hprimeFull I hc
  · have hex : ∃ v ∈ m.finitePart.support, v.asIdeal ∣ I := by
      by_contra hnot
      push_neg at hnot
      apply hc
      refine ⟨hI, ?_⟩
      intro v hv
      change FractionalIdeal.count F v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
      rw [FractionalIdeal.count_coe F v hI]
      have hcnt := (Associates.count_ne_zero_iff_dvd hI v.irreducible).not.mpr
        (hnot v hv)
      push_neg at hcnt
      exact_mod_cast hcnt
    obtain ⟨v, hv, hdiv⟩ := hex
    have hdivf : v.asIdeal ∣ f := by
      have hdivm := zeroFreeAux_a2del_modulusSupport_divides m v hv
      rw [hmod] at hdivm
      exact hdivm
    have hzero := qs_idealValue_eq_zero_of_conductor_M0 χ f hf
      v.asIdeal I v.isPrime v.ne_bot hdivf hI hdiv
    have hchar : ArtinPrimitiveRoots.Hecke.charValue ψ I = 0 := by
      simp [ArtinPrimitiveRoots.Hecke.charValue, hc]
    rw [hzero, hchar]

theorem zeroFreeAux_a2del_norm_multiset_map_prod_le_one
    {α : Type*} (s : Multiset α) (g : α → ℂ)
    (hg : ∀ a ∈ s, ‖g a‖ ≤ 1) : ‖(s.map g).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hg a (by simp)) (norm_nonneg _)
        (ih fun x hx => hg x (Multiset.mem_cons_of_mem hx))

theorem zeroFreeAux_a2del_idealValue_norm_le_one
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (I : Ideal (𝓞 F)) :
    ‖χ.idealValue I‖ ≤ 1 := by
  unfold HeckeChar.idealValue
  apply zeroFreeAux_a2del_norm_multiset_map_prod_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using zeroFreeAux_primeValue_norm_le_one χ hχ ⟨P, h.1, h.2⟩
  · simp [h]

noncomputable def zeroFreeAux_a2del_heckeIdealWeight (χ : HeckeChar F) :
    Hecke.EulerProduct.IdealArithmeticFunction F :=
  fun I => χ.idealValue (I : Ideal (𝓞 F))

theorem zeroFreeAux_a2del_heckeIdealWeight_summable
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) {s : ℂ} (hs : 1 < s.re) :
    Summable (Hecke.EulerProduct.idealTerm (zeroFreeAux_a2del_heckeIdealWeight χ) s) := by
  let f := zeroFreeAux_a2del_heckeIdealWeight χ
  have hbase : Summable (fun I : (Ideal (𝓞 F))⁰ =>
      Hecke.idealNormRpowTerm s.re (I : Ideal (𝓞 F))) := by
    have h := (Hecke.summable_idealNormRpow (K := F) hs).comp_injective
      (i := fun I : (Ideal (𝓞 F))⁰ => (I : Ideal (𝓞 F))) Subtype.val_injective
    convert h using 1
    funext I
    rfl
  have hnorm : Summable (fun I : (Ideal (𝓞 F))⁰ =>
      ‖Hecke.EulerProduct.idealTerm f s I‖) := by
    refine Summable.of_nonneg_of_le (by intro I; positivity) ?_ hbase
    intro I
    rw [Hecke.EulerProduct.norm_idealTerm]
    have hNpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    have hNne : Ideal.absNorm (I : Ideal (𝓞 F)) ≠ 0 :=
      (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
    have hcoeff := zeroFreeAux_a2del_idealValue_norm_le_one χ hχ (I : Ideal (𝓞 F))
    calc
      _ ≤ 1 / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ s.re := by
        exact div_le_div_of_nonneg_right hcoeff (by positivity)
      _ = Hecke.idealNormRpowTerm s.re (I : Ideal (𝓞 F)) := by
        simp [Hecke.idealNormRpowTerm, hNne, Real.rpow_neg (le_of_lt hNpos)]
  exact Summable.of_norm hnorm

theorem zeroFreeAux_a2del_incompleteRaySeries_eq_incompleteHeckeLSeries
    (S : SData F CE condη) (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    {m : RayClassModulus F} (ψ : RayClassGroup m →* ℂˣ)
    (hvalue : ∀ I : (Ideal (𝓞 F))⁰,
      Hecke.EulerProduct.IdealArithmeticFunction.supportedPart
        (zeroFreeAux_a2del_heckeIdealWeight χ) ((S.Sf : Set (FinPlace F))ᶜ) I =
          ArtinPrimitiveRoots.Hecke.charValue ψ (I : Ideal (𝓞 F)))
    {s : ℂ} (hs : 1 < s.re) :
    ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s = incompleteHeckeLSeries S χ s := by
  classical
  let f := zeroFreeAux_a2del_heckeIdealWeight χ
  let Sset : Set (FinPlace F) := S.Sf
  let fS := Hecke.EulerProduct.IdealArithmeticFunction.supportedPart f Ssetᶜ
  have hvalue' : ∀ I : (Ideal (𝓞 F))⁰,
      fS I = ArtinPrimitiveRoots.Hecke.charValue ψ (I : Ideal (𝓞 F)) := hvalue
  have hχsum := zeroFreeAux_a2del_heckeIdealWeight_summable χ hχ hs
  have hχsumS := Hecke.EulerProduct.summable_idealTerm_supportedPart hχsum Ssetᶜ
  have hcoeff (N : ℕ) :
      Hecke.EulerProduct.normCoeff F fS N = ArtinPrimitiveRoots.Hecke.coeff ψ N := by
    rw [Hecke.EulerProduct.normCoeff_eq_sum_normFiber]
    by_cases hN : N = 0
    · subst N
      rw [Hecke.EulerProduct.normFiber_zero]
      unfold ArtinPrimitiveRoots.Hecke.coeff
      simp only [Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro I hI
      have hnorm : Ideal.absNorm I = 0 := by
        simpa only [Set.mem_setOf_eq] using
          (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) 0).mem_toFinset.mp hI
      have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hnorm
      subst I
      simp [ArtinPrimitiveRoots.Hecke.charValue, ArtinPrimitiveRoots.Hecke.IsCoprimeTo]
    · let F0 := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) N
      change (∑ I ∈ Hecke.EulerProduct.normFiber F N, fS I) =
        ∑ I ∈ F0.toFinset, ArtinPrimitiveRoots.Hecke.charValue ψ I
      refine Finset.sum_bij (fun I _ => (I : Ideal (𝓞 F))) ?_ ?_ ?_ ?_
      · intro I hI
        exact F0.mem_toFinset.mpr
          ((Hecke.EulerProduct.mem_normFiber F).mp hI)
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
          (Hecke.EulerProduct.mem_normFiber F).mpr hnorm, rfl⟩
      · intro I hI
        exact hvalue' I
  have hcoeffFun :
      Hecke.EulerProduct.normCoeff F fS = ArtinPrimitiveRoots.Hecke.coeff ψ :=
    funext hcoeff
  have hLcoeff : ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s =
      LSeries (Hecke.EulerProduct.normCoeff F fS) s := by
    unfold ArtinPrimitiveRoots.Hecke.LSeriesRay
    rw [← hcoeffFun]
  have hSupport : Function.support
      (fun I : (Ideal (𝓞 F))⁰ => Hecke.EulerProduct.idealTerm fS s I) ⊆
        {I : (Ideal (𝓞 F))⁰ | Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset} := by
    intro I hI
    have hval : fS I ≠ 0 := by
      intro hzero
      apply hI
      simp [Hecke.EulerProduct.idealTerm, hzero]
    simpa using
      (Hecke.EulerProduct.IdealArithmeticFunction.isPrimeTo_compl_of_supportedPart_apply_ne_zero hval)
  have hsubtype :
      (∑' I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset},
        Hecke.EulerProduct.idealTerm fS s I.1) =
      ∑' I : (Ideal (𝓞 F))⁰, Hecke.EulerProduct.idealTerm fS s I :=
    tsum_subtype_eq_of_support_subset hSupport
  let T : Type := {I : Ideal (𝓞 F) //
    I ≠ ⊥ ∧ ∀ v ∈ S.Sf, ¬ I ≤ v.asIdeal}
  let e : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset} ≃ T := {
    toFun := fun I => ⟨(I.1 : Ideal (𝓞 F)),
      ⟨nonZeroDivisors.coe_ne_zero I.1, fun v hv hdiv =>
        (Ideal.isPrimeTo_iff.mp I.2).2 v hv (Ideal.dvd_iff_le.mpr hdiv)⟩⟩
    invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩,
      (Ideal.isPrimeTo_iff).2 ⟨I.2.1, fun v hv hdiv =>
        I.2.2 v hv (Ideal.dvd_iff_le.mp hdiv)⟩⟩
    left_inv := by intro I; cases I; rfl
    right_inv := by intro I; cases I; rfl }
  let g : T → ℂ := fun I => χ.idealValue I.1 *
    ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
  have hterm (I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset}) :
      g (e I) = Hecke.EulerProduct.idealTerm fS s I.1 := by
    have hcop : Ideal.IsPrimeTo (I.1 : Ideal (𝓞 F)) Sset := I.2
    have hcop' : Ideal.IsPrimeTo (I.1 : Ideal (𝓞 F)) Ssetᶜᶜ := by
      simpa using hcop
    have hfSχ : fS I.1 = χ.idealValue (I.1 : Ideal (𝓞 F)) := by
      change Hecke.EulerProduct.IdealArithmeticFunction.supportedPart f Ssetᶜ
        I.1 = _
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl hcop']
      rfl
    change χ.idealValue (I.1 : Ideal (𝓞 F)) *
        ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℕ) : ℂ) ^ (-s) =
      Hecke.EulerProduct.idealTerm fS s I.1
    rw [Hecke.EulerProduct.idealTerm_def, Complex.cpow_neg,
      div_eq_mul_inv, ← hfSχ]
  calc
    ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s =
        LSeries (Hecke.EulerProduct.normCoeff F fS) s := hLcoeff
    _ = ∑' I : (Ideal (𝓞 F))⁰, Hecke.EulerProduct.idealTerm fS s I :=
      Hecke.EulerProduct.LSeries_normCoeff hχsumS
    _ = ∑' I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset},
        Hecke.EulerProduct.idealTerm fS s I.1 := hsubtype.symm
    _ = ∑' I : T, g I := by
      calc
        _ = ∑' I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo (I : Ideal (𝓞 F)) Sset},
            g (e I) := tsum_congr fun I => (hterm I).symm
        _ = ∑' I : T, g I := Equiv.tsum_eq e g
    _ = incompleteHeckeLSeries S χ s := by
      simp [T, g, incompleteHeckeLSeries]


end A2DeletionProofs
end DensityCoherence

end ArtinPrimitiveRoots.A2
