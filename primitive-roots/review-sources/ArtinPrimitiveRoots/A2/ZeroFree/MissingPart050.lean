import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart049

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
theorem zeroFreeAux_a2del_LS_eq_incompleteHeckeLSeries
    (S : SData F CE condη) (HA : HeckeAnalysis F) (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) (f : Ideal (𝓞 F)) (hf : IsPrimitiveConductor χ f)
    {s : ℂ} (hs : 1 < s.re) :
    HA.LS S χ s = incompleteHeckeLSeries S χ s := by
  classical
  obtain ⟨m, ψ, hmod, _, hprime⟩ :=
    ArtinPrimitiveRoots.Dictionary.exists_rayClass_of_heckeChar χ hχ f hf.1 hf.2.1
  let mS := zeroFreeAux_a2del_modulusEnlarge S m
  have hsup : mS.finitePart.support = m.finitePart.support ∪ S.Sf :=
    zeroFreeAux_a2del_modulusEnlarge_support S m
  have hmn : m ≤ mS := by
    refine ⟨le_sup_left, ?_⟩
    intro v hv
    exact hv
  let ψS : RayClassGroup mS →* ℂˣ := ψ.comp (zeroFreeAux_a2del_rayClassProjection hmn)
  have hprimeFull : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v =
        ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal := by
    intro v hv
    have hexp : A1.idealExp v f = 0 := by
      rw [← hmod, ArtinPrimitiveRoots.Dictionary.idealExp_modulusIdeal]
      exact Finsupp.notMem_support_iff.mp hv
    exact ⟨zeroFreeAux_a2del_unramified_of_conductorDvd χ f hf.2.1 v hexp,
      (hprime v hv).symm⟩
  have hvalueFull := zeroFreeAux_a2del_idealValue_eq_charValue χ f hf ψ hmod hprime
  have hfull : heckeLSeries χ s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s :=
    qsa_heckeLSeries_eq_LSeriesRay χ ψ hvalueFull hs
  have hHA : HA.L χ s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s := by
    calc
      HA.L χ s = heckeLSeries χ s := HA.property.1 χ s hs
      _ = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s := hfull
  have hcharLift : ∀ v : FinPlace F, v ∉ mS.finitePart.support →
      ArtinPrimitiveRoots.Hecke.charValue ψS v.asIdeal =
        ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal := by
    intro v hv
    simpa [ψS] using zeroFreeAux_a2del_liftedChar_prime_eq hmn ψ v hv
  have hchange := ArtinPrimitiveRoots.Hecke.LSeriesRay_change_modulus
    (m := mS) (n := m) ψS ψ hcharLift hs
  have hprimeZero : ∀ v : FinPlace F, v ∈ m.finitePart.support → χ.primeValue v = 0 := by
    intro v hv
    have hdivf := zeroFreeAux_a2del_modulusSupport_divides m v hv
    rw [hmod] at hdivf
    have hzero := qs_idealValue_eq_zero_of_conductor_M0 χ f hf
      v.asIdeal v.asIdeal v.isPrime v.ne_bot hdivf v.ne_bot dvd_rfl
    rw [zeroFreeAux_a2del_idealValue_prime] at hzero
    exact hzero
  let A := m.finitePart.support
  let B := S.Sf \ A
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp hvB).2 hvA
  have hunion : A ∪ B = mS.finitePart.support := by
    have hAB : A ∪ B = A ∪ S.Sf := by
      ext v
      simp [B]
    have hAS : A ∪ S.Sf = mS.finitePart.support := by
      change m.finitePart.support ∪ S.Sf = mS.finitePart.support
      exact hsup.symm
    exact hAB.trans hAS
  have hprodA :
      (∏ v ∈ A, (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    rw [ArtinPrimitiveRoots.Dictionary.charValue_eq_zero_of_mem_support ψ hv]
    simp
  have hprodB :
      (∏ v ∈ B, (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      ∏ v ∈ B, (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [hprime v (Finset.mem_sdiff.mp hv).2]
  have hdisjS : Disjoint B (S.Sf ∩ A) := by
    rw [Finset.disjoint_left]
    intro v hvB hvI
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_inter.mp hvI).2
  have hunionS : B ∪ (S.Sf ∩ A) = S.Sf := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hB | hI
      · exact (Finset.mem_sdiff.mp hB).1
      · exact (Finset.mem_inter.mp hI).1
    · intro hvS
      by_cases hvA : v ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvS, hvA⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS, hvA⟩)
  have hprodIntersect :
      ∏ v ∈ S.Sf ∩ A, (1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    rw [hprimeZero v (Finset.mem_inter.mp hv).2]
    simp
  have hprodS :
      (∏ v ∈ S.Sf, (1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      ∏ v ∈ B, (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    calc
      _ = ∏ v ∈ B ∪ (S.Sf ∩ A),
          (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
        rw [hunionS]
      _ = (∏ v ∈ B, (1 - χ.primeValue v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
          ∏ v ∈ S.Sf ∩ A, (1 - χ.primeValue v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
        rw [Finset.prod_union hdisjS]
      _ = _ := by rw [hprodIntersect]; simp
  have hfactor :
      (∏ v ∈ mS.finitePart.support,
        (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) = omittedFactors (S := S) χ s := by
    unfold omittedFactors
    calc
      _ = ∏ v ∈ A ∪ B,
          (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by rw [← hunion]
      _ = (∏ v ∈ A, (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
          ∏ v ∈ B, (1 - ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by rw [Finset.prod_union hdisj]
      _ = ∏ v ∈ B, (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
        rw [hprodA, hprodB]
        simp
      _ = ∏ v ∈ S.Sf, (1 - χ.primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := hprodS.symm
  have hchange' : ArtinPrimitiveRoots.Hecke.LSeriesRay ψS s =
      ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s * omittedFactors (S := S) χ s := by
    rw [hfactor] at hchange
    exact hchange
  have hLSray : HA.LS S χ s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψS s := by
    calc
      HA.LS S χ s = HA.L χ s * omittedFactors (S := S) χ s := rfl
      _ = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s * omittedFactors (S := S) χ s := by
        rw [hHA]
      _ = ArtinPrimitiveRoots.Hecke.LSeriesRay ψS s := hchange'.symm
  have hχS : ∀ v : FinPlace F, v ∉ mS.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v =
        ArtinPrimitiveRoots.Hecke.charValue ψS v.asIdeal := by
    intro v hv
    have hvM : v ∉ m.finitePart.support := by
      intro hvM
      exact hv (by rw [hsup]; exact Finset.mem_union_left _ hvM)
    refine ⟨(hprimeFull v hvM).1, ?_⟩
    calc
      χ.primeValue v = ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal :=
        (hprimeFull v hvM).2
      _ = ArtinPrimitiveRoots.Hecke.charValue ψS v.asIdeal :=
        (hcharLift v hv).symm
  have hvalueS (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
      Hecke.EulerProduct.IdealArithmeticFunction.supportedPart
          (zeroFreeAux_a2del_heckeIdealWeight χ) ((S.Sf : Set (FinPlace F))ᶜ)
          ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ =
        ArtinPrimitiveRoots.Hecke.charValue ψS I := by
    by_cases hcS : Ideal.IsPrimeTo I (S.Sf : Set (FinPlace F))
    · have hcS' : Ideal.IsPrimeTo I ((S.Sf : Set (FinPlace F))ᶜᶜ) := by
        simpa using hcS
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl hcS']
      by_cases hcM : ArtinPrimitiveRoots.Hecke.IsCoprimeTo mS I
      · exact ArtinPrimitiveRoots.Dictionary.idealValue_eq_charValue ψS χ hχS I hcM
      · have hex : ∃ v ∈ mS.finitePart.support, v.asIdeal ∣ I := by
          by_contra hnot
          push_neg at hnot
          apply hcM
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
        have hvS : v ∉ S.Sf := by
          intro hvS
          exact (Ideal.isPrimeTo_iff.mp hcS).2 v hvS hdiv
        have hvM : v ∈ m.finitePart.support := by
          rw [hsup] at hv
          exact (Finset.mem_union.mp hv).resolve_right hvS
        have hdivf := zeroFreeAux_a2del_modulusSupport_divides m v hvM
        rw [hmod] at hdivf
        have hzero := qs_idealValue_eq_zero_of_conductor_M0 χ f hf
          v.asIdeal I v.isPrime v.ne_bot hdivf hI hdiv
        have hchar : ArtinPrimitiveRoots.Hecke.charValue ψS I = 0 := by
          simp [ArtinPrimitiveRoots.Hecke.charValue, hcM]
        exact hzero.trans hchar.symm
    · have hcM : ¬ ArtinPrimitiveRoots.Hecke.IsCoprimeTo mS I := by
        intro hcM
        have hprimeToM : Ideal.IsPrimeTo I (mS.finitePart.support : Set (FinPlace F)) :=
          (zeroFreeAux_a2del_heckeCoprime_iff_isPrimeTo mS I hI).mp hcM
        apply hcS
        apply (Ideal.isPrimeTo_iff).2
        refine ⟨hI, ?_⟩
        intro v hvS hdiv
        have hvM : v ∈ mS.finitePart.support := by
          rw [hsup]
          exact Finset.mem_union_right _ hvS
        exact (Ideal.isPrimeTo_iff.mp hprimeToM).2 v hvM hdiv
      have hcS' : ¬ Ideal.IsPrimeTo I ((S.Sf : Set (FinPlace F))ᶜᶜ) := by
        simpa using hcS
      rw [Hecke.EulerProduct.IdealArithmeticFunction.supportedPart_apply_of_not_isPrimeTo_compl hcS']
      simp [ArtinPrimitiveRoots.Hecke.charValue, hcM]
  have hvalueS' : ∀ I : (Ideal (𝓞 F))⁰,
      Hecke.EulerProduct.IdealArithmeticFunction.supportedPart
        (zeroFreeAux_a2del_heckeIdealWeight χ) ((S.Sf : Set (FinPlace F))ᶜ) I =
          ArtinPrimitiveRoots.Hecke.charValue ψS (I : Ideal (𝓞 F)) := by
    intro I
    exact hvalueS (I : Ideal (𝓞 F)) (nonZeroDivisors.coe_ne_zero I)
  have hinc := zeroFreeAux_a2del_incompleteRaySeries_eq_incompleteHeckeLSeries
    S χ hχ ψS hvalueS' hs
  calc
    HA.LS S χ s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψS s := hLSray
    _ = incompleteHeckeLSeries S χ s := hinc


end A2DeletionProofs
end DensityCoherence

end ArtinPrimitiveRoots.A2
