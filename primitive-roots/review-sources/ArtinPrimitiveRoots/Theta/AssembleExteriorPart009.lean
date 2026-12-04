import ArtinPrimitiveRoots.Theta.AssembleExteriorPart008

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open Module

variable {F : Type} [Field F] [NumberField F]


/-! ## P-ASSEMBLE -/

section Assemble

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

attribute [local instance] thetaExterior_residue_maximal thetaExterior_residue_field

lemma assembleAux_thetaExterior_squarefree_factorization
    (S : SData F CE condη) (I : Ideal (𝓞 F)) (hI : S.IsExterior I)
    (hsq : Squarefree I) :
    ∃ T : Finset (FinPlace F),
      I = ∏ v ∈ T, v.asIdeal ∧
        (∀ v : FinPlace F, v.asIdeal ∣ I ↔ v ∈ T) ∧
        ∀ v ∈ T, v ∉ S.Sf := by
  classical
  have hIne : I ≠ 0 := by simpa [Ideal.zero_eq_bot] using hI.1
  let T : Finset (FinPlace F) := (Ideal.finite_factors hIne).toFinset
  have hsupport : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing I) ⊆
      {v : FinPlace F | v.asIdeal ∣ I} := by
    intro v hv
    by_contra hdiv
    have hcount : (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
      by_contra hne
      exact hdiv ((Associates.count_ne_zero_iff_dvd hIne v.irreducible).mp hne)
    have hmax : v.maxPowDividing I = 1 := by
      simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hcount]
    exact (Function.mem_mulSupport.mp hv) hmax
  have hfinprod : (∏ᶠ v : FinPlace F, v.maxPowDividing I) =
      ∏ v ∈ T, v.maxPowDividing I := by
    rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hsupport
      (Ideal.finite_factors hIne)]
  have hfactor : I = ∏ v ∈ T, v.asIdeal := by
    calc
      I = ∏ᶠ v : FinPlace F, v.maxPowDividing I :=
        (Ideal.finprod_heightOneSpectrum_factorization hIne).symm
      _ = ∏ v ∈ T, v.maxPowDividing I := hfinprod
      _ = ∏ v ∈ T, v.asIdeal := by
        refine Finset.prod_congr rfl ?_
        intro v hvT
        have hdiv : v.asIdeal ∣ I :=
          (Ideal.finite_factors hIne).mem_toFinset.mp (by simpa [T] using hvT)
        have hcount := assembleAux_thetaExterior_count_eq_one_of_dvd_squarefree v I hIne hsq hdiv
        simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hcount]
  refine ⟨T, hfactor, ?_, ?_⟩
  · intro v
    constructor
    · intro hdiv
      exact (Ideal.finite_factors hIne).mem_toFinset.mpr hdiv
    · intro hmem
      exact (Ideal.finite_factors hIne).mem_toFinset.mp (by simpa [T] using hmem)
  · intro v hvT hvS
    have hdiv : v.asIdeal ∣ I :=
      (Ideal.finite_factors hIne).mem_toFinset.mp (by simpa [T] using hvT)
    exact hI.2 v hvS (Ideal.dvd_iff_le.mp hdiv)

lemma assembleAux_thetaExterior_primePower_factorization
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ T : Finset (FinPlace F),
      I = ∏ v ∈ T, v.asIdeal ^
        (Associates.mk v.asIdeal).count (Associates.mk I).factors ∧
      (∀ v : FinPlace F, v.asIdeal ∣ I ↔ v ∈ T) := by
  classical
  let T : Finset (FinPlace F) := (Ideal.finite_factors hI).toFinset
  have hsupport : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing I) ⊆
      {v : FinPlace F | v.asIdeal ∣ I} := by
    intro v hv
    by_contra hdiv
    have hcount : (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
      by_contra hne
      exact hdiv ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hne)
    have hmax : v.maxPowDividing I = 1 := by
      simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hcount]
    exact (Function.mem_mulSupport.mp hv) hmax
  have hfinprod : (∏ᶠ v : FinPlace F, v.maxPowDividing I) =
      ∏ v ∈ T, v.maxPowDividing I := by
    rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hsupport
      (Ideal.finite_factors hI)]
  refine ⟨T, ?_, ?_⟩
  · calc
      I = ∏ᶠ v : FinPlace F, v.maxPowDividing I :=
        (Ideal.finprod_heightOneSpectrum_factorization hI).symm
      _ = ∏ v ∈ T, v.maxPowDividing I := hfinprod
      _ = ∏ v ∈ T, v.asIdeal ^
          (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
        rfl
  · intro v
    constructor
    · intro hdiv
      exact (Ideal.finite_factors hI).mem_toFinset.mpr hdiv
    · intro hmem
      exact (Ideal.finite_factors hI).mem_toFinset.mp (by simpa [T] using hmem)

lemma assembleAux_thetaExterior_absNorm_primePower_factorization
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ T : Finset (FinPlace F),
      I = ∏ v ∈ T, v.asIdeal ^
        (Associates.mk v.asIdeal).count (Associates.mk I).factors ∧
      (∀ v : FinPlace F, v.asIdeal ∣ I ↔ v ∈ T) ∧
      (Ideal.absNorm I : ℝ) =
        ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^
          (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  obtain ⟨T, hT, hmem⟩ := assembleAux_thetaExterior_primePower_factorization I hI
  refine ⟨T, hT, hmem, ?_⟩
  have hN : Ideal.absNorm I = ∏ v ∈ T,
      Ideal.absNorm v.asIdeal ^
        (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
    simpa only [map_prod, map_pow] using congrArg Ideal.absNorm hT
  exact_mod_cast hN

def assembleAux_thetaExterior_placeFinset (S : SData F CE condη)
    (T : Finset (FinPlace F)) (hT : ∀ v ∈ T, v ∉ S.Sf) :
    Finset {v : FinPlace F // v ∉ S.Sf} :=
  T.attach.map ⟨(fun v => ⟨v.1, hT v.1 v.2⟩), by
    intro x y hxy
    apply Subtype.ext
    change x.1 = y.1
    exact congrArg (fun z : {v : FinPlace F // v ∉ S.Sf} => z.1) hxy⟩

lemma assembleAux_thetaExterior_prod_placeFinset (S : SData F CE condη)
    (T : Finset (FinPlace F)) (hT : ∀ v ∈ T, v ∉ S.Sf) (f : FinPlace F → ℂ) :
    ∏ v ∈ assembleAux_thetaExterior_placeFinset S T hT, f v.1 = ∏ v ∈ T, f v := by
  classical
  let e : {w // w ∈ T} ↪ {v : FinPlace F // v ∉ S.Sf} :=
    ⟨fun w => ⟨w.1, hT w.1 w.2⟩, by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : {v : FinPlace F // v ∉ S.Sf} => z.1) hxy⟩
  change (∏ v ∈ T.attach.map e, f v.1) = ∏ v ∈ T, f v
  rw [Finset.prod_map]
  calc
    (∏ w ∈ T.attach, f (e w).1) = ∏ w ∈ T.attach, f w.1 := by
      apply Finset.prod_congr rfl
      intro w hw
      rfl
    _ = ∏ w ∈ T, f w := Finset.prod_attach T f

lemma assembleAux_thetaExterior_mem_placeFinset (S : SData F CE condη)
    (T : Finset (FinPlace F)) (hT : ∀ v ∈ T, v ∉ S.Sf)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    (⟨v, hv⟩ : {v : FinPlace F // v ∉ S.Sf}) ∈ assembleAux_thetaExterior_placeFinset S T hT ↔ v ∈ T := by
  classical
  unfold assembleAux_thetaExterior_placeFinset
  constructor
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨w, hw, heq⟩
    have hval : w.1 = v := congrArg (fun z : {v : FinPlace F // v ∉ S.Sf} => z.1) heq
    simpa [hval] using w.2
  · intro hvT
    apply Finset.mem_map.mpr
    refine ⟨⟨v, hvT⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

lemma assembleAux_thetaExterior_nNorm_finprod (S : SData F CE condη)
    (n : Ideal (𝓞 F)) (hn : S.IsExterior n) :
    (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
      (((Ideal.absNorm v.1.asIdeal : ℝ) ^
        (-(FractionalIdeal.count F v.1
          (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ)) =
      (((Ideal.absNorm n : ℝ)⁻¹ : ℝ) : ℂ) := by
  classical
  obtain ⟨T, hfactor, hmem, hnorm⟩ :=
    assembleAux_thetaExterior_absNorm_primePower_factorization n hn.1
  have hT : ∀ v ∈ T, v ∉ S.Sf := by
    intro v hvT hvS
    apply hn.2 v hvS
    exact Ideal.dvd_iff_le.mp ((hmem v).2 hvT)
  let U := assembleAux_thetaExterior_placeFinset S T hT
  let fN : {v : FinPlace F // v ∉ S.Sf} → ℂ := fun w =>
    (((Ideal.absNorm w.1.asIdeal : ℝ) ^
      (-(FractionalIdeal.count F w.1
        (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ)
  have hsub : Function.mulSupport fN ⊆ (U : Set {v : FinPlace F // v ∉ S.Sf}) := by
    intro w hw
    have hdiv : w.1.asIdeal ∣ n := by
      by_contra hnotdiv
      have hcountAssoc : (Associates.mk w.1.asIdeal).count
          (Associates.mk n).factors = 0 := by
        by_contra hne
        exact hnotdiv ((Associates.count_ne_zero_iff_dvd hn.1 w.1.irreducible).mp hne)
      have hcount : FractionalIdeal.count F w.1
          (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
        rw [FractionalIdeal.count_coe F w.1 hn.1]
        exact_mod_cast hcountAssoc
      have hone : fN w = 1 := by
        simp [fN, hcount]
      exact (Function.mem_mulSupport.mp hw) hone
    exact (assembleAux_thetaExterior_mem_placeFinset S T hT w.1 w.2).2 ((hmem w.1).mp hdiv)
  have hprod : (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fN w) =
      ∏ w ∈ U, fN w := by
    rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hsub U.finite_toSet]
    simp
  let gN : FinPlace F → ℂ := fun v =>
    (((Ideal.absNorm v.asIdeal : ℝ) ^
      (-((Associates.mk v.asIdeal).count (Associates.mk n).factors : ℝ)) : ℝ) : ℂ)
  have hmap : (∏ w ∈ U, fN w) = ∏ v ∈ T, gN v := by
    calc
      _ = ∏ w ∈ U, gN w.1 := by
        refine Finset.prod_congr rfl ?_
        intro w hw
        have hcount : FractionalIdeal.count F w.1
            (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
              ((Associates.mk w.1.asIdeal).count (Associates.mk n).factors : ℤ) := by
          rw [FractionalIdeal.count_coe F w.1 hn.1]
        simp [fN, gN, hcount]
      _ = ∏ v ∈ T, gN v := assembleAux_thetaExterior_prod_placeFinset S T hT gN
  have hnormReal :
      (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^
        (-((Associates.mk v.asIdeal).count (Associates.mk n).factors : ℝ))) =
        (Ideal.absNorm n : ℝ)⁻¹ := by
    calc
      _ = ∏ v ∈ T,
          (((Ideal.absNorm v.asIdeal : ℝ) ^
            ((Associates.mk v.asIdeal).count (Associates.mk n).factors : ℝ))⁻¹) := by
        refine Finset.prod_congr rfl ?_
        intro v hvT
        have hpos : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
          Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors
            ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
      _ = (∏ v ∈ T,
            (Ideal.absNorm v.asIdeal : ℝ) ^
              (Associates.mk v.asIdeal).count (Associates.mk n).factors)⁻¹ := by
        rw [Finset.prod_inv_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro v hvT
        rw [Real.rpow_natCast]
      _ = (Ideal.absNorm n : ℝ)⁻¹ := by rw [← hnorm]
  calc
    _ = ∏ v ∈ T, gN v := hprod.trans hmap
    _ = (((∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^
          (-((Associates.mk v.asIdeal).count (Associates.mk n).factors : ℝ))) : ℝ) : ℂ) := by
        simp only [gN, Complex.ofReal_prod]
    _ = (((Ideal.absNorm n : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hnormReal]


end Assemble

end ArtinPrimitiveRoots.A1.Theta
