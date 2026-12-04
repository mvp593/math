import ArtinPrimitiveRoots.Theta.AssembleExteriorPart001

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

lemma assembleAux_thetaExterior_allowed_mul_cube (Bd : BData S H) (cg ng : Fˣ)
    (hcg : Bd.Allowed cg) (hng : Bd.Allowed ng) : Bd.Allowed (cg * ng ^ 3) := by
  change (QuotientGroup.mk (S.diagU (cg * ng ^ 3)) : S.V) ∈ Bd.B
  rw [map_mul, map_pow]
  exact Bd.B.mul_mem hcg (Bd.B.pow_mem hng 3)

lemma assembleAux_thetaExterior_residueRep (v : FinPlace F) (x : F) (a b : 𝓞 F)
    (hb : b ∉ v.asIdeal)
    (hab : x * algebraMap (𝓞 F) F b = algebraMap (𝓞 F) F a) :
    residue v x = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hex : ∃ ab : 𝓞 F × 𝓞 F, ab.2 ∉ v.asIdeal ∧
      x * algebraMap (𝓞 F) F ab.2 = algebraMap (𝓞 F) F ab.1 := ⟨(a, b), hb, hab⟩
  have hcross : hex.choose.1 * b = a * hex.choose.2 := by
    apply IsFractionRing.injective (𝓞 F) F
    simp only [map_mul]
    rw [← hex.choose_spec.2, ← hab]
    ring
  have hqcross := congrArg (Ideal.Quotient.mk v.asIdeal) hcross
  have hbq : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
  have hdq : Ideal.Quotient.mk v.asIdeal hex.choose.2 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hex.choose_spec.1
  unfold residue
  rw [dif_pos hex]
  rw [← div_eq_mul_inv, div_eq_div_iff hdq hbq]
  simpa only [map_mul] using hqcross

lemma assembleAux_thetaExterior_residueIntegralCongr (v : FinPlace F) (a b : 𝓞 F)
    (hab : Valued.v (((a : F) : v.adicCompletion F) - ((b : F) : v.adicCompletion F)) < 1) :
    residue v (a : F) = residue v (b : F) := by
  have hab' : Valued.v (algebraMap F (v.adicCompletion F) ((a : F) - (b : F))) < 1 := by
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_sub] using hab
  have hval : HeightOneSpectrum.valuation F v ((a : F) - (b : F)) < 1 := by
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hab'
  have hmem : a - b ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) _).1 hval
  have hresA : residue v (a : F) = Ideal.Quotient.mk v.asIdeal a := by
    simpa using assembleAux_thetaExterior_residueRep v _ a 1
      (Ideal.IsPrime.one_notMem v.isPrime) (by simp)
  have hresB : residue v (b : F) = Ideal.Quotient.mk v.asIdeal b := by
    simpa using assembleAux_thetaExterior_residueRep v _ b 1
      (Ideal.IsPrime.one_notMem v.isPrime) (by simp)
  rw [hresA, hresB]
  have hzero : Ideal.Quotient.mk v.asIdeal (a - b) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  have hsub : Ideal.Quotient.mk v.asIdeal a - Ideal.Quotient.mk v.asIdeal b = 0 := by
    simpa only [map_sub] using hzero
  exact (sub_eq_zero.mp hsub)

lemma assembleAux_thetaExterior_residueCongr (v : FinPlace F) (x y : F)
    (hx : HeightOneSpectrum.valuation F v x ≤ 1)
    (hy : HeightOneSpectrum.valuation F v y ≤ 1)
    (hxy : HeightOneSpectrum.valuation F v (x - y) < 1) : residue v x = residue v y := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  obtain ⟨c, d, hcd⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
  have hbnot : b.val ∉ v.asIdeal := Ideal.mem_primeCompl_iff.mp b.property
  have hdnot : d.val ∉ v.asIdeal := Ideal.mem_primeCompl_iff.mp d.property
  have hbval : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F b.val) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := b.val)).2 hbnot
  have hdval : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F d.val) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := d.val)).2 hdnot
  have hcross : algebraMap (𝓞 F) F (a * d.val - c * b.val) =
      (x - y) * algebraMap (𝓞 F) F b.val * algebraMap (𝓞 F) F d.val := by
    simp only [map_sub, map_mul]
    rw [← hab, ← hcd]
    ring
  have hmem : a * d.val - c * b.val ∈ v.asIdeal := by
    apply (v.valuation_lt_one_iff_mem (K := F) _).1
    change HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a * d.val - c * b.val)) < 1
    rw [hcross, map_mul, map_mul, hbval, hdval, mul_one, mul_one]
    exact hxy
  have hqcross : Ideal.Quotient.mk v.asIdeal a * Ideal.Quotient.mk v.asIdeal d.val =
      Ideal.Quotient.mk v.asIdeal c * Ideal.Quotient.mk v.asIdeal b.val := by
    have hzero := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    simpa only [map_sub, map_mul, sub_eq_zero] using hzero
  have hbq : Ideal.Quotient.mk v.asIdeal b.val ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hbnot
  have hdq : Ideal.Quotient.mk v.asIdeal d.val ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hdnot
  calc
    residue v x = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b.val :=
      assembleAux_thetaExterior_residueRep v x a b.val hbnot hab
    _ = Ideal.Quotient.mk v.asIdeal c / Ideal.Quotient.mk v.asIdeal d.val :=
      (div_eq_div_iff hbq hdq).2 hqcross
    _ = residue v y :=
      (assembleAux_thetaExterior_residueRep v y c d.val hdnot hcd).symm

lemma assembleAux_thetaExterior_chiCongr (D : FieldData F) (v : FinPlace F) (x y : F)
    (hres : residue v x = residue v y) : chi D v x = chi D v y := by
  have hχ : chiAlg v x = chiAlg v y := by
    unfold chiAlg
    rw [hres]
  unfold chi
  rw [hres, hχ]

lemma assembleAux_thetaExterior_localUnitApproximant (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    ∃ a : 𝓞 F, a ∉ v.asIdeal ∧ Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1 := by
  let O := v.adicCompletionIntegers F
  let uO : O := ⟨(u : v.adicCompletion F), hu.1⟩
  let uInvO : O := ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hu.2⟩
  have hprod : uO * uInvO = (1 : O) := by
    apply Subtype.ext
    simp [uO, uInvO]
  have hresNe : IsLocalRing.residue O uO ≠ 0 := by
    intro hz
    have hp := congrArg (IsLocalRing.residue O) hprod
    rw [map_mul, map_one, hz, zero_mul] at hp
    exact zero_ne_one hp
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  let r := e.symm (IsLocalRing.residue O uO)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective r
  have hbar : e (Ideal.Quotient.mk v.asIdeal a) = IsLocalRing.residue O uO := by
    rw [ha]
    exact e.apply_symm_apply _
  have hresA : IsLocalRing.residue O uO =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (algebraMap (𝓞 F) O a) := by
    rw [← hbar, v.residueFieldEquivAdicCompletionIntegers_apply_mk]
  have ha_not : a ∉ v.asIdeal := by
    intro hamem
    have hmk : Ideal.Quotient.mk v.asIdeal a = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 hamem
    have hzero : IsLocalRing.residue O uO = 0 := by
      rw [← hbar, hmk]
      rfl
    exact hresNe hzero
  have hdiff_mem : uO - algebraMap (𝓞 F) O a ∈ IsLocalRing.maximalIdeal O := by
    apply (Ideal.Quotient.eq_zero_iff_mem).1
    have hzero : IsLocalRing.residue O (uO - algebraMap (𝓞 F) O a) = 0 := by
      rw [map_sub]
      have hresA' : IsLocalRing.residue O uO =
          IsLocalRing.residue O (algebraMap (𝓞 F) O a) := by
        change IsLocalRing.residue O uO =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (algebraMap (𝓞 F) O a)
        exact hresA
      rw [hresA', sub_self]
    exact hzero
  have hmax (z : O) : z ∈ IsLocalRing.maximalIdeal O ↔
      Valued.v (z : v.adicCompletion F) < 1 := by
    change z ∈ IsLocalRing.maximalIdeal
        ((Valued.v : Valuation (v.adicCompletion F)
          (WithZero (Multiplicative ℤ))).valuationSubring) ↔ _
    exact Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))
  have hlt : Valued.v ((uO - algebraMap (𝓞 F) O a : O) : v.adicCompletion F) < 1 :=
    (hmax _).1 hdiff_mem
  have hmap : ((algebraMap (𝓞 F) O a : O) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by
    exact (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
      (K := F) (v := v) a).symm
  have hcoerce : ((uO - algebraMap (𝓞 F) O a : O) : v.adicCompletion F) =
      (u : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by
    change (uO : v.adicCompletion F) -
      ((algebraMap (𝓞 F) O a : O) : v.adicCompletion F) = _
    rw [hmap]
  rw [hcoerce] at hlt
  exact ⟨a, ha_not, hlt⟩

lemma assembleAux_thetaExterior_localChiOfApprox (D : FieldData F) (v : FinPlace F)
    (t : (v.adicCompletion F)ˣ) (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hta : Valued.v ((t : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1) :
    localChi D v t = chi D v (a : F) := by
  have hex : ∃ b : 𝓞 F, b ∉ v.asIdeal ∧ Valued.v ((t : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F b)) < 1 := ⟨a, ha, hta⟩
  have hcmp' : Valued.v (((hex.choose : F) : v.adicCompletion F) -
      ((a : F) : v.adicCompletion F)) < 1 := by
    have h := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_sub_lt hta hex.choose_spec.2
    have hEq : ((t : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) -
        ((t : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F hex.choose)) =
          algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F hex.choose) -
            algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by ring
    rw [hEq] at h
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_sub,
      v.valuedAdicCompletion_eq_valuation'] using h
  have hres : residue v (hex.choose : F) = residue v (a : F) :=
    assembleAux_thetaExterior_residueIntegralCongr v hex.choose a hcmp'
  have hchi := assembleAux_thetaExterior_chiCongr D v (hex.choose : F) (a : F) hres
  unfold localChi
  rw [dif_pos hex]
  exact hchi


end Assemble

end ArtinPrimitiveRoots.A1.Theta
