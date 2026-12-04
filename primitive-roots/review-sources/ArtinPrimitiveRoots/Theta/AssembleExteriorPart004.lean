import ArtinPrimitiveRoots.Theta.AssembleExteriorPart003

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

lemma assembleAux_thetaExterior_residueAlgMap (v : FinPlace F) (a : 𝓞 F) :
    residue v (algebraMap (𝓞 F) F a) = Ideal.Quotient.mk v.asIdeal a := by
  simpa using assembleAux_thetaExterior_residueRep v (algebraMap (𝓞 F) F a) a 1
    (Ideal.IsPrime.one_notMem v.isPrime) (by simp)

lemma assembleAux_thetaExterior_residueNeZeroOfValOne (v : FinPlace F) (x : F)
    (hx : HeightOneSpectrum.valuation F v x = 1) : residue v x ≠ 0 := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer x (le_of_eq hx)
  have hbnot : b.val ∉ v.asIdeal := Ideal.mem_primeCompl_iff.mp b.property
  have hbval : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F b.val) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := b.val)).2 hbnot
  have hval : HeightOneSpectrum.valuation F v x =
      HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a) := by
    have h := congrArg (HeightOneSpectrum.valuation F v) hab
    simpa only [map_mul, hbval, mul_one] using h
  have hanot : a ∉ v.asIdeal := by
    apply (v.valuation_eq_one_iff_notMem (K := F) (r := a)).1
    rw [← hval]
    exact hx
  have haq : Ideal.Quotient.mk v.asIdeal a ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hanot
  have hbq : Ideal.Quotient.mk v.asIdeal b.val ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hbnot
  rw [assembleAux_thetaExterior_residueRep v x a b.val hbnot hab]
  exact div_ne_zero haq hbq

lemma assembleAux_thetaExterior_val_lt_one_le_exp_neg_one (v : FinPlace F) (x : F)
    (hx : HeightOneSpectrum.valuation F v x < 1) :
    HeightOneSpectrum.valuation F v x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hvne : HeightOneSpectrum.valuation F v x ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr hx0
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v x) < 0 := by
    rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact hx
  have hlog' : WithZero.log (HeightOneSpectrum.valuation F v x) ≤ -1 := by omega
  calc
    HeightOneSpectrum.valuation F v x =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v x)) :=
      (WithZero.exp_log hvne).symm
    _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr hlog'

lemma assembleAux_thetaExterior_psiCongr (A : AddCharData F) (v : FinPlace F)
    (x y : F) (hxy : HeightOneSpectrum.valuation F v (x - y) ≤ 1) :
    A.ψ v (algebraMap F (v.adicCompletion F) x) =
      A.ψ v (algebraMap F (v.adicCompletion F) y) := by
  have hmem : algebraMap F (v.adicCompletion F) (x - y) ∈ v.adicCompletionIntegers F := by
    change ((x - y : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hxy
  have hphase : A.ψ v (algebraMap F (v.adicCompletion F) (x - y)) = 1 :=
    A.integral v _ hmem
  have hdiv := (A.ψ v).map_sub_eq_div
    (algebraMap F (v.adicCompletion F) x) (algebraMap F (v.adicCompletion F) y)
  have hyne : A.ψ v (algebraMap F (v.adicCompletion F) y) ≠ 0 :=
    (AddChar.val_isUnit (A.ψ v) (algebraMap F (v.adicCompletion F) y)).ne_zero
  have harg : algebraMap F (v.adicCompletion F) (x - y) =
      algebraMap F (v.adicCompletion F) x - algebraMap F (v.adicCompletion F) y := by
    rw [← map_sub]
  calc
    A.ψ v (algebraMap F (v.adicCompletion F) x) =
        (A.ψ v (algebraMap F (v.adicCompletion F) x) /
          A.ψ v (algebraMap F (v.adicCompletion F) y)) *
          A.ψ v (algebraMap F (v.adicCompletion F) y) := by
            rw [div_mul_cancel₀ _ hyne]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (x - y)) *
          A.ψ v (algebraMap F (v.adicCompletion F) y) := by rw [← hdiv, ← harg]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) y) := by rw [hphase, one_mul]

lemma assembleAux_thetaExterior_phaseErr (A : AddCharData F) (v : FinPlace F)
    (p : Fˣ) (hpval : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ))
    (a b : 𝓞 F) (hab : a - b ∈ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) (((a : F) - b) / (p : F))) = 1 := by
  have hvalNum : HeightOneSpectrum.valuation F v ((a : F) - b) ≤ WithZero.exp (-1 : ℤ) := by
    change v.valuation F (algebraMap (𝓞 F) F (a - b)) ≤ WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    apply (v.intValuation_le_pow_iff_mem (a - b) 1).2
    simpa using hab
  have hvalDiv : HeightOneSpectrum.valuation F v (((a : F) - b) / (p : F)) ≤ 1 := by
    rw [map_div₀, hpval]
    have hpos : 0 < WithZero.exp (-1 : ℤ) :=
      lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
    exact (div_le_one₀ hpos).2 hvalNum
  have hlocal : algebraMap F (v.adicCompletion F) (((a : F) - b) / (p : F)) ∈
      v.adicCompletionIntegers F := by
    change ((((a : F) - b) / (p : F) : F) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hvalDiv
  exact A.integral v _ hlocal

lemma assembleAux_thetaExterior_phaseCongr (A : AddCharData F) (v : FinPlace F)
    (p : Fˣ) (hpval : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ))
    (a b : 𝓞 F) (hab : a - b ∈ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / (p : F))) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F))) := by
  have harg : algebraMap F (v.adicCompletion F) (((a : F) - b) / (p : F)) =
      algebraMap F (v.adicCompletion F) ((a : F) / (p : F)) -
        algebraMap F (v.adicCompletion F) ((b : F) / (p : F)) := by
    have hF : ((a : F) - b) / (p : F) = (a : F) / (p : F) - (b : F) / (p : F) := by
      field_simp [Units.ne_zero p]
    rw [hF, map_sub]
  have hdiv := (A.ψ v).map_sub_eq_div
    (algebraMap F (v.adicCompletion F) ((a : F) / (p : F)))
    (algebraMap F (v.adicCompletion F) ((b : F) / (p : F)))
  have hbne : A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F))) ≠ 0 :=
    (AddChar.val_isUnit (A.ψ v)
      (algebraMap F (v.adicCompletion F) ((b : F) / (p : F)))).ne_zero
  calc
    A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / (p : F))) =
        (A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / (p : F))) /
          A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F)))) *
            A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F))) := by
          rw [div_mul_cancel₀ _ hbne]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (((a : F) - b) / (p : F))) *
          A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F))) := by
        rw [← hdiv, ← harg]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / (p : F))) := by
        rw [assembleAux_thetaExterior_phaseErr A v p hpval a b hab, one_mul]

lemma assembleAux_thetaExterior_valOfPrincipalCount (v : FinPlace F) (x : Fˣ) (m : ℤ)
    (hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = m) :
    HeightOneSpectrum.valuation F v (x : F) = WithZero.exp (-m) := by
  have hprincipal := assembleAux_thetaExterior_count_spanSingleton v (x : F) (Units.ne_zero x)
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v (x : F)) = -m := by
    have h := hcount
    rw [hprincipal] at h
    linarith
  have hne : HeightOneSpectrum.valuation F v (x : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr (Units.ne_zero x)
  calc
    HeightOneSpectrum.valuation F v (x : F) =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (x : F))) :=
      (WithZero.exp_log hne).symm
    _ = WithZero.exp (-m) := by rw [hlog]

lemma assembleAux_thetaExterior_genVal (S : SData F CE condη) (I : Ideal (𝓞 F)) (x : Fˣ)
    (hx : S.IsGen (x : F) I) (v : FinPlace F) (hv : v ∉ S.Sf) :
    HeightOneSpectrum.valuation F v (x : F) =
      WithZero.exp (-FractionalIdeal.count F v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
  apply assembleAux_thetaExterior_valOfPrincipalCount v x _
  exact hx.2.2 v hv

lemma assembleAux_thetaExterior_count_prime_zero (v w : FinPlace F) (hvw : v ≠ w) :
    FractionalIdeal.count F w
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
  have hwnonzero : w.asIdeal ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using w.ne_bot
  rw [FractionalIdeal.count_coe F w v.ne_bot]
  have hfac : (Associates.mk w.asIdeal).count (Associates.mk v.asIdeal).factors = 0 := by
    by_contra hne
    have hdvd := (Associates.count_ne_zero_iff_dvd v.ne_bot w.irreducible).mp hne
    rw [Ideal.dvd_iff_le] at hdvd
    have heq : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hdvd
    exact hvw (HeightOneSpectrum.ext heq)
  exact_mod_cast hfac

lemma assembleAux_thetaExterior_toLocIsLocUnit (v : FinPlace F) (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = 1) : IsLocUnit v (toLoc v x) := by
  have hval : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hx]
  have hvalInv : Valued.v (((toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simp [hval]
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hvalInv]


end Assemble

end ArtinPrimitiveRoots.A1.Theta
