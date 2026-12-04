import ArtinPrimitiveRoots.Theta.LocalIntFin26

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 5000000

local instance localResidueMaximal (v : FinPlace F) : v.asIdeal.IsMaximal := v.isMaximal
local instance localResidueField (v : FinPlace F) : Field (𝓞 F ⧸ v.asIdeal) :=
  Ideal.Quotient.field v.asIdeal

theorem localIntAux_localResidue_rep (x : F) (a b : 𝓞 F) (hb : b ∉ v.asIdeal)
    (hab : x * algebraMap (𝓞 F) F b = algebraMap (𝓞 F) F a) :
    residue v x = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hex : ∃ ab : 𝓞 F × 𝓞 F, ab.2 ∉ v.asIdeal ∧
      x * algebraMap (𝓞 F) F ab.2 = algebraMap (𝓞 F) F ab.1 := ⟨(a, b), hb, hab⟩
  have hcross : hex.choose.1 * b = a * hex.choose.2 := by
    apply (IsFractionRing.injective (𝓞 F) F)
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

theorem localIntAux_localResidue_algebraMap (a : 𝓞 F) :
    residue v (algebraMap (𝓞 F) F a) = Ideal.Quotient.mk v.asIdeal a := by
  simpa using localIntAux_localResidue_rep (v := v) (algebraMap (𝓞 F) F a) a 1
    (Ideal.IsPrime.one_notMem v.isPrime) (by simp)

theorem localIntAux_localResidue_ne_zero_local (x : F)
    (hx : HeightOneSpectrum.valuation F v x ≤ 1) :
    residue v x ≠ 0 ↔ HeightOneSpectrum.valuation F v x = 1 := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  have hbval : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F b.val) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := b.val)).2 b.property
  have hval : HeightOneSpectrum.valuation F v x =
      HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a) := by
    have := congrArg (HeightOneSpectrum.valuation F v) hab
    simpa only [map_mul, hbval, mul_one] using this
  rw [localIntAux_localResidue_rep (v := v) x a b.val b.property hab, div_ne_zero_iff, hval,
    v.valuation_eq_one_iff_notMem (K := F) (r := a)]
  have hb : b.val ∉ v.asIdeal := b.property
  simp only [ne_eq, Ideal.Quotient.eq_zero_iff_mem, hb, not_false_eq_true, and_true]

theorem localIntAux_localToLoc_isLocUnit (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = 1) : IsLocUnit v (toLoc v x) := by
  have hval : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hx]
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hval.le
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one, le_refl]

theorem localIntAux_localChi_toLoc_integer_eq (D : FieldData F) (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (aF : Fˣ) (haF : (aF : F) = (a : F)) :
    localChi D v (toLoc v aF) = chi D v (a : F) := by
  have hcoerce : (toLoc v aF : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (a : F) := by
    simp [toLoc, haF]
  have hwit : ∃ a0 : 𝓞 F, a0 ∉ v.asIdeal ∧
      Valued.v ((toLoc v aF : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a0)) < 1 := by
    refine ⟨a, ha, ?_⟩
    rw [hcoerce]
    simp
  have hdiff : Valued.v
      (algebraMap F (v.adicCompletion F) ((a : F) - (hwit.choose : F))) < 1 := by
    have h := hwit.choose_spec.2
    simpa [hcoerce] using h
  change Valued.v (((a : F) - (hwit.choose : F) : F) : v.adicCompletion F) < 1 at hdiff
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hdiff
  have hval : HeightOneSpectrum.valuation F v ((a : F) - (hwit.choose : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    by_cases hz : HeightOneSpectrum.valuation F v ((a : F) - (hwit.choose : F)) = 0
    · rw [hz]
      exact bot_le
    · lift HeightOneSpectrum.valuation F v ((a : F) - (hwit.choose : F)) to ℤ using hz with n hn
      have hnlt : n < 0 := by
        have h := hdiff
        simpa only [← WithZero.exp_zero, WithZero.exp_lt_exp] using h
      rw [WithZero.exp_le_exp]
      omega
  have hvalO : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a - hwit.choose)) ≤ WithZero.exp (-1 : ℤ) := by
    simpa only [map_sub] using hval
  rw [HeightOneSpectrum.valuation_of_algebraMap] at hvalO
  have hmemPow : a - hwit.choose ∈ v.asIdeal ^ 1 :=
    (v.intValuation_le_pow_iff_mem (a - hwit.choose) 1).1 hvalO
  have hmem : a - hwit.choose ∈ v.asIdeal := by simpa using hmemPow
  have hres : residue v (a : F) = residue v (hwit.choose : F) := by
    have hmk : Ideal.Quotient.mk v.asIdeal a -
        Ideal.Quotient.mk v.asIdeal hwit.choose = 0 := by
      rw [← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    calc
      residue v (a : F) = Ideal.Quotient.mk v.asIdeal a := localIntAux_localResidue_algebraMap (v := v) a
      _ = Ideal.Quotient.mk v.asIdeal hwit.choose := sub_eq_zero.mp hmk
      _ = residue v (hwit.choose : F) := (localIntAux_localResidue_algebraMap (v := v) hwit.choose).symm
  have hchi : chi D v (a : F) = chi D v (hwit.choose : F) := by
    simp [chi, chiAlg, hres]
  unfold localChi
  rw [dif_pos hwit]
  change chi D v (hwit.choose : F) = chi D v (a : F)
  exact hchi.symm

theorem localIntAux_localUniformizer_valuation :
    HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
  dsimp [unif]
  exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec

theorem localIntAux_localDiv_mem_integers (a : 𝓞 F) (ha : a ∈ v.asIdeal) :
    algebraMap F (v.adicCompletion F) ((a : F) / unif v) ∈ v.adicCompletionIntegers F := by
  have hvalNum : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a) ≤
      WithZero.exp (-1 : ℤ) := by
    change v.valuation F (algebraMap (𝓞 F) F a) ≤ WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    apply (v.intValuation_le_pow_iff_mem a 1).2
    simpa using ha
  have hvalDiv : HeightOneSpectrum.valuation F v ((a : F) / unif v) ≤ 1 := by
    rw [map_div₀, localIntAux_localUniformizer_valuation]
    have hexpPos : 0 < WithZero.exp (-1 : ℤ) :=
      lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
    exact (div_le_one₀ hexpPos).2 hvalNum
  change ((((a : F) / unif v : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact hvalDiv

theorem localIntAux_localPsi_phaseErr (A : AddCharData F) (a b : 𝓞 F)
    (hab : a - b ∈ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) (((a : F) - b) / unif v)) = 1 := by
  exact A.integral v _ (localIntAux_localDiv_mem_integers (a - b) hab)

theorem localIntAux_localPsi_phaseCongr (A : AddCharData F) (a b : 𝓞 F)
    (hab : a - b ∈ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / unif v)) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((b : F) / unif v)) := by
  have harg : algebraMap F (v.adicCompletion F) (((a : F) - b) / unif v) =
      algebraMap F (v.adicCompletion F) ((a : F) / unif v) -
        algebraMap F (v.adicCompletion F) ((b : F) / unif v) := by
    have hF : ((a : F) - b) / unif v = (a : F) / unif v - (b : F) / unif v := by
      field_simp [unif_ne_zero v]
    rw [hF, map_sub]
  have hphase := localIntAux_localPsi_phaseErr (A := A) (v := v) a b hab
  have hrep : algebraMap F (v.adicCompletion F) ((a : F) / unif v) =
      algebraMap F (v.adicCompletion F) ((b : F) / unif v) +
        algebraMap F (v.adicCompletion F) (((a : F) - b) / unif v) := by
    rw [harg]
    abel
  rw [hrep, (A.ψ v).map_add_eq_mul, hphase, mul_one]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
