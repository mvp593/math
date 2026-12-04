import ArtinPrimitiveRoots.Theta.AssembleExteriorPart006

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

lemma assembleAux_thetaExterior_localSymbol_factor
    (D : FieldData F) (S : SData F CE condη)
    (I c n : Ideal (𝓞 F)) (a cg ng ε : Fˣ)
    (hfactor : I = c * n ^ 3) (hA : S.IsGen (a : F) I)
    (hcg : S.IsGen (cg : F) c) (hng : S.IsGen (ng : F) n)
    (hε : ε ∈ S.US) (hdecomp : a = ε ^ 6 * (cg * ng ^ 3))
    (hsq : Squarefree c) (v : FinPlace F) (hv : v ∉ S.Sf) :
    localChi D v (unitPart v (toLoc v a)) ^ (2 * ordv v (toLoc v a)) =
      if v.asIdeal ∣ c then chi D v ((cg : F) / unif v) ^ 2 else 1 := by
  classical
  let i : ℕ := (Associates.mk v.asIdeal).count (Associates.mk c).factors
  let j : ℕ := (Associates.mk v.asIdeal).count (Associates.mk n).factors
  let e : ℤ := ordv v (toLoc v a)
  have hcountc : FractionalIdeal.count F v
      (c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (i : ℤ) := by
    rw [FractionalIdeal.count_coe F v hcg.1.1]
  have hcountn : FractionalIdeal.count F v
      (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (j : ℤ) := by
    rw [FractionalIdeal.count_coe F v hng.1.1]
  have hcountProd : FractionalIdeal.count F v
      ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (i : ℤ) + 3 * (j : ℤ) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
      FractionalIdeal.count_mul F v
        (FractionalIdeal.coeIdeal_ne_zero.mpr hcg.1.1)
        (pow_ne_zero 3 (FractionalIdeal.coeIdeal_ne_zero.mpr hng.1.1)),
      FractionalIdeal.count_pow, hcountc, hcountn]
    ring
  have hcountA : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) =
      (i : ℤ) + 3 * (j : ℤ) := by
    calc
      _ = FractionalIdeal.count F v
          (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hA.2.2 v hv
      _ = FractionalIdeal.count F v
          ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
            rw [hfactor]
      _ = _ := hcountProd
  have he : e = (i : ℤ) + 3 * (j : ℤ) := by
    dsimp [e]
    calc
      ordv v (toLoc v a) =
          FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) :=
        (assembleAux_thetaExterior_count_principal_eq_ordv v a).symm
      _ = _ := hcountA
  have heord : ordv v (toLoc v a) = (i : ℤ) + 3 * (j : ℤ) := by
    simpa [e] using he
  have hile : i ≤ 1 :=
    assembleAux_thetaExterior_count_le_one_of_squarefree v c hcg.1.1 hsq
  have hdivCount : v.asIdeal ∣ c → i = 1 := by
    intro hdiv
    exact assembleAux_thetaExterior_count_eq_one_of_dvd_squarefree v c hcg.1.1 hsq hdiv
  have hnotdivCount : ¬v.asIdeal ∣ c → i = 0 := by
    intro hnotdiv
    by_contra hne
    exact hnotdiv ((Associates.count_ne_zero_iff_dvd hcg.1.1 v.irreducible).mp
      (by simpa [i] using hne))
  let π : Fˣ := Units.mk0 (unif v) (unif_ne_zero v)
  have hπ : HeightOneSpectrum.valuation F v (π : F) = WithZero.exp (-1 : ℤ) :=
    assembleAux_thetaExterior_val_unif v
  have hvalcg : HeightOneSpectrum.valuation F v (cg : F) = WithZero.exp (-(i : ℤ)) := by
    have h := assembleAux_thetaExterior_genVal S c cg hcg v hv
    rw [hcountc] at h
    exact h
  have hvalng : HeightOneSpectrum.valuation F v (ng : F) = WithZero.exp (-(j : ℤ)) := by
    have h := assembleAux_thetaExterior_genVal S n ng hng v hv
    rw [hcountn] at h
    exact h
  have hvalε : HeightOneSpectrum.valuation F v (ε : F) = 1 := by
    have hε' : ε ∈ (S.Sf : Set (FinPlace F)).unit F := by
      simpa [SData.US] using hε
    exact Set.unit_valuation_eq_one (S.Sf : Set (FinPlace F)) F ⟨ε, hε'⟩ hv
  let xC : Fˣ := cg / π ^ (i : ℤ)
  let xN : Fˣ := ng / π ^ (j : ℤ)
  let xA : Fˣ := a / π ^ e
  have hvalxC : HeightOneSpectrum.valuation F v (xC : F) = 1 := by
    change HeightOneSpectrum.valuation F v ((cg / π ^ (i : ℤ) : Fˣ) : F) = 1
    rw [Units.val_div_eq_div_val, map_div₀, hvalcg,
      assembleAux_thetaExterior_val_units_zpow v π (i : ℤ) hπ]
    simp
  have hvalxN : HeightOneSpectrum.valuation F v (xN : F) = 1 := by
    change HeightOneSpectrum.valuation F v ((ng / π ^ (j : ℤ) : Fˣ) : F) = 1
    rw [Units.val_div_eq_div_val, map_div₀, hvalng,
      assembleAux_thetaExterior_val_units_zpow v π (j : ℤ) hπ]
    simp
  have hvalε6 : HeightOneSpectrum.valuation F v ((ε ^ 6 : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hvalε]
    simp
  have hvalxN3 : HeightOneSpectrum.valuation F v ((xN ^ 3 : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hvalxN]
    simp
  have hX : xA = ε ^ 6 * xC * xN ^ 3 := by
    have hπfac : π ^ ((i : ℤ) + (j : ℤ) * 3) =
        π ^ (i : ℤ) * (π ^ (j : ℤ)) ^ 3 := by
      rw [zpow_add, zpow_mul]
      rfl
    have he' : e = (i : ℤ) + (j : ℤ) * 3 := by rw [he]; ring
    calc
      xA = a / (π ^ (i : ℤ) * (π ^ (j : ℤ)) ^ 3) := by
        change a / π ^ e = _
        rw [he', hπfac]
      _ = ε ^ 6 * (cg * ng ^ 3) /
            (π ^ (i : ℤ) * (π ^ (j : ℤ)) ^ 3) := by rw [hdecomp]
      _ = ε ^ 6 * (cg / π ^ (i : ℤ)) * (ng / π ^ (j : ℤ)) ^ 3 := by
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        rw [mul_inv_rev]
        ac_rfl
  have hcounta : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = e := by
    simpa [e] using assembleAux_thetaExterior_count_principal_eq_ordv v a
  have hvala : HeightOneSpectrum.valuation F v (a : F) = WithZero.exp (-e) :=
    assembleAux_thetaExterior_valOfPrincipalCount v a e hcounta
  have hvalxA : HeightOneSpectrum.valuation F v (xA : F) = 1 := by
    change HeightOneSpectrum.valuation F v ((a / π ^ e : Fˣ) : F) = 1
    rw [Units.val_div_eq_div_val, map_div₀, hvala,
      assembleAux_thetaExterior_val_units_zpow v π e hπ]
    simp
  have hlocal : localChi D v (unitPart v (toLoc v a)) = chi D v (xA : F) := by
    have h := assembleAux_thetaExterior_localChi_unitPart_eq_chi D S v hv a e rfl
    simpa [xA, π, e] using h
  have hchiε6 : chi D v ((ε ^ 6 : Fˣ) : F) = 1 := by
    calc
      chi D v ((ε ^ 6 : Fˣ) : F) = chi D v (ε : F) ^ (6 : ℕ) :=
        assembleAux_thetaExterior_chi_pow_nat D S v hv (ε : F) hvalε 6
      _ = 1 := assembleAux_thetaExterior_chi_six_of_unit D S v hv (ε : F) hvalε
  have hchiX : chi D v (xA : F) =
      chi D v (xC : F) * chi D v (xN : F) ^ 3 := by
    have hvalProd : HeightOneSpectrum.valuation F v
        (((ε ^ 6 : Fˣ) : F) * (xC : F)) = 1 := by
      rw [map_mul, hvalε6, hvalxC]
      simp
    calc
      chi D v (xA : F) =
          chi D v (((ε ^ 6 : Fˣ) : F) * (xC : F) * (xN : F) ^ 3) := by
            have hxArg : (xA : F) =
                ((ε ^ 6 : Fˣ) : F) * (xC : F) * (xN : F) ^ 3 := by
              simpa only [Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] using
                congrArg (fun u : Fˣ => (u : F)) hX
            rw [hxArg]
      _ = chi D v (((ε ^ 6 : Fˣ) : F) * (xC : F)) *
            chi D v ((xN : F) ^ 3) :=
        (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chi_mul v hv
          (((ε ^ 6 : Fˣ) : F) * (xC : F)) ((xN : F) ^ 3)
          hvalProd.le (by rw [map_pow, hvalxN]; simp)
      _ = chi D v ((ε ^ 6 : Fˣ) : F) * chi D v (xC : F) *
            chi D v (xN : F) ^ 3 := by
          rw [(ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chi_mul v hv
            ((ε ^ 6 : Fˣ) : F) (xC : F) hvalε6.le hvalxC.le,
            assembleAux_thetaExterior_chi_pow_nat D S v hv (xN : F) hvalxN 3]
      _ = chi D v (xC : F) * chi D v (xN : F) ^ 3 := by rw [hchiε6, one_mul]
  have hchiC6 : chi D v (xC : F) ^ (6 : ℕ) = 1 :=
    assembleAux_thetaExterior_chi_six_of_unit D S v hv (xC : F) hvalxC
  have hchiN6 : chi D v (xN : F) ^ (6 : ℕ) = 1 :=
    assembleAux_thetaExterior_chi_six_of_unit D S v hv (xN : F) hvalxN
  have hiNat : i = 0 ∨ i = 1 := by omega
  have hpow : chi D v (xA : F) ^ (2 * e) =
      if i = 0 then 1 else chi D v (xC : F) ^ 2 := by
    rw [hchiX, he]
    have hcast : ((2 * (i + 3 * j) : ℕ) : ℤ) =
        2 * ((i : ℤ) + 3 * (j : ℤ)) := by norm_num
    rw [← hcast, zpow_natCast]
    exact assembleAux_thetaExterior_chi_mod_six (chi D v (xC : F)) (chi D v (xN : F))
      hchiC6 hchiN6 i j hiNat
  have hlocalPow :
      localChi D v (unitPart v (toLoc v a)) ^ (2 * ordv v (toLoc v a)) =
        if i = 0 then 1 else chi D v (xC : F) ^ 2 := by
    rw [hlocal]
    exact hpow
  by_cases hdiv : v.asIdeal ∣ c
  · have hi : i = 1 := hdivCount hdiv
    rw [hlocalPow]
    simp [hi, hdiv, xC, π]
  · have hi : i = 0 := hnotdivCount hdiv
    rw [hlocalPow]
    simp [hi, hdiv]


end Assemble

end ArtinPrimitiveRoots.A1.Theta
