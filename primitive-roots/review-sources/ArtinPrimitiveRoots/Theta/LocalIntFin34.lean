import ArtinPrimitiveRoots.Theta.LocalIntFin33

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

attribute [local instance] localResidueMaximal localResidueField

theorem localIntAux_localTerminalScalar_center_eq (D : FieldData F) (A : AddCharData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (l : ℕ) (r : 𝓞 F ⧸ v.asIdeal) :
    localIntAux_localTerminalScalar D A l (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
      chiPow D v (algebraMap (𝓞 F) F r.out) (-2 * (l : ℤ)) *
        A.ψ v (algebraMap F (v.adicCompletion F) (-((r.out : F) / unif v))) := by
  classical
  by_cases hr : r = 0
  · subst r
    have hcball := localIntAux_completionResidueCenter_zero_mem_ball (v := v)
    have hcnot : (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
        v.adicCompletion F) ∉ localIntAux_localUnitShell v := by
      intro hc
      change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
        v.adicCompletion F) = 1 at hc
      change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
        v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) at hcball
      have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        norm_num
      have hle : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
        simpa [hc] using hcball
      exact (not_le_of_gt hlt) hle
    have hres0 : residue v (algebraMap (𝓞 F) F
        ((0 : 𝓞 F ⧸ v.asIdeal).out)) = 0 := by
      rw [localIntAux_localResidue_algebraMap]
      simpa using (Ideal.Quotient.mk_out (0 : 𝓞 F ⧸ v.asIdeal))
    simp [localIntAux_localTerminalScalar, hcnot, chiPow, hres0]
  · let a : 𝓞 F := r.out
    have hmk : Ideal.Quotient.mk v.asIdeal a = r := by
      simpa [a] using Ideal.Quotient.mk_out r
    have ha : a ∉ v.asIdeal := by
      intro hmem
      apply hr
      calc
        r = Ideal.Quotient.mk v.asIdeal a := hmk.symm
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hresne : residue v (algebraMap (𝓞 F) F a) ≠ 0 := by
      rw [localIntAux_localResidue_algebraMap, hmk]
      exact hr
    have haFne : (a : F) ≠ 0 := by
      intro hz
      have ha0 : a = 0 := (IsFractionRing.injective (𝓞 F) F) hz
      apply hr
      rw [← hmk]
      simp [ha0]
    let aF : Fˣ := Units.mk0 (a : F) haFne
    have hcu : (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ∈
        localIntAux_localUnitShell v := localIntAux_completionResidueCenter_val_one (v := v) r hr
    let cU : localIntAux_localUnitShell v := ⟨(localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F), hcu⟩
    have hunit : localIntAux_localUnitShell.unit cU = toLoc v aF := by
      apply Units.ext
      change (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
        (toLoc v aF : v.adicCompletion F)
      unfold localIntAux_completionResidueCenter
      change ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) r.out :
        v.adicCompletionIntegers F) : v.adicCompletion F) =
          algebraMap F (v.adicCompletion F) (a : F)
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply
        (R := 𝓞 F) (K := F) v a]
      change algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) =
        (algebraMap (𝓞 F) F a : v.adicCompletion F)
      rfl
    have hχ : localChi D v (localIntAux_localUnitShell.unit cU) = chi D v (a : F) := by
      rw [hunit]
      exact localIntAux_localChi_toLoc_integer_eq (v := v) D a ha aF rfl
    let j : ℤ := -2 * (l : ℤ)
    have hfield : localIntAux_localChiPowerField D j
        (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
        localChi D v (localIntAux_localUnitShell.unit cU) ^ j := by
      change (if hc' : (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ≠ 0 then
        localChi D v (Units.mk0 _ hc') ^ j else 0) = _
      rw [dif_pos (localIntAux_localUnitShell_ne_zero cU)]
      rfl
    have hpow : localIntAux_localChiPowerField D j
        (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
        chiPow D v (algebraMap (𝓞 F) F r.out) j := by
      rw [hfield, hχ]
      simp [chiPow, hresne, a, j]
    let πi : v.adicCompletion F :=
      (((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
    have hπi : πi = algebraMap F (v.adicCompletion F) ((unif v)⁻¹ : F) := by
      simp [πi, unifLoc, toLoc]
    have hcenter : (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (a : F) := by
      simp [localIntAux_completionResidueCenter, a]
    have harg : -(πi * (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)) =
        algebraMap F (v.adicCompletion F) (-((a : F) / unif v)) := by
      rw [hπi, hcenter, ← map_mul, ← map_neg]
      congr 1
      field_simp [unif_ne_zero v]
    have hphase : A.ψ v (-(πi * (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F))) =
        A.ψ v (algebraMap F (v.adicCompletion F) (-((a : F) / unif v))) := by
      rw [harg]
    simp only [localIntAux_localTerminalScalar, dif_pos hcu]
    rw [hpow, hphase]

theorem localIntAux_chi_congr_residue (D : FieldData F) (x y : F)
    (hxy : residue v x = residue v y) : chi D v x = chi D v y := by
  simp only [chi, chiAlg, hxy]

theorem localIntAux_chiPow_neg_residue (D : FieldData F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (j : ℤ) (x : 𝓞 F ⧸ v.asIdeal) :
    chiPow D v (algebraMap (𝓞 F) F (-x).out) j =
      chiPow D v (algebraMap (𝓞 F) F x.out) j := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field v.asIdeal
  by_cases hx : x = 0
  · subst x
    have hres : residue v (algebraMap (𝓞 F) F ((0 : R).out)) = 0 := by
      rw [localIntAux_localResidue_algebraMap]
      simpa using (Ideal.Quotient.mk_out (0 : R))
    simp [chiPow, hres]
  · let a : 𝓞 F := x.out
    have hmk : Ideal.Quotient.mk v.asIdeal a = x := by
      simpa [a] using Ideal.Quotient.mk_out x
    have ha : a ∉ v.asIdeal := by
      intro hmem
      apply hx
      calc
        x = Ideal.Quotient.mk v.asIdeal a := hmk.symm
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hresA : residue v (algebraMap (𝓞 F) F a) = x := by
      rw [localIntAux_localResidue_algebraMap]
      exact hmk
    have hresNegOut : residue v (algebraMap (𝓞 F) F (-x).out) = -x := by
      rw [localIntAux_localResidue_algebraMap]
      simpa using (Ideal.Quotient.mk_out (-x))
    have hmkNeg : Ideal.Quotient.mk v.asIdeal (-a) = -x := by
      rw [map_neg, hmk]
    have hresNegA : residue v (algebraMap (𝓞 F) F (-a)) = -x := by
      rw [localIntAux_localResidue_algebraMap]
      exact hmkNeg
    have hresNegOutNe : residue v (algebraMap (𝓞 F) F (-x).out) ≠ 0 := by
      rw [hresNegOut]
      exact neg_ne_zero.mpr hx
    have hresANe : residue v (algebraMap (𝓞 F) F a) ≠ 0 := by
      rw [hresA]
      exact hx
    have hresOutNe : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
      simpa [a] using hresANe
    have hnegNot : -a ∉ v.asIdeal := by
      intro hmem
      apply ha
      have hneg : -(-a) ∈ v.asIdeal := v.asIdeal.neg_mem hmem
      simpa using hneg
    have hvalA : HeightOneSpectrum.valuation F v (a : F) = 1 :=
      (localIntAux_localResidue_ne_zero_local (v := v) (a : F) (v.valuation_le_one a)).mp hresANe
    have hvalNegA : HeightOneSpectrum.valuation F v ((-a : 𝓞 F) : F) = 1 := by
      change (v.valuation F) (-(a : F)) = 1
      rw [(v.valuation F).map_neg]
      exact hvalA
    have hvalMinusOne : HeightOneSpectrum.valuation F v (-1 : F) = 1 := by
      calc
        HeightOneSpectrum.valuation F v (-1 : F) =
            HeightOneSpectrum.valuation F v (1 : F) := (v.valuation F).map_neg 1
        _ = 1 := by simp
    have haFne : (a : F) ≠ 0 := by
      intro hz
      have ha0 : a = 0 := (IsFractionRing.injective (𝓞 F) F) hz
      apply hx
      calc
        x = Ideal.Quotient.mk v.asIdeal a := hmk.symm
        _ = 0 := by simp [ha0]
    let aF : Fˣ := Units.mk0 (a : F) haFne
    have haFval : (aF : F) = (a : F) := rfl
    let negAF : Fˣ := -aF
    have hnegAFval : (negAF : F) = (-a : F) := rfl
    have hLocA : IsLocUnit v (toLoc v aF) := localIntAux_localToLoc_isLocUnit (v := v) aF hvalA
    have hLocNegA : IsLocUnit v (toLoc v negAF) := by
      exact localIntAux_localToLoc_isLocUnit (v := v) negAF (by simpa [hnegAFval] using hvalNegA)
    let mF : Fˣ := -1
    have hmFval : (mF : F) = (-1 : F) := rfl
    have hLocMinusOne : IsLocUnit v (toLoc v mF) :=
      localIntAux_localToLoc_isLocUnit (v := v) mF (by simpa [hmFval] using hvalMinusOne)
    have hmulUnit : negAF = mF * aF := by
      apply Units.ext
      simp [negAF, mF]
    have htoLocNeg : toLoc v negAF = toLoc v mF * toLoc v aF := by
      rw [hmulUnit]
      exact (toLoc v).map_mul mF aF
    have hchiA : localChi D v (toLoc v aF) = chi D v (a : F) :=
      localIntAux_localChi_toLoc_integer_eq (v := v) D a ha aF rfl
    have hchiNegA : localChi D v (toLoc v negAF) = chi D v ((-a : 𝓞 F) : F) := by
      exact localIntAux_localChi_toLoc_integer_eq (v := v) D (-a) hnegNot negAF rfl
    have hlocalMinusOne : localChi D v (toLoc v mF) = 1 := by
      have hBasic := localChi_basic (D := D) (v := v) hv
      have hminus : (toLoc v mF : (v.adicCompletion F)ˣ) = -1 := by
        apply Units.ext
        simp [toLoc, mF]
      rw [hminus]
      exact hBasic.2.1
    have hmulχ := (localChi_basic (D := D) (v := v) hv).2.2.1
      (toLoc v mF) (toLoc v aF) hLocMinusOne hLocA
    have hchiNeg : chi D v ((-a : 𝓞 F) : F) = chi D v (a : F) := by
      calc
        chi D v ((-a : 𝓞 F) : F) = localChi D v (toLoc v negAF) := hchiNegA.symm
        _ = localChi D v (toLoc v mF * toLoc v aF) := by rw [htoLocNeg]
        _ = localChi D v (toLoc v mF) * localChi D v (toLoc v aF) := hmulχ
        _ = localChi D v (toLoc v aF) := by rw [hlocalMinusOne]; simp
        _ = chi D v (a : F) := hchiA
    have hchiCongr : chi D v (algebraMap (𝓞 F) F (-x).out) =
        chi D v ((-a : 𝓞 F) : F) := by
      apply localIntAux_chi_congr_residue
      rw [hresNegOut, hresNegA]
    simp only [chiPow, if_neg hresNegOutNe, if_neg hresOutNe]
    rw [hchiCongr, hchiNeg]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
