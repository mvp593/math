import ArtinPrimitiveRoots.Theta.LocalIntFin34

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

theorem localIntAux_chi_algebraMap_pow_six (D : FieldData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (a : 𝓞 F) (ha : a ∉ v.asIdeal) :
    chi D v (algebraMap (𝓞 F) F a) ^ (6 : ℕ) = 1 := by
  have hval : HeightOneSpectrum.valuation F v (a : F) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := a)).2 ha
  have haFne : (a : F) ≠ 0 := by
    intro hz
    have ha0 : a = 0 := (IsFractionRing.injective (𝓞 F) F) hz
    exact ha (by simpa [ha0])
  let aF : Fˣ := Units.mk0 (a : F) haFne
  have hLoc : IsLocUnit v (toLoc v aF) := localIntAux_localToLoc_isLocUnit (v := v) aF hval
  have hχ := (localChi_basic (D := D) (v := v) hv).2.2.2.1 (toLoc v aF) hLoc
  have hχeq : localChi D v (toLoc v aF) = chi D v (algebraMap (𝓞 F) F a) :=
    localIntAux_localChi_toLoc_integer_eq (v := v) D a ha aF rfl
  rw [← hχeq]
  exact hχ

theorem localIntAux_gaussLoc_six (D : FieldData F) (A : AddCharData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (m : ℤ)
    [Fintype (𝓞 F ⧸ v.asIdeal)] :
    gaussLoc D A v (6 * m) = -((qv v : ℂ) ^ (-(1 / 2 : ℂ))) := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field v.asIdeal
  letI : Finite R := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let term (r : R) : ℂ :=
    chiPow D v (algebraMap (𝓞 F) F r.out) (6 * m) *
      A.ψ v (algebraMap F (v.adicCompletion F) ((r.out : F) / unif v))
  have hψne : localIntAux_localAddChar (v := v) A ≠ 1 := localIntAux_localAddChar_ne_one A hd
  have hψsum : ∑ r : R, localIntAux_localAddChar (v := v) A r = 0 :=
    AddChar.sum_eq_zero_of_ne_one hψne
  have hdelta : ∑ r : R, (if r = 0 then (1 : ℂ) else 0) = 1 := by simp
  have hterm (r : R) : term r = localIntAux_localAddChar (v := v) A r -
      (if r = 0 then (1 : ℂ) else 0) := by
    by_cases hr : r = 0
    · subst r
      have hres : residue v (algebraMap (𝓞 F) F ((0 : R).out)) = 0 := by
        rw [localIntAux_localResidue_algebraMap]
        simpa using (Ideal.Quotient.mk_out (0 : R))
      simp [term, chiPow, hres]
    · have hmk : Ideal.Quotient.mk v.asIdeal r.out = r := Ideal.Quotient.mk_out r
      have ha : r.out ∉ v.asIdeal := by
        intro hmem
        apply hr
        calc
          r = Ideal.Quotient.mk v.asIdeal r.out := hmk.symm
          _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have hres : residue v (algebraMap (𝓞 F) F r.out) ≠ 0 := by
        rw [localIntAux_localResidue_algebraMap, hmk]
        exact hr
      have hχ6 := localIntAux_chi_algebraMap_pow_six D hv r.out ha
      have hχ6z : chi D v (algebraMap (𝓞 F) F r.out) ^ (6 : ℤ) = 1 := by
        exact_mod_cast hχ6
      have hpow : chi D v (algebraMap (𝓞 F) F r.out) ^ (6 * m) = 1 := by
        rw [zpow_mul, hχ6z]
        simp
      have hchiPow : chiPow D v (algebraMap (𝓞 F) F r.out) (6 * m) = 1 := by
        simp only [chiPow, if_neg hres]
        exact hpow
      simp [term, hchiPow, hr]
  have hsum : ∑ r : R, term r = -1 := by
    calc
      _ = ∑ r : R, (localIntAux_localAddChar (v := v) A r -
            (if r = 0 then (1 : ℂ) else 0)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hterm r
      _ = (∑ r : R, localIntAux_localAddChar (v := v) A r) -
            ∑ r : R, (if r = 0 then (1 : ℂ) else 0) := by
        rw [Finset.sum_sub_distrib]
      _ = -1 := by rw [hψsum, hdelta]; ring
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqnorm :
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        (qv v : ℂ) ^ (-(1 / 2 : ℂ)) := by
    change (((qv v) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_cpow hqpos.le]
    congr 1
    simp
  calc
    gaussLoc D A v (6 * m) =
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ r : R, term r := by
      unfold gaussLoc
      have hfinsum (f : R → ℂ) : (∑ᶠ r : R, f r) = ∑ r : R, f r :=
        finsum_eq_sum_of_fintype f
      rw [hfinsum]
    _ = -((qv v : ℂ) ^ (-(1 / 2 : ℂ))) := by rw [hqnorm, hsum]; ring

theorem localIntAux_localPsi_phase_neg_residue (A : AddCharData F) (r : 𝓞 F ⧸ v.asIdeal) :
    A.ψ v (algebraMap F (v.adicCompletion F) (-(((-r).out : F) / unif v))) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((r.out : F) / unif v)) := by
  have hmkNeg : Ideal.Quotient.mk v.asIdeal (-((-r).out)) = r := by
    have h := Ideal.Quotient.mk_out (-r)
    calc
      _ = -Ideal.Quotient.mk v.asIdeal ((-r).out) := by rw [map_neg]
      _ = -(-r) := by rw [h]
      _ = r := by simp
  have hmk : Ideal.Quotient.mk v.asIdeal r.out = r := Ideal.Quotient.mk_out r
  have hquot : Ideal.Quotient.mk v.asIdeal (-((-r).out)) =
      Ideal.Quotient.mk v.asIdeal r.out := hmkNeg.trans hmk.symm
  have hmem : -((-r).out) - r.out ∈ v.asIdeal := Ideal.Quotient.eq.mp hquot
  have hphase := localIntAux_localPsi_phaseCongr (A := A) (v := v) (-((-r).out)) r.out hmem
  have harg : -(((-r).out : F) / unif v) = (-((-r).out : F)) / unif v := by
    rw [neg_div]
  rw [harg]
  exact hphase

theorem localIntAux_localTerminalScalar_integral_gauss (D : FieldData F) (A : AddCharData F)
    (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (l : ℕ)
    [Fintype (𝓞 F ⧸ v.asIdeal)] :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localTerminalScalar D A l x ∂μ.μ =
      (qv v : ℂ) ^ (-(1 / 2 : ℂ)) * gaussLoc D A v (-2 * (l : ℤ)) := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field v.asIdeal
  letI : Finite R := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let termNeg : R → ℂ := fun r =>
    chiPow D v (algebraMap (𝓞 F) F r.out) (-2 * (l : ℤ)) *
      A.ψ v (algebraMap F (v.adicCompletion F) (-((r.out : F) / unif v)))
  let termPos : R → ℂ := fun r =>
    chiPow D v (algebraMap (𝓞 F) F r.out) (-2 * (l : ℤ)) *
      A.ψ v (algebraMap F (v.adicCompletion F) ((r.out : F) / unif v))
  have hvol (r : R) :
      ((μ.μ.real (localIntAux_completionResidueFiber (v := v) r) : ℝ) : ℂ) =
        (qv v : ℂ)⁻¹ := by
    rw [localIntAux_completionResidueFiber_realMeasure μ r]
    simp
  have hcenter (r : R) :
      localIntAux_localTerminalScalar D A l (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
        termNeg r := by
    simpa [termNeg] using localIntAux_localTerminalScalar_center_eq D A hv l r
  have hI : ∫ x in localIntAux_localUnitShell v, localIntAux_localTerminalScalar D A l x ∂μ.μ =
      (qv v : ℂ)⁻¹ * ∑ r : R, termNeg r := by
    rw [localIntAux_localTerminalScalar_integral_fiber_sum D A μ hv l]
    calc
      _ = ∑ r : R, (qv v : ℂ)⁻¹ * termNeg r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hvol, hcenter]
      _ = (qv v : ℂ)⁻¹ * ∑ r : R, termNeg r := by rw [Finset.mul_sum]
  have hterm (r : R) : termNeg (-r) = termPos r := by
    dsimp [termNeg, termPos]
    rw [localIntAux_chiPow_neg_residue D hv (-2 * (l : ℤ)) r, localIntAux_localPsi_phase_neg_residue A r]
  have hsum : (∑ r : R, termNeg r) = ∑ r : R, termPos r := by
    calc
      _ = ∑ r : R, termNeg (-r) := (Equiv.sum_comp (Equiv.neg R) termNeg).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hterm r
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqnorm :
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        (qv v : ℂ) ^ (-(1 / 2 : ℂ)) := by
    change (((qv v) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_cpow hqpos.le]
    congr 1
    simp
  have hgauss : gaussLoc D A v (-2 * (l : ℤ)) =
      (qv v : ℂ) ^ (-(1 / 2 : ℂ)) * ∑ r : R, termPos r := by
    unfold gaussLoc
    have hfinsum (f : R → ℂ) : (∑ᶠ r : R, f r) = ∑ r : R, f r :=
      finsum_eq_sum_of_fintype f
    rw [hfinsum, hqnorm]
  have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  have hhalf : (qv v : ℂ) ^ (-(1 / 2 : ℂ)) *
      (qv v : ℂ) ^ (-(1 / 2 : ℂ)) = (qv v : ℂ)⁻¹ := by
    calc
      _ = (qv v : ℂ) ^ (-(1 / 2 : ℂ) + -(1 / 2 : ℂ)) :=
        (Complex.cpow_add _ _ hqne).symm
      _ = (qv v : ℂ) ^ (-1 : ℂ) := by congr 1 <;> ring
      _ = (qv v : ℂ)⁻¹ := Complex.cpow_neg_one _
  rw [hI, hsum]
  calc
    (qv v : ℂ)⁻¹ * ∑ r : R, termPos r =
        ((qv v : ℂ) ^ (-(1 / 2 : ℂ)) *
          (qv v : ℂ) ^ (-(1 / 2 : ℂ))) * ∑ r : R, termPos r := by rw [hhalf]
    _ = (qv v : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((qv v : ℂ) ^ (-(1 / 2 : ℂ)) * ∑ r : R, termPos r) := by ring
    _ = (qv v : ℂ) ^ (-(1 / 2 : ℂ)) * gaussLoc D A v (-2 * (l : ℤ)) := by rw [hgauss]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
