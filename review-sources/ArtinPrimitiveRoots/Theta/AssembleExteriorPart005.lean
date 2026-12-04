import ArtinPrimitiveRoots.Theta.AssembleExteriorPart004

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

lemma assembleAux_thetaExterior_chiIdealPow_prime (D : FieldData F) (v : FinPlace F)
    (x : F) (j : ℤ) : chiIdealPow D v.asIdeal x j = chiPow D v x j := by
  have hnf : UniqueFactorizationMonoid.normalizedFactors v.asIdeal = {v.asIdeal} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible]
    simp [normalize_eq]
  simp [chiIdealPow, hnf, v.isPrime, v.ne_bot]

lemma assembleAux_thetaExterior_prod_primes_ne_bot (T : Finset (FinPlace F)) :
    (∏ v ∈ T, v.asIdeal) ≠ (⊥ : Ideal (𝓞 F)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
      rw [Finset.prod_insert hv]
      intro hzero
      rw [Ideal.mul_eq_bot] at hzero
      rcases hzero with hzero | hzero
      · exact v.ne_bot hzero
      · exact ih hzero

lemma assembleAux_thetaExterior_chiIdealPow_prod_primes
    (D : FieldData F) (S : SData F CE condη) (T : Finset (FinPlace F))
    (x : F) (e : ℤ) :
    chiIdealPow D (∏ v ∈ T, v.asIdeal) x e =
      ∏ v ∈ T, chiPow D v x e := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  induction T using Finset.induction_on with
  | empty =>
      simpa using SB.ideal_one x e
  | @insert v T hv ih =>
      rw [Finset.prod_insert hv]
      rw [SB.ideal_mul v.asIdeal (∏ w ∈ T, w.asIdeal) v.ne_bot
        (assembleAux_thetaExterior_prod_primes_ne_bot T) x e]
      rw [assembleAux_thetaExterior_chiIdealPow_prime D v x e, ih]
      rw [Finset.prod_insert hv]

lemma assembleAux_thetaExterior_phaseScale (A : AddCharData F) (v : FinPlace F)
    (p π : Fˣ)
    (hpval : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ))
    (hπval : HeightOneSpectrum.valuation F v (π : F) = WithZero.exp (-1 : ℤ))
    (u₀ t₀ : 𝓞 F)
    (hclose : HeightOneSpectrum.valuation F v ((p : F) / (π : F) - (u₀ : F)) < 1)
    (ht₀u₀ : t₀ - u₀ ∈ v.asIdeal) (y : 𝓞 F) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((y : F) * (t₀ : F) / (p : F))) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((y : F) / (π : F))) := by
  have hcloseLe : HeightOneSpectrum.valuation F v ((p : F) / (π : F) - (u₀ : F)) ≤
      WithZero.exp (-1 : ℤ) :=
    assembleAux_thetaExterior_val_lt_one_le_exp_neg_one v _ hclose
  have ht₀u₀val : HeightOneSpectrum.valuation F v ((t₀ : F) - (u₀ : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    change v.valuation F (algebraMap (𝓞 F) F (t₀ - u₀)) ≤ WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem (t₀ - u₀) 1).2 (by simpa using ht₀u₀)
  have hu₀ratio : HeightOneSpectrum.valuation F v ((u₀ : F) - (p : F) / (π : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    rw [show (u₀ : F) - (p : F) / (π : F) = -((p : F) / (π : F) - (u₀ : F)) by ring,
      Valuation.map_neg]
    exact hcloseLe
  have hdelta : HeightOneSpectrum.valuation F v ((t₀ : F) - (p : F) / (π : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    rw [show (t₀ : F) - (p : F) / (π : F) =
      ((t₀ : F) - u₀) + ((u₀ : F) - (p : F) / (π : F)) by ring]
    exact (v.valuation F).map_add_le ht₀u₀val hu₀ratio
  have hyval : HeightOneSpectrum.valuation F v (y : F) ≤ 1 := v.valuation_le_one y
  have hnum : HeightOneSpectrum.valuation F v
      ((y : F) * ((t₀ : F) - (p : F) / (π : F))) ≤
        HeightOneSpectrum.valuation F v (p : F) := by
    rw [map_mul]
    calc
      _ ≤ 1 * HeightOneSpectrum.valuation F v ((t₀ : F) - (p : F) / (π : F)) :=
        mul_le_mul_of_nonneg_right hyval
          (WithZero.zero_le (HeightOneSpectrum.valuation F v ((t₀ : F) - (p : F) / (π : F))))
      _ = HeightOneSpectrum.valuation F v ((t₀ : F) - (p : F) / (π : F)) := by simp
      _ ≤ WithZero.exp (-1 : ℤ) := hdelta
      _ = HeightOneSpectrum.valuation F v (p : F) := hpval.symm
  have harg : ((y : F) * (t₀ : F) / (p : F)) - (y : F) / (π : F) =
      ((y : F) * ((t₀ : F) - (p : F) / (π : F))) / (p : F) := by
    field_simp [Units.ne_zero p, Units.ne_zero π] <;> ring
  have hval : HeightOneSpectrum.valuation F v
      (((y : F) * (t₀ : F) / (p : F)) - (y : F) / (π : F)) ≤ 1 := by
    rw [harg, map_div₀]
    have hp_pos : 0 < HeightOneSpectrum.valuation F v (p : F) :=
      lt_of_le_of_ne zero_le (Ne.symm (by rw [hpval]; exact WithZero.exp_ne_zero))
    exact (div_le_one₀ hp_pos).2 hnum
  exact assembleAux_thetaExterior_psiCongr A v _ _ hval

lemma assembleAux_thetaExterior_gammaPrime (D : FieldData F) (S : SData F CE condη)
    (A : AddCharData F) (v : FinPlace F) (hv : v ∉ S.Sf) (p : Fˣ)
    (hp : S.IsGen (p : F) v.asIdeal) :
    gamma D S A 2 v.asIdeal (p : F) =
      chi D v ((p : F) / unif v) ^ 2 * g2 D A v := by
  classical
  letI : Field (𝓞 F ⧸ v.asIdeal) := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  have hcountP : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) = 1 := by
    calc
      _ = FractionalIdeal.count F v
          (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hp.2.2 v hv
      _ = 1 := FractionalIdeal.count_self F v
  have hvalP : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ) := by
    simpa [hcountP] using assembleAux_thetaExterior_valOfPrincipalCount v p 1 hcountP
  have hvalπ : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
    simpa [unif] using (v.valuation_exists_uniformizer F).choose_spec
  let π : Fˣ := Units.mk0 (unif v) (unif_ne_zero v)
  have hvalπ' : HeightOneSpectrum.valuation F v (π : F) = WithZero.exp (-1 : ℤ) := by
    exact hvalπ
  let r : Fˣ := p / π
  have hvalr : HeightOneSpectrum.valuation F v (r : F) = 1 := by
    simpa [r, Units.val_div_eq_div_val, map_div₀, hvalP, hvalπ']
  have hlocUnit : IsLocUnit v (toLoc v r) := assembleAux_thetaExterior_toLocIsLocUnit v r hvalr
  obtain ⟨u₀, hu₀, happrox⟩ := assembleAux_thetaExterior_localUnitApproximant v (toLoc v r) hlocUnit
  have hclose : HeightOneSpectrum.valuation F v ((r : F) - (u₀ : F)) < 1 := by
    have happrox' : Valued.v
        (algebraMap F (v.adicCompletion F) ((r : F) - (u₀ : F))) < 1 := by
      change Valued.v ((toLoc v r : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F u₀)) < 1 at happrox
      have hcast : (toLoc v r : v.adicCompletion F) =
          algebraMap F (v.adicCompletion F) (r : F) := rfl
      rw [hcast, ← map_sub] at happrox
      exact happrox
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using happrox'
  have hresr : residue v (r : F) = Ideal.Quotient.mk v.asIdeal u₀ := by
    have hcongr := assembleAux_thetaExterior_residueCongr v (r : F) (u₀ : F)
      (le_of_eq hvalr) (v.valuation_le_one u₀) hclose
    rw [hcongr, assembleAux_thetaExterior_residueAlgMap]
  let t : 𝓞 F ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal u₀
  have ht_nonzero : t ≠ 0 := by
    intro ht
    exact hu₀ ((Ideal.Quotient.eq_zero_iff_mem).1 (by simpa [t] using ht))
  have ht_out : Ideal.Quotient.mk v.asIdeal t.out = t := by simp
  have ht_res : residue v (t.out : F) = residue v (r : F) := by
    calc
      residue v (t.out : F) = Ideal.Quotient.mk v.asIdeal t.out :=
        assembleAux_thetaExterior_residueAlgMap v t.out
      _ = t := ht_out
      _ = residue v (r : F) := hresr.symm
  have ht_out_mem : t.out - u₀ ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hzero : Ideal.Quotient.mk v.asIdeal (t.out - u₀) = 0 := by
      rw [map_sub, ht_out]
      simp [t]
    exact hzero
  have hvalOutU : HeightOneSpectrum.valuation F v ((t.out : F) - (u₀ : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    change v.valuation F (algebraMap (𝓞 F) F (t.out - u₀)) ≤ WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem (t.out - u₀) 1).2 (by simpa using ht_out_mem)
  have hcloseLe : HeightOneSpectrum.valuation F v ((r : F) - (u₀ : F)) ≤
      WithZero.exp (-1 : ℤ) :=
    assembleAux_thetaExterior_val_lt_one_le_exp_neg_one v _ hclose
  have hvalOutR : HeightOneSpectrum.valuation F v ((t.out : F) - (r : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    rw [show (t.out : F) - (r : F) =
      ((t.out : F) - (u₀ : F)) + ((u₀ : F) - (r : F)) by ring]
    have hu0r : HeightOneSpectrum.valuation F v ((u₀ : F) - (r : F)) ≤
        WithZero.exp (-1 : ℤ) := by
      rw [show (u₀ : F) - (r : F) = -((r : F) - (u₀ : F)) by ring,
        Valuation.map_neg]
      exact hcloseLe
    exact (v.valuation F).map_add_le hvalOutU hu0r
  obtain ⟨hchars, _, hψData⟩ :=
    ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR D S A v hv p hp
  obtain ⟨χ₂, hχ₂⟩ := hchars 2
  obtain ⟨ψc, _, hψc⟩ := hψData
  have hχt : χ₂ t = chi D v (r : F) ^ 2 := by
    have hresOut : residue v (algebraMap (𝓞 F) F t.out) = residue v (r : F) := by
      change residue v (t.out : F) = residue v (r : F)
      exact ht_res
    have hresOutNe : residue v (algebraMap (𝓞 F) F t.out) ≠ 0 := by
      rw [hresOut]
      exact assembleAux_thetaExterior_residueNeZeroOfValOne v (r : F) hvalr
    have hchiOut := assembleAux_thetaExterior_chiCongr D v
      (algebraMap (𝓞 F) F t.out) (r : F) hresOut
    rw [hχ₂ t, chiPow, if_neg hresOutNe]
    change chi D v (algebraMap (𝓞 F) F t.out) ^ 2 = chi D v (r : F) ^ 2
    exact congrArg (fun z : ℂ => z ^ 2) hchiOut
  have honeDiff : (1 : 𝓞 F ⧸ v.asIdeal).out - (1 : 𝓞 F) ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hout1 : Ideal.Quotient.mk v.asIdeal (1 : 𝓞 F ⧸ v.asIdeal).out = 1 := by simp
    rw [map_sub, hout1]
    simp
  have honeNum (x : 𝓞 F ⧸ v.asIdeal) :
      x.out * (1 : 𝓞 F ⧸ v.asIdeal).out - x.out ∈ v.asIdeal := by
    have hmem : x.out * ((1 : 𝓞 F ⧸ v.asIdeal).out - 1) ∈ v.asIdeal :=
      v.asIdeal.mul_mem_left x.out honeDiff
    rw [show x.out * (1 : 𝓞 F ⧸ v.asIdeal).out - x.out =
      x.out * ((1 : 𝓞 F ⧸ v.asIdeal).out - 1) by ring]
    exact hmem
  have hψone (x : 𝓞 F ⧸ v.asIdeal) :
      ψc x = A.ψ v (algebraMap F (v.adicCompletion F)
        ((x.out : F) / (p : F))) := by
    have h := hψc (1 : 𝓞 F ⧸ v.asIdeal) x
    have hmul : (1 : 𝓞 F ⧸ v.asIdeal) * x = x := one_mul x
    rw [hmul] at h
    calc
      ψc x = A.ψ v (algebraMap F (v.adicCompletion F)
          ((x.out : F) * ((1 : 𝓞 F ⧸ v.asIdeal).out : F) / (p : F))) := h
      _ = A.ψ v (algebraMap F (v.adicCompletion F) ((x.out : F) / (p : F))) :=
        assembleAux_thetaExterior_phaseCongr A v p hvalP (x.out * (1 : 𝓞 F ⧸ v.asIdeal).out)
          x.out (honeNum x)
  have hψnegOne (x : 𝓞 F ⧸ v.asIdeal) :
      ψc (-x) = A.ψ v (algebraMap F (v.adicCompletion F) (-((x.out : F) / (p : F)))) := by
    calc
      ψc (-x) = (ψc x)⁻¹ := AddChar.map_neg_eq_inv ψc x
      _ = (A.ψ v (algebraMap F (v.adicCompletion F) ((x.out : F) / (p : F))))⁻¹ := by
        rw [hψone x]
      _ = A.ψ v (algebraMap F (v.adicCompletion F) (-((x.out : F) / (p : F)))) :=
        by
          simpa only [map_neg] using
            (AddChar.map_neg_eq_inv (A.ψ v)
              (algebraMap F (v.adicCompletion F) ((x.out : F) / (p : F)))).symm
  have hψscaled (y : 𝓞 F ⧸ v.asIdeal) :
      ψc (t * y) = A.ψ v (algebraMap F (v.adicCompletion F)
        ((y.out : F) / (π : F))) := by
    calc
      ψc (t * y) = A.ψ v (algebraMap F (v.adicCompletion F)
          ((algebraMap (𝓞 F) F y.out * algebraMap (𝓞 F) F t.out) / (p : F))) :=
        hψc t y
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
          ((y.out : F) * (t.out : F) / (p : F))) := by rfl
      _ = A.ψ v (algebraMap F (v.adicCompletion F) ((y.out : F) / (π : F))) :=
        assembleAux_thetaExterior_phaseScale A v p π hvalP hvalπ' u₀ t.out
          (by simpa [r] using hclose) ht_out_mem y.out
  have hsixNotMem : (6 : 𝓞 F) ∉ v.asIdeal := by
    intro h6
    exact hv (S.over6 v h6)
  have hchiNeg : chi D v (-1 : F) = 1 := by
    have hvalneg : HeightOneSpectrum.valuation F v (-1 : F) = 1 := by simp
    have hlocal := assembleAux_thetaExterior_localChiToLoc D v (-1 : Fˣ) hvalneg
    have hlocalOne := (localChi_basic (D := D) (v := v) hsixNotMem).2.1
    have htoLocNeg : toLoc v (-1 : Fˣ) = (-1 : (v.adicCompletion F)ˣ) := by
      apply Units.ext
      simp [toLoc]
    calc
      chi D v (-1 : F) = localChi D v (toLoc v (-1 : Fˣ)) := hlocal.symm
      _ = 1 := by rw [htoLocNeg]; exact hlocalOne
  have hresNeg : residue v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) =
      residue v (-1 : F) := by
    calc
      residue v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) =
          Ideal.Quotient.mk v.asIdeal ((-1 : 𝓞 F ⧸ v.asIdeal).out) :=
        assembleAux_thetaExterior_residueAlgMap v _
      _ = (-1 : 𝓞 F ⧸ v.asIdeal) := by simp
      _ = residue v (-1 : F) := by
        have h := assembleAux_thetaExterior_residueAlgMap v (-1 : 𝓞 F)
        simpa using h.symm
  have hchi2Neg : χ₂ (-1 : 𝓞 F ⧸ v.asIdeal) = 1 := by
    have hresne : residue v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) ≠ 0 := by
      rw [hresNeg]
      exact assembleAux_thetaExterior_residueNeZeroOfValOne v (-1 : F) (by simp)
    have hχneg := assembleAux_thetaExterior_chiCongr D v
      (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) (-1 : F) hresNeg
    calc
      χ₂ (-1 : 𝓞 F ⧸ v.asIdeal) =
          chiPow D v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) 2 := hχ₂ _
      _ = chi D v (algebraMap (𝓞 F) F ((-1 : 𝓞 F ⧸ v.asIdeal).out)) ^ (2 : ℤ) := by
        simp only [chiPow, if_neg hresne]
      _ = chi D v (-1 : F) ^ (2 : ℤ) :=
        congrArg (fun z : ℂ => z ^ (2 : ℤ)) hχneg
      _ = 1 := by simp [hchiNeg]
  have hchiNegMul (y : 𝓞 F ⧸ v.asIdeal) :
      χ₂ (-(t * y)) = χ₂ t * χ₂ y := by
    have hneg : -(t * y) = (-1 : 𝓞 F ⧸ v.asIdeal) * (t * y) := by ring
    rw [hneg, map_mul, hchi2Neg, one_mul, map_mul]
  have heGamma (x : 𝓞 F ⧸ v.asIdeal) :
      S.e A (S.diag ((algebraMap (𝓞 F) F x.out) / (p : F))) = ψc (-x) := by
    let z : F := (algebraMap (𝓞 F) F x.out) / (p : F)
    have hout : ∀ w : FinPlace F, w ∉ S.Sf → w ≠ v →
        HeightOneSpectrum.valuation F w z ≤ 1 := by
      intro w hwS hwv
      have hwgen := assembleAux_thetaExterior_genVal S v.asIdeal p hp w hwS
      have hwcnt := assembleAux_thetaExterior_count_prime_zero v w hwv.symm
      rw [hwcnt] at hwgen
      have hwvalp : HeightOneSpectrum.valuation F w (p : F) = 1 := by
        simpa using hwgen
      dsimp [z]
      rw [map_div₀, hwvalp, div_one]
      exact w.valuation_le_one x.out
    have he := assembleAux_thetaExterior_e_singleOutside D S A v hv z hout
    have hpsiZ : ψc (-x) = A.ψ v (algebraMap F (v.adicCompletion F) (-z)) := by
      simpa [z] using hψnegOne x
    have hψZinv : ψc (-x) = (A.ψ v (algebraMap F (v.adicCompletion F) z))⁻¹ := by
      have hmapNeg : algebraMap F (v.adicCompletion F) (-z) =
          -(algebraMap F (v.adicCompletion F) z) := by rw [map_neg]
      rw [hmapNeg] at hpsiZ
      exact hpsiZ.trans (AddChar.map_neg_eq_inv (A.ψ v)
        (algebraMap F (v.adicCompletion F) z))
    calc
      S.e A (S.diag z) = (A.ψ v (algebraMap F (v.adicCompletion F) z))⁻¹ :=
        eq_inv_of_mul_eq_one_left he
      _ = ψc (-x) := hψZinv.symm
  let G : (𝓞 F ⧸ v.asIdeal) → ℂ := fun x =>
    chiPow D v (algebraMap (𝓞 F) F x.out) 2 * ψc (-x)
  let G₂ : (𝓞 F ⧸ v.asIdeal) → ℂ := fun y =>
    chiPow D v (algebraMap (𝓞 F) F y.out) 2 *
      A.ψ v (algebraMap F (v.adicCompletion F) ((y.out : F) / (π : F)))
  have hsumGamma :
      (∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
        chiIdealPow D v.asIdeal (algebraMap (𝓞 F) F x.out) 2 *
          S.e A (S.diag ((algebraMap (𝓞 F) F x.out) / (p : F)))) =
        (chi D v (r : F) ^ 2) *
          (∑ᶠ y : 𝓞 F ⧸ v.asIdeal,
            chiPow D v (algebraMap (𝓞 F) F y.out) 2 *
              A.ψ v (algebraMap F (v.adicCompletion F)
                ((y.out : F) / (π : F)))) := by
    calc
      _ = ∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
          chiPow D v (algebraMap (𝓞 F) F x.out) 2 * ψc (-x) := by
            apply finsum_congr
            intro x
            rw [assembleAux_thetaExterior_chiIdealPow_prime D v _ 2, heGamma x]
      _ = ∑ᶠ y : 𝓞 F ⧸ v.asIdeal,
          chiPow D v (algebraMap (𝓞 F) F (-(t * y)).out) 2 * ψc (-(-(t * y))) := by
            let e : (𝓞 F ⧸ v.asIdeal) ≃ (𝓞 F ⧸ v.asIdeal) := {
              toFun := fun y => -(t * y)
              invFun := fun x => t⁻¹ * (-x)
              left_inv := by
                intro y
                dsimp
                calc
                  t⁻¹ * (-(-(t * y))) = t⁻¹ * (t * y) := by rw [neg_neg]
                  _ = (t⁻¹ * t) * y := by rw [← mul_assoc]
                  _ = y := by
                    have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_nonzero
                    simp only [hcancel, one_mul]
              right_inv := by
                intro x
                dsimp
                calc
                  -(t * (t⁻¹ * (-x))) = -((t * t⁻¹) * (-x)) := by rw [← mul_assoc]
                  _ = x := by
                    have hcancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_nonzero
                    simp only [hcancel, one_mul, neg_neg] }
            change (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, G x) =
              ∑ᶠ y : 𝓞 F ⧸ v.asIdeal, G (e y)
            exact (finsum_eq_of_bijective
              (f := fun y : 𝓞 F ⧸ v.asIdeal => G (e y)) (g := G)
              e e.bijective (fun _ => rfl)).symm
      _ = ∑ᶠ y : 𝓞 F ⧸ v.asIdeal,
          χ₂ (-(t * y)) * ψc (-( -(t * y))) := by
            apply finsum_congr
            intro y
            simpa only [hχ₂]
      _ = ∑ᶠ y : 𝓞 F ⧸ v.asIdeal,
          χ₂ t * (chiPow D v (algebraMap (𝓞 F) F y.out) 2 *
            A.ψ v (algebraMap F (v.adicCompletion F)
              ((y.out : F) / (π : F)))) := by
            apply finsum_congr
            intro y
            calc
              χ₂ (-(t * y)) * ψc (-(-(t * y))) =
                  χ₂ t * χ₂ y * ψc (t * y) := by
                simpa only [hchiNegMul y, neg_neg]
              _ = _ := by rw [hχ₂ y, hψscaled y]; ac_rfl
      _ = (chi D v (r : F) ^ 2) * (∑ᶠ y : 𝓞 F ⧸ v.asIdeal, G₂ y) := by
            simpa only [G₂, hχt] using (mul_finsum G₂ (χ₂ t)).symm
  simp only [gamma, g2]
  rw [hsumGamma]
  simp [r, π, Units.val_div_eq_div_val, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]


end Assemble

end ArtinPrimitiveRoots.A1.Theta
