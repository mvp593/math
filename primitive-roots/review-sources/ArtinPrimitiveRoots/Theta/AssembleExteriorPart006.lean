import ArtinPrimitiveRoots.Theta.AssembleExteriorPart005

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

lemma assembleAux_thetaExterior_prime_dvd_prod
    (T : Finset (FinPlace F)) (v : FinPlace F) (hv : v ∈ T) :
    v.asIdeal ∣ ∏ w ∈ T, w.asIdeal := by
  rw [Ideal.dvd_iff_le]
  rw [← Finset.mul_prod_erase T (fun w => w.asIdeal) hv]
  exact Ideal.mul_le_left

lemma assembleAux_thetaExterior_pairwise_coprime
    (T : Finset (FinPlace F)) :
    (T : Set (FinPlace F)).Pairwise (fun v w => IsCoprime v.asIdeal w.asIdeal) := by
  intro v hv w hw hvw
  have hne : v.asIdeal ≠ w.asIdeal := by
    intro heq
    exact hvw (HeightOneSpectrum.ext heq)
  letI := v.isMaximal
  letI := w.isMaximal
  exact Ideal.isCoprime_of_isMaximal hne

lemma assembleAux_thetaExterior_val_unif (v : FinPlace F) :
    HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
  simpa [unif] using (v.valuation_exists_uniformizer F).choose_spec

lemma assembleAux_thetaExterior_val_div_unif (v : FinPlace F) (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = WithZero.exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation F v ((x : F) / unif v) = 1 := by
  rw [map_div₀, hx, assembleAux_thetaExterior_val_unif]
  simp

lemma assembleAux_thetaExterior_count_le_one_of_squarefree
    (v : FinPlace F) (I : Ideal (𝓞 F)) (hI : I ≠ 0) (hsq : Squarefree I) :
    (Associates.mk v.asIdeal).count (Associates.mk I).factors ≤ 1 := by
  have hnotpow : ¬ v.asIdeal ^ 2 ∣ I := by
    intro hpow
    have hpow' : v.asIdeal * v.asIdeal ∣ I := by simpa [pow_two] using hpow
    exact ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hI).mp hsq)
      v.asIdeal v.irreducible hpow'
  by_contra hle
  have htwo : 2 ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors := by omega
  have hpow : v.asIdeal ^ 2 ∣ I := by
    rw [← Associates.mk_dvd_mk]
    simp only [Associates.dvd_eq_le, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI)
      (Associates.irreducible_mk.mpr v.irreducible)).2 htwo
  exact hnotpow hpow

lemma assembleAux_thetaExterior_count_eq_one_of_dvd_squarefree
    (v : FinPlace F) (I : Ideal (𝓞 F)) (hI : I ≠ 0) (hsq : Squarefree I)
    (hdiv : v.asIdeal ∣ I) :
    (Associates.mk v.asIdeal).count (Associates.mk I).factors = 1 := by
  have hne : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 :=
    (Associates.count_ne_zero_iff_dvd hI v.irreducible).2 hdiv
  have hle := assembleAux_thetaExterior_count_le_one_of_squarefree v I hI hsq
  omega

lemma assembleAux_thetaExterior_chi_pow_nat
    (D : FieldData F) (S : SData F CE condη) (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : F) (hx : HeightOneSpectrum.valuation F v x = 1) (n : ℕ) :
    chi D v (x ^ n) = chi D v x ^ n := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  induction n with
  | zero =>
      have hres : residue v (1 : F) ≠ 0 :=
        assembleAux_thetaExterior_residueNeZeroOfValOne v 1 (by simp)
      have hχne : chi D v (1 : F) ≠ 0 := by
        intro hz
        have hnorm := SB.chi_norm v 1 hres
        rw [hz] at hnorm
        norm_num at hnorm
      have hmul := SB.chi_mul v hv (1 : F) 1 (by simp) (by simp)
      have hmul' : chi D v (1 : F) = chi D v (1 : F) * chi D v (1 : F) := by
        simpa using hmul
      have hχmul : chi D v (1 : F) * (1 - chi D v (1 : F)) = 0 := by
        calc
          chi D v (1 : F) * (1 - chi D v (1 : F)) =
              chi D v (1 : F) - chi D v (1 : F) * chi D v (1 : F) := by ring
          _ = 0 := by rw [← hmul']; ring
      have hone : chi D v (1 : F) = 1 := by
        rcases mul_eq_zero.mp hχmul with hz | hz
        · exact (hχne hz).elim
        · exact (sub_eq_zero.mp hz).symm
      simpa using hone
  | succ n ih =>
      have hvaln : HeightOneSpectrum.valuation F v (x ^ n) = 1 := by
        rw [map_pow, hx]
        simp
      calc
        chi D v (x ^ (n + 1)) = chi D v (x ^ n * x) := by rw [pow_succ]
        _ = chi D v (x ^ n) * chi D v x :=
          SB.chi_mul v hv (x ^ n) x hvaln.le hx.le
        _ = chi D v x ^ n * chi D v x := by rw [ih]
        _ = chi D v x ^ (n + 1) := by rw [pow_succ]

lemma assembleAux_thetaExterior_chi_six_of_unit
    (D : FieldData F) (S : SData F CE condη) (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : F) (hx : HeightOneSpectrum.valuation F v x = 1) :
    chi D v x ^ (6 : ℕ) = 1 := by
  exact (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chi_six v x
    (assembleAux_thetaExterior_residueNeZeroOfValOne v x hx)

lemma assembleAux_thetaExterior_val_units_zpow (v : FinPlace F) (π : Fˣ) (m : ℤ)
    (hπ : HeightOneSpectrum.valuation F v (π : F) = WithZero.exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation F v ((π ^ m : Fˣ) : F) = WithZero.exp (-m) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp

lemma assembleAux_thetaExterior_localChi_unitPart_eq_chi
    (D : FieldData F) (S : SData F CE condη) (v : FinPlace F) (hv : v ∉ S.Sf)
    (a : Fˣ) (e : ℤ) (he : ordv v (toLoc v a) = e) :
    localChi D v (unitPart v (toLoc v a)) =
      chi D v ((a : F) / (unif v) ^ e) := by
  let π : Fˣ := Units.mk0 (unif v) (unif_ne_zero v)
  have hπ : HeightOneSpectrum.valuation F v (π : F) = WithZero.exp (-1 : ℤ) :=
    assembleAux_thetaExterior_val_unif v
  let x : Fˣ := a / π ^ e
  have hcounta : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = e := by
    rw [assembleAux_thetaExterior_count_principal_eq_ordv, he]
  have hvala : HeightOneSpectrum.valuation F v (a : F) = WithZero.exp (-e) :=
    assembleAux_thetaExterior_valOfPrincipalCount v a e hcounta
  have hvalπpow := assembleAux_thetaExterior_val_units_zpow v π e hπ
  have hvalx : HeightOneSpectrum.valuation F v (x : F) = 1 := by
    change HeightOneSpectrum.valuation F v ((a / π ^ e : Fˣ) : F) = 1
    rw [Units.val_div_eq_div_val, map_div₀, hvala, hvalπpow]
    simp
  have hloc : toLoc v x = unitPart v (toLoc v a) := by
    change toLoc v x = toLoc v a * (toLoc v π) ^ (-ordv v (toLoc v a))
    rw [he]
    simp [x, toLoc, div_eq_mul_inv, zpow_neg]
  have hlocal := assembleAux_thetaExterior_localChiToLoc D v x hvalx
  rw [hloc] at hlocal
  simpa [x, π] using hlocal

lemma assembleAux_thetaExterior_chi_mod_six
    (x y : ℂ) (hx : x ^ (6 : ℕ) = 1) (hy : y ^ (6 : ℕ) = 1)
    (i j : ℕ) (hi : i = 0 ∨ i = 1) :
    (x * y ^ 3) ^ (2 * (i + 3 * j)) = if i = 0 then 1 else x ^ 2 := by
  have hx3 : (x ^ 2) ^ (3 : ℕ) = 1 := by
    calc
      (x ^ 2) ^ 3 = x ^ (2 * 3) := by rw [← pow_mul]
      _ = x ^ 6 := by congr 1 <;> norm_num
      _ = 1 := hx
  have hy2 : (y ^ 3 : ℂ) ^ (2 : ℕ) = 1 := by
    calc
      (y ^ 3) ^ 2 = y ^ (3 * 2) := by rw [← pow_mul]
      _ = y ^ 6 := by congr 1 <;> norm_num
      _ = 1 := hy
  rcases hi with hi | hi
  · subst i
    have hxmod : (0 + 3 * j) % 3 = 0 := by omega
    have hymod : (2 * (0 + 3 * j)) % 2 = 0 := by omega
    have hxp : x ^ (2 * (0 + 3 * j)) = 1 := by
      calc
        _ = (x ^ 2) ^ (0 + 3 * j) := by rw [pow_mul]
        _ = (x ^ 2) ^ 0 := by rw [pow_eq_pow_mod (0 + 3 * j) hx3, hxmod]
        _ = 1 := by simp
    have hyp : (y ^ 3 : ℂ) ^ (2 * (0 + 3 * j)) = 1 := by
      rw [pow_eq_pow_mod (2 * (0 + 3 * j)) hy2, hymod]
      simp
    rw [mul_pow, hxp, hyp]
    simp
  · subst i
    have hxmod : (1 + 3 * j) % 3 = 1 := by omega
    have hymod : (2 * (1 + 3 * j)) % 2 = 0 := by omega
    have hxp : x ^ (2 * (1 + 3 * j)) = x ^ 2 := by
      calc
        _ = (x ^ 2) ^ (1 + 3 * j) := by rw [pow_mul]
        _ = (x ^ 2) ^ 1 := by rw [pow_eq_pow_mod (1 + 3 * j) hx3, hxmod]
        _ = x ^ 2 := by simp
    have hyp : (y ^ 3 : ℂ) ^ (2 * (1 + 3 * j)) = 1 := by
      rw [pow_eq_pow_mod (2 * (1 + 3 * j)) hy2, hymod]
      simp
    rw [mul_pow, hxp, hyp]
    simp


end Assemble

end ArtinPrimitiveRoots.A1.Theta
