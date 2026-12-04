import ArtinPrimitiveRoots.Theta.TorusIndPart9

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-TORUS-IND -/

section Torus

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem torusIndAux_torusTameSigma_finite (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) : (Set.range (torusIndAux_torusTameSigma D H v)).Finite := by
  classical
  let f : ZMod 3 × rootsOfUnity 3 ℂ →
      (ZMod 3 → ℂ) →ₗ[ℂ] (ZMod 3 → ℂ) := fun p =>
    torusIndAux_torusTameParamSigma D H v p.1 p.2
  have hfinite : (Set.range f).Finite := Set.finite_range f
  apply hfinite.subset
  rintro A ⟨x, rfl⟩
  exact ⟨((ordv v x : ZMod 3), torusIndAux_torusRhoRoot D H v (unitPart v x)),
    (torusIndAux_torusTameSigma_eq_param D H v x).symm⟩

theorem torusIndAux_torusTameSigma_smooth (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    ∃ m : ℕ, 0 < m ∧ ∀ u : (v.adicCompletion F)ˣ,
      ((u : v.adicCompletion F) - 1) ∈ ball v m →
        torusIndAux_torusTameSigma D H v u = LinearMap.id := by
  refine ⟨1, Nat.one_pos, ?_⟩
  intro u hu
  have hball : Valued.v ((u : v.adicCompletion F) - 1) ≤ WithZero.exp (-1 : ℤ) := hu
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hnear : Valued.v ((u : v.adicCompletion F) - 1) < 1 := lt_of_le_of_lt hball hexp
  have huVal : Valued.v (u : v.adicCompletion F) = 1 := by
    have h := Valuation.map_add_eq_of_lt_right
      (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))
      (x := (u : v.adicCompletion F) - 1) (y := (1 : v.adicCompletion F)) (by simpa using hnear)
    simpa [sub_add_cancel] using h
  have huLoc : IsLocUnit v u := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      exact huVal.le
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      simp only [Units.val_inv_eq_inv_val, map_inv₀, huVal, inv_one, le_refl]
  have hχ := torusIndAux_torus_localChi_one_of_near_one D H v hv u huLoc hnear
  have hρ : torusIndAux_torusRhoUnit D H v u = 1 := by
    apply Units.ext
    rw [torusIndAux_torusRhoUnit_val D H v hv u huLoc, hχ]
    simp
  have hj : ordv v u = 0 := torusIndAux_torus_ordv_locUnit_zero v u huLoc
  have hpart : unitPart v u = u := by simp [unitPart, hj]
  apply LinearMap.ext_on_range (Pi.basisFun ℂ (ZMod 3)).span_eq
  intro k
  rw [torusIndAux_torusTameSigma_basis, hj]
  simp [torusIndAux_torusTameCoeffUnit, torusIndAux_torusTameCoeffParam, hρ, hpart, torusIndAux_torusPhaseUnit_one]

theorem torusIndAux_exists_localChi_sq_ne_one (D : FieldData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    ∃ u : (v.adicCompletion F)ˣ, IsLocUnit v u ∧
      (localChi D v u) ^ (6 : ℕ) = 1 ∧ (localChi D v u) ^ 2 ≠ 1 := by
  classical
  let κ := 𝓞 F ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field κ := Ideal.Quotient.field v.asIdeal
  letI : Finite κ := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype κ := Fintype.ofFinite κ
  haveI : IsCyclic κˣ := inferInstance
  let N : ℕ := Ideal.absNorm v.asIdeal - 1
  have hNpos : 0 < N := by
    dsimp [N]
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v
    omega
  have hNdiv6 : 6 ∣ N := by
    simpa [N] using six_dvd_absNorm_sub_one D v hv
  have hNdiv3 : 3 ∣ N := dvd_trans (by norm_num : 3 ∣ 6) hNdiv6
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
  have hcard : Nat.card κˣ = N := by
    dsimp [N, κ]
    rw [Nat.card_units, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have horder : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hgenPowNe : g ^ (N / 3) ≠ 1 := by
    intro hpow
    have hdvd : orderOf g ∣ N / 3 := orderOf_dvd_of_pow_eq_one hpow
    rw [horder] at hdvd
    have hNdiv3pos : 0 < N / 3 := by
      obtain ⟨q, hq⟩ := hNdiv3
      omega
    have hlt : N / 3 < N := Nat.div_lt_self hNpos (by norm_num)
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd hNdiv3pos hdvd)) hlt
  have hmul : N / 3 * 3 = N := by
    obtain ⟨q, hq⟩ := hNdiv3
    omega
  have hgenPow : (g ^ (N / 3)) ^ 3 = 1 := by
    calc
      (g ^ (N / 3)) ^ 3 = g ^ (N / 3 * 3) := by rw [pow_mul]
      _ = g ^ N := by rw [hmul]
      _ = 1 := by rw [← horder]; exact pow_orderOf_eq_one g
  let a : 𝓞 F := Quotient.out (g : κ)
  have hmk : Ideal.Quotient.mk v.asIdeal a = (g : κ) := by
    simpa [a] using (Quotient.out_eq' (g : κ))
  have ha : a ∉ v.asIdeal := by
    intro ha
    have hzero : Ideal.Quotient.mk v.asIdeal a = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 ha
    rw [hmk] at hzero
    exact Units.ne_zero g hzero
  have ha0 : a ≠ 0 := by
    intro ha0
    exact ha (ha0 ▸ Ideal.zero_mem _)
  have hglobalNe : algebraMap (𝓞 F) F a ≠ 0 := by
    intro hzero
    exact ha0 ((IsFractionRing.injective (𝓞 F) F) (by simpa using hzero))
  let x : Fˣ := Units.mk0 (algebraMap (𝓞 F) F a) hglobalNe
  have hxval : HeightOneSpectrum.valuation F v (x : F) = 1 := by
    change HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a) = 1
    exact (v.valuation_eq_one_iff_notMem (K := F) (r := a)).2 ha
  let ξ := chiAlg v (x : F)
  have hres : residue v (x : F) ≠ 0 := by
    rw [show (x : F) = algebraMap (𝓞 F) F a by rfl, torusIndAux_residue_algebraMap_local]
    rw [hmk]
    exact Units.ne_zero g
  have hcubic := chiAlg_sq_eq_cubic D v (x : F) hv hres
  have hchiSq : (chi D v (x : F)) ^ 2 ≠ 1 := by
    intro hχ
    have hχeq : chi D v (x : F) = D.σ0 (algebraMap (𝓞 F) F ((ξ : (𝓞 F)ˣ) : 𝓞 F)) := by
      simp [chi, hres, ξ]
    have hcoe2 : ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F)) =
        (((ξ : (𝓞 F)ˣ) : 𝓞 F)) ^ 2 := by
      push_cast
      rfl
    have himage : D.σ0 (algebraMap (𝓞 F) F
        ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F))) = 1 := by
      calc
        D.σ0 (algebraMap (𝓞 F) F
            ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F))) =
            (D.σ0 (algebraMap (𝓞 F) F ((ξ : (𝓞 F)ˣ) : 𝓞 F))) ^ 2 := by
              rw [hcoe2, map_pow, map_pow]
        _ = (chi D v (x : F)) ^ 2 := by rw [hχeq]
        _ = 1 := hχ
    have hF : algebraMap (𝓞 F) F
        ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
      apply D.σ0.injective
      simpa using himage
    have hO : ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F)) = 1 :=
      (IsFractionRing.injective (𝓞 F) F) hF
    have hred : Ideal.Quotient.mk v.asIdeal
        ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
      rw [hO]
      simp
    rw [show (x : F) = algebraMap (𝓞 F) F a by rfl, torusIndAux_residue_algebraMap_local] at hcubic
    have hgenpow : (g : κ) ^ (N / 3) = 1 := by
      calc
        (g : κ) ^ (N / 3) = (Ideal.Quotient.mk v.asIdeal a) ^ (N / 3) := by rw [hmk]
        _ = Ideal.Quotient.mk v.asIdeal
            ((((ξ ^ 2 : rootsOfUnity 6 (𝓞 F)) : (𝓞 F)ˣ) : 𝓞 F)) := hcubic.symm
        _ = 1 := hred
    exact hgenPowNe (Units.ext hgenpow)
  letI : Nontrivial κ := inferInstance
  have huLoc : IsLocUnit v (toLoc v x) := torusIndAux_toLoc_isLocUnit_of_valuation_one v x hxval
  have hlocal : localChi D v (toLoc v x) = chi D v (x : F) :=
    torusIndAux_localChi_toLoc_integral D v x a ha rfl
  refine ⟨toLoc v x, huLoc, ?_, ?_⟩
  · rw [hlocal]
    exact torusIndAux_chi_six_of_residue D v (x : F) hres
  · rw [hlocal]
    exact hchiSq

abbrev torusIndAux_TorusCubeQuotient (v : FinPlace F) :=
  (v.adicCompletion F)ˣ ⧸
    (powMonoidHom 3 : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range

theorem torusIndAux_torus_muThree_pow (D : FieldData F) (ζ : rootsOfUnity 6 F) (n : ℕ) :
    muThree D (ζ ^ n) = (muThree D ζ) ^ n := by
  induction n with
  | zero => simp [torusIndAux_torus_muThree_one]
  | succ n ih => simp [pow_succ, torusIndAux_torus_muThree_mul, ih]

theorem torusIndAux_torus_hilb_pow_left (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) (n : ℕ) :
    H.hilb v (x ^ n) y = (H.hilb v x y) ^ n := by
  induction n with
  | zero => simp [torusIndAux_hilb_one_left]
  | succ n ih => simp [pow_succ, H.mul_left, ih]

theorem torusIndAux_torus_hilb_pow_right (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) (n : ℕ) :
    H.hilb v x (y ^ n) = (H.hilb v x y) ^ n := by
  induction n with
  | zero => simp [torusIndAux_hilb_one_right]
  | succ n ih => simp [pow_succ, H.mul_right, ih]

theorem torusIndAux_torus_cocycle_cube_left (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x t y : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v (x * t ^ 3) y) = muThree D (H.hilb v x y) := by
  rw [H.mul_left, torusIndAux_torus_muThree_mul, torusIndAux_torus_hilb_pow_left, torusIndAux_muThree_pow_three_eq_one]
  simp

theorem torusIndAux_torus_cocycle_cube_right (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x y t : (v.adicCompletion F)ˣ) :
    muThree D (H.hilb v x (y * t ^ 3)) = muThree D (H.hilb v x y) := by
  rw [H.mul_right, torusIndAux_torus_muThree_mul, torusIndAux_torus_hilb_pow_right, torusIndAux_muThree_pow_three_eq_one]
  simp

def torusIndAux_torusCbarRightHom (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) :
    (v.adicCompletion F)ˣ →* rootsOfUnity 3 ℂ where
  toFun y := muThree D (H.hilb v x y)
  map_one' := by rw [torusIndAux_hilb_one_right, torusIndAux_torus_muThree_one]
  map_mul' y y' := by rw [H.mul_right, torusIndAux_torus_muThree_mul]

theorem torusIndAux_torusCbarRightHom_cube (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x t : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCbarRightHom D H v x (t ^ 3) = 1 := by
  change muThree D (H.hilb v x (t ^ 3)) = 1
  rw [torusIndAux_torus_hilb_pow_right, torusIndAux_muThree_pow_three_eq_one]

def torusIndAux_torusCbarRightLift (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) : torusIndAux_TorusCubeQuotient v →* rootsOfUnity 3 ℂ :=
  QuotientGroup.lift _ (torusIndAux_torusCbarRightHom D H v x) (by
    intro y hy
    obtain ⟨t, ht⟩ := hy
    rw [powMonoidHom_apply] at ht
    rw [← ht]
    exact torusIndAux_torusCbarRightHom_cube D H v x t)

def torusIndAux_torusCbarRawFirstHom (D : FieldData F) (H : HilbertData F) (v : FinPlace F) :
    (v.adicCompletion F)ˣ →* (torusIndAux_TorusCubeQuotient v →* rootsOfUnity 3 ℂ) where
  toFun x := torusIndAux_torusCbarRightLift D H v x
  map_one' := by
    apply MonoidHom.ext
    intro y
    induction y using QuotientGroup.induction_on with
    | _ z => simp [torusIndAux_torusCbarRightLift, torusIndAux_torusCbarRightHom, torusIndAux_hilb_one_left, torusIndAux_torus_muThree_one]
  map_mul' x x' := by
    apply MonoidHom.ext
    intro y
    induction y using QuotientGroup.induction_on with
    | _ z =>
      simp [torusIndAux_torusCbarRightLift, torusIndAux_torusCbarRightHom, H.mul_left, torusIndAux_torus_muThree_mul]


end Torus

end ArtinPrimitiveRoots.A1.Theta
