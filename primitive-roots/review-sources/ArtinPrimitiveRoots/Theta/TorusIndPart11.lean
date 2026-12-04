import ArtinPrimitiveRoots.Theta.TorusIndPart10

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

def torusIndAux_torusCbarHom (D : FieldData F) (H : HilbertData F) (v : FinPlace F) :
    torusIndAux_TorusCubeQuotient v →* (torusIndAux_TorusCubeQuotient v →* rootsOfUnity 3 ℂ) :=
  QuotientGroup.lift _ (torusIndAux_torusCbarRawFirstHom D H v) (by
    intro x hx
    obtain ⟨t, ht⟩ := hx
    rw [powMonoidHom_apply] at ht
    apply MonoidHom.ext
    intro y
    induction y using QuotientGroup.induction_on with
    | _ z =>
      rw [← ht]
      change muThree D (H.hilb v (t ^ 3) z) = 1
      rw [torusIndAux_torus_hilb_pow_left, torusIndAux_muThree_pow_three_eq_one])

def torusIndAux_torusCbar (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (a b : torusIndAux_TorusCubeQuotient v) : rootsOfUnity 3 ℂ := torusIndAux_torusCbarHom D H v a b

theorem torusIndAux_torusCbar_mk (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCbar D H v (QuotientGroup.mk' _ x) (QuotientGroup.mk' _ y) =
      muThree D (H.hilb v x y) := by
  simp [torusIndAux_torusCbar, torusIndAux_torusCbarHom, torusIndAux_torusCbarRawFirstHom, torusIndAux_torusCbarRightLift,
    torusIndAux_torusCbarRightHom, QuotientGroup.lift_mk]

theorem torusIndAux_torusCbar_mul_left (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a a' b : torusIndAux_TorusCubeQuotient v) :
    torusIndAux_torusCbar D H v (a * a') b = torusIndAux_torusCbar D H v a b * torusIndAux_torusCbar D H v a' b := by
  exact congrArg (fun f : torusIndAux_TorusCubeQuotient v →* rootsOfUnity 3 ℂ => f b)
    (map_mul (torusIndAux_torusCbarHom D H v) a a')

theorem torusIndAux_torusCbar_mul_right (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a b b' : torusIndAux_TorusCubeQuotient v) :
    torusIndAux_torusCbar D H v a (b * b') = torusIndAux_torusCbar D H v a b * torusIndAux_torusCbar D H v a b' := by
  exact map_mul (torusIndAux_torusCbarHom D H v a) b b'

theorem torusIndAux_torusCbar_one_left (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a : torusIndAux_TorusCubeQuotient v) : torusIndAux_torusCbar D H v 1 a = 1 := by
  exact congrArg (fun f : torusIndAux_TorusCubeQuotient v →* rootsOfUnity 3 ℂ => f a)
    (map_one (torusIndAux_torusCbarHom D H v))

theorem torusIndAux_torusCbar_one_right (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a : torusIndAux_TorusCubeQuotient v) : torusIndAux_torusCbar D H v a 1 = 1 := by
  exact map_one (torusIndAux_torusCbarHom D H v a)

theorem torusIndAux_torusCbar_cocycle (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a b c : torusIndAux_TorusCubeQuotient v) :
    torusIndAux_torusCbar D H v a b * torusIndAux_torusCbar D H v (a * b) c =
      torusIndAux_torusCbar D H v b c * torusIndAux_torusCbar D H v a (b * c) := by
  calc
    _ = torusIndAux_torusCbar D H v a b *
        (torusIndAux_torusCbar D H v a c * torusIndAux_torusCbar D H v b c) := by rw [torusIndAux_torusCbar_mul_left]
    _ = torusIndAux_torusCbar D H v b c *
        (torusIndAux_torusCbar D H v a b * torusIndAux_torusCbar D H v a c) := by ac_rfl
    _ = _ := by rw [torusIndAux_torusCbar_mul_right]

def torusIndAux_torusCbarCoeff (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (a b : torusIndAux_TorusCubeQuotient v) : ℂ :=
  ((torusIndAux_torusCbar D H v a b : ℂˣ) : ℂ)

theorem torusIndAux_torusCbarCoeff_cocycle (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a b c : torusIndAux_TorusCubeQuotient v) :
    torusIndAux_torusCbarCoeff D H v a b * torusIndAux_torusCbarCoeff D H v (a * b) c =
      torusIndAux_torusCbarCoeff D H v b c * torusIndAux_torusCbarCoeff D H v a (b * c) := by
  have h := congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ))
    (torusIndAux_torusCbar_cocycle D H v a b c)
  simpa [torusIndAux_torusCbarCoeff, Units.val_mul] using h

def torusIndAux_torusRegularOp (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (a : torusIndAux_TorusCubeQuotient v) :
    (torusIndAux_TorusCubeQuotient v → ℂ) →ₗ[ℂ] (torusIndAux_TorusCubeQuotient v → ℂ) where
  toFun f r := torusIndAux_torusCbarCoeff D H v a (a⁻¹ * r) * f (a⁻¹ * r)
  map_add' f g := by
    ext r
    simp [torusIndAux_torusCbarCoeff, mul_add]
  map_smul' c f := by
    ext r
    simp only [Pi.smul_apply, RingHom.id_apply]
    ring

theorem torusIndAux_torusRegularOp_one (D : FieldData F) (H : HilbertData F) (v : FinPlace F) :
    torusIndAux_torusRegularOp D H v 1 = LinearMap.id := by
  ext f r
  change torusIndAux_torusCbarCoeff D H v 1 (1⁻¹ * r) * f (1⁻¹ * r) = f r
  simp only [inv_one]
  have hr : (1 : torusIndAux_TorusCubeQuotient v) * r = r := one_mul r
  rw [hr]
  simp [torusIndAux_torusCbarCoeff, torusIndAux_torusCbar_one_left]

theorem torusIndAux_torusRegularOp_mul (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (a b : torusIndAux_TorusCubeQuotient v) :
    (torusIndAux_torusRegularOp D H v a).comp (torusIndAux_torusRegularOp D H v b) =
      torusIndAux_torusCbarCoeff D H v a b • torusIndAux_torusRegularOp D H v (a * b) := by
  ext f r
  let z : torusIndAux_TorusCubeQuotient v := b⁻¹ * (a⁻¹ * r)
  have hbz : b * z = a⁻¹ * r := by
    dsimp [z]
    exact (mul_assoc b b⁻¹ (a⁻¹ * r)).symm.trans (by simp)
  have habz : a * b * z = r := by
    calc
      a * b * z = a * (b * z) := mul_assoc a b z
      _ = a * (a⁻¹ * r) := by rw [hbz]
      _ = r := (mul_assoc a a⁻¹ r).symm.trans (by simp)
  have htarget : (a * b)⁻¹ * r = z := by
    calc
      (a * b)⁻¹ * r = (a * b)⁻¹ * (a * b * z) := by rw [habz]
      _ = ((a * b)⁻¹ * (a * b)) * z := (mul_assoc (a * b)⁻¹ (a * b) z).symm
      _ = z := by simp
  change torusIndAux_torusCbarCoeff D H v a (a⁻¹ * r) *
      (torusIndAux_torusCbarCoeff D H v b (b⁻¹ * (a⁻¹ * r)) * f (b⁻¹ * (a⁻¹ * r))) =
    torusIndAux_torusCbarCoeff D H v a b *
      (torusIndAux_torusCbarCoeff D H v (a * b) ((a * b)⁻¹ * r) * f ((a * b)⁻¹ * r))
  rw [show b⁻¹ * (a⁻¹ * r) = z by rfl, htarget]
  have hc := torusIndAux_torusCbarCoeff_cocycle D H v a b z
  rw [hbz] at hc
  calc
    torusIndAux_torusCbarCoeff D H v a (a⁻¹ * r) *
        (torusIndAux_torusCbarCoeff D H v b z * f z) =
        (torusIndAux_torusCbarCoeff D H v b z * torusIndAux_torusCbarCoeff D H v a (a⁻¹ * r)) * f z := by ring
    _ = (torusIndAux_torusCbarCoeff D H v a b * torusIndAux_torusCbarCoeff D H v (a * b) z) * f z := by
          rw [← hc]
    _ = torusIndAux_torusCbarCoeff D H v a b *
          (torusIndAux_torusCbarCoeff D H v (a * b) z * f z) := by ring

/-- **tor:rep** (top): at every finite place a torus representation exists, of dimension
`√[K^×:K^{×3}]`; at `v ∤ 6` one with the tame basis. The nontrivial-carrier clause is
installed, since `GlobalDatum.lam_ne` excludes the zero space. -/
theorem exists_torusRep (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (hSt : SteinbergAt H v) :
    ∃ T : TorusRep D H v, Nontrivial T.V ∧
      ((6 : 𝓞 F) ∉ v.asIdeal → Nonempty (TameTorusBasis T)) := by
  classical
  let K := v.adicCompletion F
  letI : ValuativeRel K :=
    ValuativeRel.ofValuation (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
  letI : Valuation.Compatible (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) :=
    Valuation.Compatible.ofValuation _
  have htopo : IsValuativeTopology K := by
    refine IsValuativeTopology.of_zero ?_
    intro s
    have hconv' := by
      simpa only [sub_zero] using
        (Valuation.exists_setOfPred_restrict_le_iff
          (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) 0 s)
    exact (Valued.is_topological_valuation (R := K) s).trans hconv'
  letI : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  letI : LocallyCompactSpace K := inferInstance
  letI : ValuativeRel.IsNontrivial K :=
    (ValuativeRel.isNontrivial_iff_isNontrivial
      (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))).mpr inferInstance
  letI : IsNonarchimedeanLocalField K := ⟨⟩
  by_cases htame : (6 : 𝓞 F) ∉ v.asIdeal
  · let T : TorusRep D H v := {
      V := ZMod 3 → ℂ
      σa := torusIndAux_torusTameSigma D H v
      σa_one := torusIndAux_torusTameSigma_one D H v
      σa_mul := by
        intro x y
        simpa [torusIndAux_torusCUnit] using torusIndAux_torusTameSigma_mul D H v htame x y
      σa_cube := torusIndAux_torusTameSigma_cube D H v
      σa_smooth := torusIndAux_torusTameSigma_smooth D H v htame
      σa_finite := torusIndAux_torusTameSigma_finite D H v
    }
    let B : TameTorusBasis T := {
      e := Pi.basisFun ℂ (ZMod 3)
      linIndep := (Pi.basisFun ℂ (ZMod 3)).linearIndependent
      spans := (Pi.basisFun ℂ (ZMod 3)).span_eq
      act := by
        intro j u hu k
        have hord : ordv v (unifLoc v ^ j * u) = j :=
          torusIndAux_torus_ordv_uniformizer_mul_unit v j u hu
        have hpart : unitPart v (unifLoc v ^ j * u) = u :=
          torusIndAux_torus_unitPart_uniformizer_mul_unit v j u hu
        have hcoeff := torusIndAux_torusTameCoeff_act D H v htame j u hu k
        have hcoeffParam : torusIndAux_torusTameCoeffUnit D H v (unifLoc v ^ j * u) k =
            torusIndAux_torusTameCoeffParam (torusIndAux_torusRhoUnit D H v u)
              (torusIndAux_torusRhoUnit_cube D H v u) j k := by
          simp [torusIndAux_torusTameCoeffUnit, hpart, hord]
        calc
          T.σa (unifLoc v ^ j * u) (Pi.basisFun ℂ (ZMod 3) k) =
              ((torusIndAux_torusTameCoeffUnit D H v (unifLoc v ^ j * u) k : ℂˣ) : ℂ) •
                Pi.basisFun ℂ (ZMod 3)
                  (k + (ordv v (unifLoc v ^ j * u) : ZMod 3)) := by
                  change torusIndAux_torusTameSigma D H v (unifLoc v ^ j * u)
                    (Pi.basisFun ℂ (ZMod 3) k) = _
                  exact torusIndAux_torusTameSigma_basis D H v (unifLoc v ^ j * u) k
          _ = localChi D v u ^ (2 * (j + 2 * (k.val : ℤ))) •
                Pi.basisFun ℂ (ZMod 3) (k + (j : ZMod 3)) := by
                  have hcoeff' : ((torusIndAux_torusTameCoeffUnit D H v (unifLoc v ^ j * u) k : ℂˣ) : ℂ) =
                      localChi D v u ^ (2 * (j + 2 * (k.val : ℤ))) := by
                    calc
                      _ = ((torusIndAux_torusTameCoeffParam (torusIndAux_torusRhoUnit D H v u)
                          (torusIndAux_torusRhoUnit_cube D H v u) j k : ℂˣ) : ℂ) := by rw [hcoeffParam]
                      _ = _ := hcoeff
                  rw [hord, hcoeff']
    }
    exact ⟨T, inferInstance, fun _ => ⟨B⟩⟩
  · let Q := torusIndAux_TorusCubeQuotient v
    let P : Subgroup Kˣ :=
      (powMonoidHom 3 : Kˣ →* Kˣ).range
    letI : P.FiniteIndex := by
      change ((powMonoidHom 3 : Kˣ →* Kˣ).range).FiniteIndex
      exact TauCeti.finiteIndex_range_powMonoidHom (by norm_num : (3 : K) ≠ 0)
    letI : Finite Q := by
      dsimp [Q, torusIndAux_TorusCubeQuotient]
      exact Subgroup.finite_quotient_of_finiteIndex
    letI : Fintype Q := Fintype.ofFinite Q
    let q : Kˣ →* Q := QuotientGroup.mk' P
    have h3 : (3 : K) ≠ 0 := by norm_num
    let e := TauCeti.natCastValuation K 3 h3
    let i := e + 1
    let d := i + e
    have hi : e < i := by dsimp [i]; omega
    have hdepth : ∀ p : ℕ, p.Prime → ∀ hpK : (p : K) ≠ 0, p ∣ 3 →
        TauCeti.natCastValuation K p hpK < (p - 1) * i := by
      intro p hp hpK hpd
      have hpEq : p = 3 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hpd with h | h
        · exact (hp.ne_one h).elim
        · exact h
      subst p
      exact TauCeti.natCastValuation_lt_sub_one_mul_of_lt_of_dvd h3 hi hp hpK (by norm_num)
    have hdeep : TauCeti.unitFiltration K d ≤ P := by
      dsimp [d, i, e, P]
      exact TauCeti.unitFiltration_le_range_powMonoidHom h3 hdepth
    have hdpos : 0 < d := by dsimp [d, i, e]; omega
    have hballMem (u : Kˣ) (hu : (u : K) - 1 ∈ ball v d) :
        u ∈ TauCeti.unitFiltration K d := by
      let Ocan : Subring K := Valuation.integer (ValuativeRel.valuation K)
      have hO : Ocan = (v.adicCompletionIntegers F).toSubring := by
        ext x
        change ValuativeRel.valuation K x ≤ 1 ↔ Valued.v x ≤ 1
        constructor
        · intro hx
          have hrel : x ≤ᵥ 1 :=
            (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).2 hx
          simpa using (Valuation.vle_iff_le (v := Valued.v)).1 hrel
        · intro hx
          have hrel : x ≤ᵥ 1 := (Valuation.vle_iff_le (v := Valued.v)).2 (by simpa using hx)
          exact (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).1 hrel
      let eO : Ocan ≃+* v.adicCompletionIntegers F := RingEquiv.subringCongr hO
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := Ocan)
      have hπLocal : Irreducible (eO π) := Irreducible.map eO hπ
      have hπvalLocal := v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπLocal
      have hπcoe : ((eO π : v.adicCompletionIntegers F) : K) = (π : K) := rfl
      have hπval : Valued.v (π : K) = WithZero.exp (-1 : ℤ) := by
        rw [← hπcoe]
        change Valued.v (algebraMap (v.adicCompletionIntegers F) K (eO π)) = _
        exact hπvalLocal
      have hπpow : Valued.v ((π : K) ^ d) = WithZero.exp (-(d : ℤ)) := by
        rw [map_pow, hπval]
        simp
      have hval : Valued.v ((u : K) - 1) ≤ Valued.v ((π : K) ^ d) := by
        change Valued.v ((u : K) - 1) ≤ WithZero.exp (-(d : ℤ)) at hu
        rw [hπpow]
        exact hu
      have hrel : (u : K) - 1 ≤ᵥ (π : K) ^ d :=
        (Valuation.vle_iff_le (v := (Valued.v : Valuation K
          (WithZero (Multiplicative ℤ))))).2 hval
      have hcan' : ValuativeRel.valuation K ((u : K) - 1) ≤
          ValuativeRel.valuation K ((π : K) ^ d) :=
        (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).1 hrel
      have hcan : ValuativeRel.valuation K ((u : K) - 1) ≤
          (ValuativeRel.valuation K (π : K)) ^ d := by
        simpa only [map_pow] using hcan'
      apply (TauCeti.mem_unitFiltration_iff_valuation_sub_one_le
        (K := K) (i := d) (by omega) hπ).2
      exact hcan
    let T : TorusRep D H v := {
      V := Q → ℂ
      σa := fun x => torusIndAux_torusRegularOp D H v (q x)
      σa_one := by
        simpa [q] using torusIndAux_torusRegularOp_one D H v
      σa_mul := by
        intro x y
        rw [map_mul q]
        have hcoeff : torusIndAux_torusCbarCoeff D H v (q x) (q y) =
            ((muThree D (H.hilb v x y) : ℂˣ) : ℂ) := by
          dsimp [torusIndAux_torusCbarCoeff]
          rw [torusIndAux_torusCbar_mk]
        simpa [hcoeff] using torusIndAux_torusRegularOp_mul D H v (q x) (q y)
      σa_cube := by
        intro t
        have htmem : t ^ 3 ∈ P := by
          exact ⟨t, by simp [powMonoidHom_apply]⟩
        have hq : q (t ^ 3) = 1 := (QuotientGroup.eq_one_iff (N := P) (t ^ 3)).2 htmem
        rw [hq]
        exact torusIndAux_torusRegularOp_one D H v
      σa_smooth := by
        refine ⟨d, hdpos, ?_⟩
        intro u hu
        have humem := hballMem u hu
        have hcube : u ∈ P := hdeep humem
        have hq : q u = 1 := (QuotientGroup.eq_one_iff (N := P) u).2 hcube
        rw [hq]
        exact torusIndAux_torusRegularOp_one D H v
      σa_finite := by
        change (Set.range (fun x => torusIndAux_torusRegularOp D H v (q x))).Finite
        apply (Set.finite_range (fun a : Q => torusIndAux_torusRegularOp D H v a)).subset
        rintro f ⟨x, rfl⟩
        exact ⟨q x, rfl⟩
    }
    have hnontriv : Nontrivial (Q → ℂ) := inferInstance
    exact ⟨T, hnontriv, fun ht => (htame ht).elim⟩

/-- **tor:K-fixed**: at a tame place, the `a(O^×)`-fixed vectors of `V` are the multiples of `e_0`. -/
theorem tame_unitFixed (T : TorusRep D H v) (B : TameTorusBasis T) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x : T.V) (hx : ∀ u, IsLocUnit v u → T.σa u x = x) : ∃ c : ℂ, x = c • B.e 0 := by
  obtain ⟨u, hu, hχ6, hχ2⟩ := torusIndAux_exists_localChi_sq_ne_one D v hv
  let χ := localChi D v u
  have hχne : χ ≠ 0 := by
    intro hzero
    have hχ6' : χ ^ (6 : ℕ) = 1 := by simpa [χ] using hχ6
    rw [hzero] at hχ6'
    norm_num at hχ6'
  have hχ2' : χ ^ 2 ≠ 1 := by simpa [χ] using hχ2
  have hχ6' : χ ^ (6 : ℕ) = 1 := by simpa [χ] using hχ6
  have hχ4 : χ ^ 4 ≠ 1 := by
    intro h4
    have hpow : χ ^ 6 = χ ^ 4 * χ ^ 2 := by ring
    rw [hχ6', h4] at hpow
    exact hχ2' (by simpa using hpow.symm)
  have hχ8 : χ ^ 8 ≠ 1 := by
    intro h8
    have hpow : χ ^ 8 = χ ^ 6 * χ ^ 2 := by ring
    rw [h8, hχ6'] at hpow
    exact hχ2' (by simpa using hpow.symm)
  let b : Module.Basis (ZMod 3) ℂ T.V := Module.Basis.mk B.linIndep B.spans.ge
  have hbasis (k : ZMod 3) : b k = B.e k := Module.Basis.mk_apply _ _ _
  have hdiag (k : ZMod 3) :
      T.σa u (b k) = χ ^ (4 * (k.val : ℤ)) • b k := by
    rw [hbasis]
    calc
      T.σa u (B.e k) = χ ^ (2 * (0 + 2 * (k.val : ℤ))) • B.e k := by
        simpa [χ] using B.act 0 u hu k
      _ = χ ^ (4 * (k.val : ℤ)) • B.e k := by congr 1 <;> ring
  have hTx : T.σa u x =
      ∑ k : ZMod 3, (χ ^ (4 * (k.val : ℤ)) * b.repr x k) • b k := by
    have hxsum : x = ∑ k : ZMod 3, b.repr x k • b k := (b.sum_repr x).symm
    calc
      T.σa u x = T.σa u (∑ k : ZMod 3, b.repr x k • b k) := by
        exact congrArg (T.σa u) hxsum
      _ = ∑ k : ZMod 3, T.σa u (b.repr x k • b k) := map_sum _ _ _
      _ = ∑ k : ZMod 3, (χ ^ (4 * (k.val : ℤ)) * b.repr x k) • b k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [map_smul, hdiag, smul_smul]
        congr 1
        ring
  have hcoord (k : ZMod 3) :
      (χ ^ (4 * (k.val : ℤ)) - 1) * b.repr x k = 0 := by
    have hfixed := hx u hu
    have h := congrArg (fun y : T.V => b.repr y k) hfixed
    rw [hTx] at h
    simp only [map_sum, map_smul, Module.Basis.repr_self] at h
    change (∑ i : ZMod 3,
      (χ ^ (4 * (i.val : ℤ)) * b.repr x i) • Finsupp.single i (1 : ℂ)) k = b.repr x k at h
    rw [Finsupp.finsetSum_apply] at h
    simp [Finsupp.smul_apply, Finsupp.single_apply] at h
    calc
      (χ ^ (4 * (k.val : ℤ)) - 1) * b.repr x k =
          χ ^ (4 * (k.val : ℤ)) * b.repr x k - b.repr x k := by ring
      _ = 0 := by
        have hp : χ ^ (4 * (k.val : ℤ)) * b.repr x k = b.repr x k := by simpa using h
        rw [hp]
        ring
  have hval1 : (1 : ZMod 3).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
  have hval2 : (2 : ZMod 3).val = 2 := by
    rw [ZMod.val_two_eq_two_mod]
  have hrepr1 : b.repr x (1 : ZMod 3) = 0 := by
    have h := hcoord (1 : ZMod 3)
    have hf : χ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hχ4
    have hs : (χ ^ 4 - 1) * b.repr x 1 = 0 := by simpa [hval1] using h
    exact (mul_eq_zero.mp hs).resolve_left hf
  have hrepr2 : b.repr x (2 : ZMod 3) = 0 := by
    have h := hcoord (2 : ZMod 3)
    have hf : χ ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hχ8
    have hs : (χ ^ 8 - 1) * b.repr x 2 = 0 := by simpa [hval2] using h
    exact (mul_eq_zero.mp hs).resolve_left hf
  have hrepr : ∀ k : ZMod 3, k ≠ 0 → b.repr x k = 0 := by
    intro k hk
    have hvalne : k.val ≠ 0 := by
      intro hzero
      apply hk
      apply (ZMod.val_injective 3)
      simpa [hzero]
    have hvalCases : k.val = 1 ∨ k.val = 2 := by
      have hklt := k.val_lt
      omega
    rcases hvalCases with hval | hval
    · have hk1 : k = 1 := by
        apply (ZMod.val_injective 3)
        rw [hval1]
        exact hval
      rw [hk1]
      exact hrepr1
    · have hk2 : k = 2 := by
        apply (ZMod.val_injective 3)
        rw [hval2]
        exact hval
      rw [hk2]
      exact hrepr2
  refine ⟨b.repr x 0, ?_⟩
  have hsum : (∑ k : ZMod 3, b.repr x k • b k) = b.repr x 0 • b 0 := by
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · intro k hk hk0
      simp [hrepr k hk0]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  calc
    x = ∑ k : ZMod 3, b.repr x k • b k := (b.sum_repr x).symm
    _ = b.repr x 0 • b 0 := hsum
    _ = b.repr x 0 • B.e 0 := by rw [hbasis]

/-- **def:weyl-basis**: `e^w_k := e_{-k}` is a tame basis of the Weyl conjugate `T.weyl`
(uses `localChi(u⁻¹) = localChi(u)⁻¹` and `localChi(u)^6 = 1` on local units). -/
def TameTorusBasis.weyl {T : TorusRep D H v} (B : TameTorusBasis T) : TameTorusBasis T.weyl where
  e k := B.e (-k)
  linIndep := by
    dsimp [TorusRep.weyl]
    exact B.linIndep.comp (fun k : ZMod 3 => -k) (by
      intro k k' h
      exact neg_injective h)
  spans := by
    simp only [TorusRep.weyl]
    have hrange : Set.range (fun k : ZMod 3 => B.e (-k)) = Set.range B.e := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨-k, by simp⟩
      · rintro ⟨k, rfl⟩
        exact ⟨-k, by simp⟩
    rw [hrange]
    exact B.spans
  act := by
    intro j u hu k
    let χ := localChi D v u
    let i : ZMod 3 := -k - (j : ZMod 3)
    let y : (v.adicCompletion F)ˣ := unifLoc v ^ j * u
    let n : ℤ := 2 * (j + 2 * (i.val : ℤ))
    let m : ℤ := 2 * (j + 2 * (k.val : ℤ))
    have he1 : B.e (1 : ZMod 3) ≠ 0 := B.linIndep.ne_zero 1
    have hact1 := B.act 0 u hu (1 : ZMod 3)
    have hχne : χ ≠ 0 := by
      intro hzero
      have hval1 : (1 : ZMod 3).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
      have hact1' : T.σa u (B.e (1 : ZMod 3)) =
          χ ^ (2 * (0 + 2 * ((1 : ZMod 3).val : ℤ))) • B.e (1 : ZMod 3) := by
        simpa [hval1] using hact1
      have hzeroAct : T.σa u (B.e (1 : ZMod 3)) = 0 := by
        calc
          T.σa u (B.e (1 : ZMod 3)) =
              χ ^ (2 * (0 + 2 * ((1 : ZMod 3).val : ℤ))) • B.e (1 : ZMod 3) := hact1'
          _ = 0 := by rw [hzero]; norm_num [hval1]
      apply he1
      exact torusIndAux_torusRep_sigma_injective T u (by simpa using hzeroAct)
    have hχ6 : χ ^ (6 : ℕ) = 1 := torusIndAux_localChi_six_of_nezero D v u hχne
    have hidx : i + (j : ZMod 3) = -k := by
      dsimp [i]
      group
    have hact : T.σa y (B.e i) = χ ^ n • B.e (-k) := by
      simpa [y, χ, n, hidx] using B.act j u hu i
    have hleft : T.σa y⁻¹ (T.σa y (B.e i)) = B.e i := by
      have h := congrArg (fun f : T.V →ₗ[ℂ] T.V => f (B.e i)) (torusIndAux_torusRep_sigma_inv T y)
      simpa [LinearMap.comp_apply] using h
    have hscaled : B.e i = χ ^ n • T.σa y⁻¹ (B.e (-k)) := by
      calc
        B.e i = T.σa y⁻¹ (T.σa y (B.e i)) := hleft.symm
        _ = T.σa y⁻¹ (χ ^ n • B.e (-k)) := by rw [hact]
        _ = χ ^ n • T.σa y⁻¹ (B.e (-k)) := map_smul _ _ _
    have hscale : T.σa y⁻¹ (B.e (-k)) = χ ^ (-n) • B.e i := by
      have h := congrArg (fun z : T.V => (χ ^ n)⁻¹ • z) hscaled
      have hcoef : χ ^ n ≠ 0 := zpow_ne_zero _ hχne
      calc
        T.σa y⁻¹ (B.e (-k)) = (χ ^ n)⁻¹ • ((χ ^ n) • T.σa y⁻¹ (B.e (-k))) := by
          rw [smul_smul, inv_mul_cancel₀ hcoef, one_smul]
        _ = (χ ^ n)⁻¹ • B.e i := h.symm
        _ = χ ^ (-n) • B.e i := by rw [← zpow_neg]
    have hsumZval : (i.val : ZMod 3) + (k.val : ZMod 3) + (j : ZMod 3) = 0 := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      dsimp [i]
      group
    have hdiv : (3 : ℤ) ∣ (i.val : ℤ) + (k.val : ℤ) + j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simpa only [Int.cast_add, Int.cast_natCast] using hsumZval
    obtain ⟨r, hr⟩ := hdiv
    have hmn : m + n = 6 * (2 * r) := by
      dsimp [m, n]
      nlinarith [hr]
    have hneg : -n = m - 6 * (2 * r) := by omega
    have hχ6z : χ ^ (6 : ℤ) = 1 := by simpa using hχ6
    have hpower : χ ^ (-n) = χ ^ m := by
      rw [hneg, zpow_sub₀ hχne]
      simp [zpow_mul, hχ6z]
    have hi : i = -(k + (j : ZMod 3)) := by
      dsimp [i]
      group
    change T.σa y⁻¹ (B.e (-k)) = χ ^ m • B.e (-(k + (j : ZMod 3)))
    simpa [χ, y, m, hi, hpower] using hscale

/-- **def:ind**: sections of the normalized induced representation `I(σ, s)`:
`f(n(x) z(ζ) a(y) g) = ζ |y|^{1/2+s} σ(a(y)) f(g)`, right-invariant under some `Kc m`. -/
def IsSection (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ) (f : L.L → T.V) : Prop :=
  (∀ (x : v.adicCompletion F) (y : (v.adicCompletion F)ˣ) (g : L.L),
    f (L.n (Multiplicative.ofAdd x) * L.a y * g) = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (f g)) ∧
  (∀ ζ g, f (L.z ζ * g) = ((ζ : ℂˣ) : ℂ) • f g) ∧
  (∃ m, L.m0 ≤ m ∧ ∀ g, ∀ k ∈ L.Kc m, f (g * k) = f g)

/-- Right translation `(π(g)f)(h) = f(hg)`. -/
def rtr {G V : Type} [Mul G] (g : G) (f : G → V) : G → V := fun h => f (h * g)

/-- **ind:rtr**: sections are stable under right translation (`g⁻¹ Kc(m') g ⊆ Kc(m)` for large `m'`). -/
theorem IsSection.rtr {L : FinLocalCover D H v} {T : TorusRep D H v} {s : ℂ} {f : L.L → T.V}
    (hf : IsSection L T s f) (g : L.L) : IsSection L T s (rtr g f) := by
  rcases hf with ⟨hN, hZ, ⟨m, hm, hfix⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y u
    change f ((L.n (Multiplicative.ofAdd x) * L.a y * u) * g) =
      ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (f (u * g))
    simpa [mul_assoc] using hN x y (u * g)
  · intro ζ u
    change f ((L.z ζ * u) * g) = ((ζ : ℂˣ) : ℂ) • f (u * g)
    simpa [mul_assoc] using hZ ζ (u * g)
  · have hconj : Continuous (fun k : L.L => g⁻¹ * k * g) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hopen : IsOpen {k : L.L | g⁻¹ * k * g ∈ L.Kc m} :=
      IsOpen.preimage hconj (L.Kc_open m hm)
    have hnhds : {k : L.L | g⁻¹ * k * g ∈ L.Kc m} ∈ nhds (1 : L.L) := by
      apply hopen.mem_nhds
      simp
    obtain ⟨m', hm', hsub⟩ := L.Kc_nhds _ hnhds
    refine ⟨m', hm', ?_⟩
    intro u k hk
    change f ((u * k) * g) = f (u * g)
    rw [show (u * k) * g = (u * g) * (g⁻¹ * k * g) by group]
    exact hfix (u * g) (g⁻¹ * k * g) (hsub hk)


end Torus

end ArtinPrimitiveRoots.A1.Theta
