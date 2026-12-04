import ArtinPrimitiveRoots.Theta.TorusIndPart6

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

theorem torusIndAux_torus_muThree_inv (D : FieldData F) (ζ : rootsOfUnity 6 F) :
    muThree D (ζ⁻¹) = (muThree D ζ)⁻¹ := by
  have h : muThree D ζ * muThree D (ζ⁻¹) = 1 := by
    calc
      _ = muThree D (ζ * ζ⁻¹) := (torusIndAux_torus_muThree_mul D ζ ζ⁻¹).symm
      _ = 1 := by simp [torusIndAux_torus_muThree_one]
  exact eq_inv_of_mul_eq_one_right h

def torusIndAux_torusRhoUnit (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) : ℂˣ :=
  ((muThree D (H.hilb v (unifLoc v) u) : ℂˣ))⁻¹

theorem torusIndAux_torusRhoUnit_mul (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (u u' : (v.adicCompletion F)ˣ) :
    torusIndAux_torusRhoUnit D H v (u * u') = torusIndAux_torusRhoUnit D H v u * torusIndAux_torusRhoUnit D H v u' := by
  have hmu : muThree D (H.hilb v (unifLoc v) (u * u')) =
      muThree D (H.hilb v (unifLoc v) u) * muThree D (H.hilb v (unifLoc v) u') := by
    rw [H.mul_right, torusIndAux_torus_muThree_mul]
  have h := congrArg (fun z : rootsOfUnity 3 ℂ => (z : ℂˣ)⁻¹) hmu
  simpa [torusIndAux_torusRhoUnit, mul_inv_rev, mul_comm] using h

theorem torusIndAux_torusRhoUnit_one (D : FieldData F) (H : HilbertData F) (v : FinPlace F) :
    torusIndAux_torusRhoUnit D H v 1 = 1 := by
  simp [torusIndAux_torusRhoUnit, torusIndAux_hilb_one_right, torusIndAux_torus_muThree_one]

theorem torusIndAux_torus_muThree_hilb_zpow_left (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) (n : ℤ) :
    muThree D (H.hilb v (x ^ n) y) = (muThree D (H.hilb v x y)) ^ n := by
  let φ : (v.adicCompletion F)ˣ →* rootsOfUnity 3 ℂ := {
    toFun := fun a => muThree D (H.hilb v a y)
    map_one' := by rw [torusIndAux_hilb_one_left, torusIndAux_torus_muThree_one]
    map_mul' := by intro a b; rw [H.mul_left, torusIndAux_torus_muThree_mul]
  }
  change φ (x ^ n) = φ x ^ n
  exact φ.map_zpow x n

theorem torusIndAux_torus_muThree_hilb_zpow_right (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) (n : ℤ) :
    muThree D (H.hilb v x (y ^ n)) = (muThree D (H.hilb v x y)) ^ n := by
  let φ : (v.adicCompletion F)ˣ →* rootsOfUnity 3 ℂ := {
    toFun := fun b => muThree D (H.hilb v x b)
    map_one' := by rw [torusIndAux_hilb_one_right, torusIndAux_torus_muThree_one]
    map_mul' := by intro a b; rw [H.mul_right, torusIndAux_torus_muThree_mul]
  }
  change φ (y ^ n) = φ y ^ n
  exact φ.map_zpow y n

theorem torusIndAux_torus_muThree_unif_unit (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    ((muThree D (H.hilb v (unifLoc v) u) : ℂˣ) : ℂ) =
      (localChi D v u ^ 2)⁻¹ := by
  obtain ⟨a, ha, hta⟩ := torusIndAux_local_unit_approximant v u hu
  let a₀ : Fˣ := Units.mk0 (a : F) (by
    intro hz
    apply ha
    have h : a = 0 := IsFractionRing.injective (𝓞 F) F (by simpa using hz)
    rw [h]
    exact Ideal.zero_mem _)
  let aLoc : (v.adicCompletion F)ˣ := toLoc v a₀
  let π : Fˣ := Units.mk0 (unif v) (unif_ne_zero v)
  have hπval : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
    dsimp [unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (unif v)) = 1 := by
    rw [torusIndAux_torus_count_spanSingleton_eq_neg_log_valuation v (unif v) (unif_ne_zero v),
      hπval, WithZero.log_exp]
    norm_num
  have hresA : residue v (a : F) ≠ 0 := by
    rw [torusIndAux_residue_algebraMap_local]
    exact fun hz => ha ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have htame := H.tame v hv a₀ π hresA
  have htame' : (((H.hilb v aLoc (unifLoc v) : rootsOfUnity 6 F) : Fˣ) : F) =
      algebraMap (𝓞 F) F (((chiAlg v (a : F) : (𝓞 F)ˣ) : 𝓞 F)) := by
    simpa [a₀, aLoc, π, unifLoc, hcount, zpow_one] using htame
  have hchi : D.σ0 ((((H.hilb v aLoc (unifLoc v) : rootsOfUnity 6 F) : Fˣ) : F)) =
      chi D v (a : F) := by
    rw [chi, if_neg hresA]
    exact congrArg D.σ0 htame'
  have hreplace := torusIndAux_torus_hilb_replace_left H v hv u hu a ha hta a₀ rfl (unifLoc v)
  let ζ : rootsOfUnity 6 F := H.hilb v aLoc (unifLoc v)
  have hpiu : H.hilb v (unifLoc v) u = ζ⁻¹ := by
    have hskew := H.skew v (unifLoc v) u
    rw [hreplace] at hskew
    exact eq_inv_of_mul_eq_one_left hskew
  have hmuZeta : ((muThree D ζ : ℂˣ) : ℂ) = chi D v (a : F) ^ 2 := by
    simp [ζ, muThree, hchi]
  calc
    ((muThree D (H.hilb v (unifLoc v) u) : ℂˣ) : ℂ) =
        ((muThree D (ζ⁻¹) : ℂˣ) : ℂ) := by rw [hpiu]
    _ = ((muThree D ζ : ℂˣ) : ℂ)⁻¹ := by
          rw [torusIndAux_torus_muThree_inv]
          simp
    _ = (chi D v (a : F) ^ 2)⁻¹ := by rw [hmuZeta]
    _ = (localChi D v u ^ 2)⁻¹ := by rw [← torusIndAux_localChi_of_approx D v u a ha hta]

theorem torusIndAux_torus_ordv_mul (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
    ordv v (x * y) = ordv v x + ordv v y := by
  simp [ordv, map_mul, WithZero.unzero_mul, toAdd_mul] <;> omega

theorem torusIndAux_torus_unitPart_mul (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
    unitPart v (x * y) = unitPart v x * unitPart v y := by
  simp [unitPart, torusIndAux_torus_ordv_mul, zpow_add, mul_comm, mul_left_comm, mul_assoc]

theorem torusIndAux_torus_unifLoc_val (v : FinPlace F) :
    Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
  change Valued.v (algebraMap F (v.adicCompletion F) (unif v)) = _
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
  exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec

theorem torusIndAux_torus_ordv_val (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    Valued.v (x : v.adicCompletion F) = WithZero.exp (-(ordv v x)) := by
  have hx : Valued.v (x : v.adicCompletion F) ≠ 0 := by
    exact (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) _)).mpr x.ne_zero
  have htoAdd : Multiplicative.toAdd (WithZero.unzero hx) = -(ordv v x) := by
    simp [ordv]
  change Valued.v (x : v.adicCompletion F) = Multiplicative.ofAdd (-(ordv v x))
  exact (WithZero.toAdd_unzero_eq_iff hx (-(ordv v x))).1 htoAdd

theorem torusIndAux_torus_ordv_one (v : FinPlace F) : ordv v (1 : (v.adicCompletion F)ˣ) = 0 := by
  have h := (torusIndAux_torus_ordv_val v (1 : (v.adicCompletion F)ˣ)).symm
  have hExp : WithZero.exp (-(ordv v (1 : (v.adicCompletion F)ˣ))) =
      WithZero.exp (0 : ℤ) := by simpa using h
  have hInt := WithZero.exp_injective hExp
  omega

theorem torusIndAux_torus_unitPart_one (v : FinPlace F) :
    unitPart v (1 : (v.adicCompletion F)ˣ) = 1 := by
  simp [unitPart, torusIndAux_torus_ordv_one]

theorem torusIndAux_torus_unitPart_val (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    Valued.v (unitPart v x : v.adicCompletion F) = 1 := by
  calc
    Valued.v (unitPart v x : v.adicCompletion F) =
        Valued.v (x : v.adicCompletion F) *
          Valued.v (unifLoc v : v.adicCompletion F) ^ (-ordv v x) := by
      simp [unitPart, unifLoc, map_mul, map_zpow₀]
    _ = 1 := by
      rw [torusIndAux_torus_ordv_val, torusIndAux_torus_unifLoc_val]
      rw [← WithZero.exp_zsmul (-ordv v x) (-1 : ℤ), ← WithZero.exp_add]
      simp

theorem torusIndAux_torus_unitPart_isLocUnit (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    IsLocUnit v (unitPart v x) := by
  have hval := torusIndAux_torus_unitPart_val v x
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hval.le
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one, le_refl]

theorem torusIndAux_torus_valued_eq_one_of_locUnit (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    Valued.v (u : v.adicCompletion F) = 1 := by
  let O := v.adicCompletionIntegers F
  let uO : O := ⟨(u : v.adicCompletion F), hu.1⟩
  let uInvO : O := ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hu.2⟩
  have hprod : uO * uInvO = (1 : O) := by
    apply Subtype.ext
    simp [uO, uInvO]
  have hprod' : uInvO * uO = (1 : O) := by
    apply Subtype.ext
    simp [uO, uInvO]
  have huUnit : IsUnit uO := ⟨⟨uO, uInvO, hprod, hprod'⟩, rfl⟩
  have hval := (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mp huUnit
  simpa [uO] using hval

theorem torusIndAux_torus_ordv_unifLoc (v : FinPlace F) : ordv v (unifLoc v) = 1 := by
  have h := torusIndAux_torus_ordv_val v (unifLoc v)
  rw [torusIndAux_torus_unifLoc_val] at h
  have hInt := WithZero.exp_injective h
  omega

theorem torusIndAux_torus_ordv_locUnit_zero (v : FinPlace F) (u : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u) : ordv v u = 0 := by
  have hval := torusIndAux_torus_valued_eq_one_of_locUnit v u hu
  have h := torusIndAux_torus_ordv_val v u
  rw [hval] at h
  have hInt : -(ordv v u) = 0 := by
    simpa using h.symm
  omega

theorem torusIndAux_torus_ordv_zpow (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (n : ℤ) :
    ordv v (x ^ n) = n * ordv v x := by
  have hvalpow : Valued.v ((x ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      Valued.v (x : v.adicCompletion F) ^ n := by simp
  have hExp : WithZero.exp (-(ordv v (x ^ n))) =
      WithZero.exp (-(n * ordv v x)) := by
    calc
      WithZero.exp (-(ordv v (x ^ n))) =
          Valued.v ((x ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) :=
        (torusIndAux_torus_ordv_val v (x ^ n)).symm
      _ = Valued.v (x : v.adicCompletion F) ^ n := hvalpow
      _ = WithZero.exp (-(ordv v x)) ^ n := by rw [torusIndAux_torus_ordv_val]
      _ = WithZero.exp (-(n * ordv v x)) := by
        rw [← WithZero.exp_zsmul n (-(ordv v x))]
        exact congrArg WithZero.exp (by rw [Int.zsmul_eq_mul, mul_neg])
  have hInt := WithZero.exp_injective hExp
  omega

theorem torusIndAux_torus_ordv_decomp (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    x = unifLoc v ^ (ordv v x) * unitPart v x := by
  unfold unitPart
  have hpi : unifLoc v ^ ordv v x * unifLoc v ^ (-(ordv v x)) = 1 := by
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  calc
    x = (unifLoc v ^ ordv v x * unifLoc v ^ (-(ordv v x))) * x := by
      rw [hpi]
      simp
    _ = unifLoc v ^ ordv v x *
        (x * unifLoc v ^ (-(ordv v x))) := by ac_rfl

theorem torusIndAux_torus_ordv_uniformizer_mul_unit (v : FinPlace F) (j : ℤ)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    ordv v (unifLoc v ^ j * u) = j := by
  rw [torusIndAux_torus_ordv_mul, torusIndAux_torus_ordv_zpow, torusIndAux_torus_ordv_unifLoc, torusIndAux_torus_ordv_locUnit_zero v u hu]
  simp

theorem torusIndAux_torus_unitPart_uniformizer_mul_unit (v : FinPlace F) (j : ℤ)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    unitPart v (unifLoc v ^ j * u) = u := by
  have hord := torusIndAux_torus_ordv_uniformizer_mul_unit v j u hu
  unfold unitPart
  rw [hord]
  have hpi : unifLoc v ^ j * unifLoc v ^ (-j) = 1 := by
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  calc
    (unifLoc v ^ j * u) * unifLoc v ^ (-j) =
        (unifLoc v ^ j * unifLoc v ^ (-j)) * u := by ac_rfl
    _ = u := by rw [hpi]; simp


end Torus

end ArtinPrimitiveRoots.A1.Theta
