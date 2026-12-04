import ArtinPrimitiveRoots.Theta.TorusIndPart3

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

/-- **def:tor-rep**: a genuine smooth representation of the covering torus with unitary central
character `z(ζ)a(t³) ↦ ζ`, given as a projective representation of `K^×` with the torus cocycle. -/
structure TorusRep (D : FieldData F) (H : HilbertData F) (v : FinPlace F) where
  V : Type
  [nacg : NormedAddCommGroup V]
  [nsp : NormedSpace ℂ V]
  [fd : FiniteDimensional ℂ V]
  σa : (v.adicCompletion F)ˣ → V →ₗ[ℂ] V
  σa_one : σa 1 = LinearMap.id
  σa_mul : ∀ x y, (σa x).comp (σa y) = ((muThree D (H.hilb v x y) : ℂˣ) : ℂ) • σa (x * y)
  σa_cube : ∀ t, σa (t ^ 3) = LinearMap.id
  σa_smooth : ∃ m : ℕ, 0 < m ∧ ∀ u : (v.adicCompletion F)ˣ,
    ((u : v.adicCompletion F) - 1) ∈ ball v m → σa u = LinearMap.id
  /-- `σa` takes finitely many values (it factors through `K^×/(K^{×3}(1+𝔭^m))` up to `μ3`);
  this gives the uniform bounds used in P-LOCAL-INT -/
  σa_finite : (Set.range σa).Finite

attribute [instance] TorusRep.nacg TorusRep.nsp TorusRep.fd

theorem torusIndAux_hilb_one_left (H : HilbertData F) (v : FinPlace F)
    (y : (v.adicCompletion F)ˣ) : H.hilb v 1 y = 1 := by
  let z := H.hilb v 1 y
  have h : z * 1 = z * z := by
    simpa [z] using (H.mul_left v 1 1 y)
  exact (mul_left_cancel h).symm

theorem torusIndAux_hilb_one_right (H : HilbertData F) (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) : H.hilb v x 1 = 1 := by
  let z := H.hilb v x 1
  have h : z * 1 = z * z := by
    simpa [z] using (H.mul_right v x 1 1)
  exact (mul_left_cancel h).symm

theorem torusIndAux_hilb_inv_left (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) :
    H.hilb v (x⁻¹) y = (H.hilb v x y)⁻¹ := by
  let a := H.hilb v x y
  let b := H.hilb v (x⁻¹) y
  have hab : a * b = 1 := by
    have h := H.mul_left v x x⁻¹ y
    rw [mul_inv_cancel, torusIndAux_hilb_one_left H v y] at h
    exact h.symm
  calc
    b = 1 * b := by simp
    _ = (a⁻¹ * a) * b := by simp
    _ = a⁻¹ * (a * b) := by rw [mul_assoc]
    _ = a⁻¹ := by rw [hab]; simp

theorem torusIndAux_hilb_inv_right (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) :
    H.hilb v x (y⁻¹) = (H.hilb v x y)⁻¹ := by
  let a := H.hilb v x y
  let b := H.hilb v x (y⁻¹)
  have hab : a * b = 1 := by
    have h := H.mul_right v x y y⁻¹
    rw [mul_inv_cancel, torusIndAux_hilb_one_right H v x] at h
    exact h.symm
  calc
    b = 1 * b := by simp
    _ = (a⁻¹ * a) * b := by simp
    _ = a⁻¹ * (a * b) := by rw [mul_assoc]
    _ = a⁻¹ := by rw [hab]; simp

theorem torusIndAux_hilb_inv_inv (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) :
    H.hilb v (x⁻¹) (y⁻¹) = H.hilb v x y := by
  rw [torusIndAux_hilb_inv_left H v x (y⁻¹), torusIndAux_hilb_inv_right H v x y, inv_inv]

theorem torusIndAux_muThree_sq_one (D : FieldData F) (ζ : rootsOfUnity 6 F)
    (hζ : ζ ^ 2 = 1) : muThree D ζ = 1 := by
  apply rootsOfUnity.coe_injective
  change D.σ0 ((((ζ ^ 2 : rootsOfUnity 6 F) : Fˣ) : F)) = 1
  rw [hζ]
  simp

theorem torusIndAux_torusRep_sigma_inv (T : TorusRep D H v) (x : (v.adicCompletion F)ˣ) :
    (T.σa x⁻¹).comp (T.σa x) = LinearMap.id := by
  let z := H.hilb v x x
  have hz : z ^ 2 = 1 := by simpa [z, pow_two] using H.skew v x x
  have hzinv : z⁻¹ = z := by
    calc
      z⁻¹ = z⁻¹ * 1 := by simp
      _ = z⁻¹ * (z * z) := by rw [← pow_two, hz]
      _ = z := by group
  have hcoeff : muThree D (H.hilb v (x⁻¹) x) = 1 := by
    rw [torusIndAux_hilb_inv_left H v x x, hzinv]
    exact torusIndAux_muThree_sq_one D z hz
  have h := T.σa_mul x⁻¹ x
  rw [hcoeff] at h
  simpa [T.σa_one] using h

theorem torusIndAux_torusRep_sigma_injective (T : TorusRep D H v) (x : (v.adicCompletion F)ˣ) :
    Function.Injective (T.σa x) := by
  intro a b hab
  have h := congrArg (T.σa x⁻¹) hab
  have hinv := congrArg (fun f : T.V →ₗ[ℂ] T.V => f a) (torusIndAux_torusRep_sigma_inv T x)
  have hinv' : T.σa x⁻¹ (T.σa x a) = a := by
    simpa [LinearMap.comp_apply] using hinv
  rw [hinv'] at h
  have hinvB : T.σa x⁻¹ (T.σa x b) = b := by
    have hB := congrArg (fun f : T.V →ₗ[ℂ] T.V => f b) (torusIndAux_torusRep_sigma_inv T x)
    simpa [LinearMap.comp_apply] using hB
  rw [hinvB] at h
  exact h

/-- **def:weyl-rep**: the Weyl conjugate `y ↦ σa(y⁻¹)` (same cocycle, since `hilb(x⁻¹,y⁻¹) = hilb(x,y)`);
`I(T.weyl, -s)` is the target of the intertwining operator (P-LOCAL-INT). -/
def TorusRep.weyl (T : TorusRep D H v) : TorusRep D H v where
  V := T.V
  σa y := T.σa y⁻¹
  σa_one := by simpa using T.σa_one
  σa_mul := by
    intro x y
    simpa [torusIndAux_hilb_inv_inv H v x y, mul_comm] using T.σa_mul x⁻¹ y⁻¹
  σa_cube := by intro t; simpa [← inv_pow] using T.σa_cube t⁻¹
  σa_smooth := by
    obtain ⟨m, hm, hsmooth⟩ := T.σa_smooth
    refine ⟨m, hm, ?_⟩
    intro u hu
    apply hsmooth u⁻¹
    have huVal : Valued.v ((u : v.adicCompletion F) - 1) < 1 := by
      have hball : Valued.v ((u : v.adicCompletion F) - 1) ≤ WithZero.exp (-(m : ℤ)) := hu
      have hexp : WithZero.exp (-(m : ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        exact_mod_cast (neg_lt_zero.mpr (Nat.cast_pos.mpr hm))
      exact lt_of_le_of_lt hball hexp
    have huNorm : Valued.v (u : v.adicCompletion F) = 1 := by
      have h := Valuation.map_add_eq_of_lt_right
        (v := (Valued.v : Valuation (v.adicCompletion F) _))
        (x := (u : v.adicCompletion F) - 1) (y := (1 : v.adicCompletion F))
        (by simpa using huVal)
      simpa [sub_add_cancel] using h
    have hidentity : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 =
        -(((u : v.adicCompletion F) - 1) * (u : v.adicCompletion F)⁻¹) := by
      simp only [Units.val_inv_eq_inv_val]
      field_simp
      ring
    have huInvVal : Valued.v (((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) =
        Valued.v ((u : v.adicCompletion F) - 1) := by
      rw [hidentity, Valuation.map_neg, Valuation.map_mul, map_inv₀, huNorm]
      simp
    change Valued.v (((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) ≤
      WithZero.exp (-(m : ℤ))
    rw [huInvVal]
    exact hu
  σa_finite := by
    change (Set.range (fun y => T.σa y⁻¹)).Finite
    have hrange : Set.range (fun y => T.σa y⁻¹) = Set.range T.σa := by
      ext f
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y⁻¹, by simp⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y⁻¹, by simp⟩
    rw [hrange]
    exact T.σa_finite

/-- **tor:tame-basis**: at a tame place, the explicit model `e_0, e_1, e_2` with
`σ(a(ϖ^j u)) e_k = ρ(u)^{j+2k} e_{k+j}`, `ρ = localChi²` (10:250–275, unitary normalization). -/
structure TameTorusBasis (T : TorusRep D H v) where
  e : ZMod 3 → T.V
  linIndep : LinearIndependent ℂ e
  spans : Submodule.span ℂ (Set.range e) = ⊤
  act : ∀ (j : ℤ) (u : (v.adicCompletion F)ˣ), IsLocUnit v u → ∀ k : ZMod 3,
    T.σa (unifLoc v ^ j * u) (e k) = (localChi D v u) ^ (2 * (j + 2 * (k.val : ℤ))) • e (k + (j : ZMod 3))

theorem torusIndAux_chi_six_of_residue (D : FieldData F) (v : FinPlace F) (x : F)
    (hx : residue v x ≠ 0) : chi D v x ^ (6 : ℕ) = 1 := by
  have h := congrArg Units.val
    ((mem_rootsOfUnity 6 (chiAlg v x : (𝓞 F)ˣ)).1 (chiAlg v x).property)
  rw [chi, if_neg hx, ← map_pow, ← map_pow]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_one] using
    congrArg (fun a : 𝓞 F => D.σ0 (algebraMap (𝓞 F) F a)) h

theorem torusIndAux_localChi_six_of_nezero (D : FieldData F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) (hu : localChi D v u ≠ 0) : localChi D v u ^ (6 : ℕ) = 1 := by
  classical
  by_cases h : ∃ a : 𝓞 F, a ∉ v.asIdeal ∧
      Valued.v ((u : v.adicCompletion F) - algebraMap F _ (algebraMap (𝓞 F) F a)) < 1
  · let a := h.choose
    have ha := h.choose_spec.1
    have heq : localChi D v u = chi D v (algebraMap (𝓞 F) F a) := by
      unfold localChi
      rw [dif_pos h]
    have hχ : chi D v (algebraMap (𝓞 F) F a) ≠ 0 := by
      rw [← heq]
      exact hu
    have hres : residue v (algebraMap (𝓞 F) F a) ≠ 0 := by
      intro hr
      exact hχ (by simp [chi, hr])
    rw [heq]
    exact torusIndAux_chi_six_of_residue D v _ hres
  · have hzero : localChi D v u = 0 := by
      unfold localChi
      rw [dif_neg h]
    exact False.elim (hu hzero)

theorem torusIndAux_residue_algebraMap_local (v : FinPlace F) (a : 𝓞 F) :
    residue v (algebraMap (𝓞 F) F a) = Ideal.Quotient.mk v.asIdeal a := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let h : ∃ ab : 𝓞 F × 𝓞 F, ab.2 ∉ v.asIdeal ∧
      algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F ab.2 = algebraMap (𝓞 F) F ab.1 :=
    ⟨(a, 1), Ideal.IsPrime.one_notMem v.isPrime, by simp⟩
  have hcross : h.choose.1 = a * h.choose.2 := by
    apply (IsFractionRing.injective (𝓞 F) F)
    simpa only [map_mul] using h.choose_spec.2.symm
  have hq : Ideal.Quotient.mk v.asIdeal h.choose.1 =
      Ideal.Quotient.mk v.asIdeal a * Ideal.Quotient.mk v.asIdeal h.choose.2 := by
    rw [hcross, map_mul]
  have hcq : Ideal.Quotient.mk v.asIdeal h.choose.2 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using h.choose_spec.1
  unfold residue
  rw [dif_pos h]
  rw [hq, mul_assoc, mul_inv_cancel₀ hcq, mul_one]

theorem torusIndAux_chi_eq_of_residue_eq (D : FieldData F) (v : FinPlace F) (x y : F)
    (h : residue v x = residue v y) : chi D v x = chi D v y := by
  simp only [chi, chiAlg, h]

theorem torusIndAux_residue_integer_eq_of_valuation_sub_lt_one (v : FinPlace F) (a b : 𝓞 F)
    (h : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F (a - b)) < 1) :
    Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  have hab : a - b ∈ v.asIdeal := by
    apply (v.valuation_lt_one_iff_mem (K := F) _).1
    exact h
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).2 hab
  have hsub : Ideal.Quotient.mk v.asIdeal a - Ideal.Quotient.mk v.asIdeal b = 0 := by
    simpa only [map_sub] using hzero
  exact sub_eq_zero.mp hsub


end Torus

end ArtinPrimitiveRoots.A1.Theta
