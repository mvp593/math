import ArtinPrimitiveRoots.Theta.TorusIndPart7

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

theorem torusIndAux_torusRhoUnit_val (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) :
    ((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ) = localChi D v u ^ 2 := by
  have h := torusIndAux_torus_muThree_unif_unit D H v hv u hu
  dsimp [torusIndAux_torusRhoUnit]
  rw [Units.val_inv_eq_inv_val, h]
  simp

def torusIndAux_torusCVal (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) : ℂ :=
  ((muThree D (H.hilb v x y) : ℂˣ) : ℂ)

theorem torusIndAux_torusCVal_mul_left (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x x' y : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCVal D H v (x * x') y = torusIndAux_torusCVal D H v x y * torusIndAux_torusCVal D H v x' y := by
  simp [torusIndAux_torusCVal, H.mul_left, torusIndAux_torus_muThree_mul, Units.val_mul]

theorem torusIndAux_torusCVal_mul_right (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x y y' : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCVal D H v x (y * y') = torusIndAux_torusCVal D H v x y * torusIndAux_torusCVal D H v x y' := by
  simp [torusIndAux_torusCVal, H.mul_right, torusIndAux_torus_muThree_mul, Units.val_mul]

theorem torusIndAux_torusCVal_zpow_left (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) (n : ℤ) :
    torusIndAux_torusCVal D H v (x ^ n) y = (torusIndAux_torusCVal D H v x y) ^ n := by
  simpa [torusIndAux_torusCVal] using congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ))
    (torusIndAux_torus_muThree_hilb_zpow_left D H v x y n)

theorem torusIndAux_torusCVal_zpow_right (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) (n : ℤ) :
    torusIndAux_torusCVal D H v x (y ^ n) = (torusIndAux_torusCVal D H v x y) ^ n := by
  simpa [torusIndAux_torusCVal] using congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ))
    (torusIndAux_torus_muThree_hilb_zpow_right D H v x y n)

theorem torusIndAux_torusCVal_unifPow_unit (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (j : ℤ) (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    torusIndAux_torusCVal D H v (unifLoc v ^ j) u =
      ((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ) ^ (-j) := by
  have hbase : torusIndAux_torusCVal D H v (unifLoc v) u =
      (((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ)⁻¹) := by
    rw [torusIndAux_torusCVal, torusIndAux_torus_muThree_unif_unit D H v hv u hu,
      torusIndAux_torusRhoUnit_val D H v hv u hu]
  calc
    torusIndAux_torusCVal D H v (unifLoc v ^ j) u = torusIndAux_torusCVal D H v (unifLoc v) u ^ j :=
      torusIndAux_torusCVal_zpow_left D H v (unifLoc v) u j
    _ = ((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ) ^ (-j) := by rw [hbase]; simp [zpow_neg]

theorem torusIndAux_torusCVal_unit_unifPow (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u)
    (k : ℤ) (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    torusIndAux_torusCVal D H v u (unifLoc v ^ k) =
      ((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ) ^ k := by
  have hskew : H.hilb v u (unifLoc v ^ k) =
      (H.hilb v (unifLoc v ^ k) u)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (H.skew v u (unifLoc v ^ k))
  have hswap : torusIndAux_torusCVal D H v u (unifLoc v ^ k) =
      (torusIndAux_torusCVal D H v (unifLoc v ^ k) u)⁻¹ := by
    change ((muThree D (H.hilb v u (unifLoc v ^ k)) : ℂˣ) : ℂ) = _
    rw [hskew, torusIndAux_torus_muThree_inv]
    simp [torusIndAux_torusCVal, Units.val_inv_eq_inv_val]
  have hbase : torusIndAux_torusCVal D H v (unifLoc v) u =
      (((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ)⁻¹) := by
    rw [torusIndAux_torusCVal, torusIndAux_torus_muThree_unif_unit D H v hv u hu,
      torusIndAux_torusRhoUnit_val D H v hv u hu]
  calc
    torusIndAux_torusCVal D H v u (unifLoc v ^ k) =
        (torusIndAux_torusCVal D H v (unifLoc v ^ k) u)⁻¹ := hswap
    _ = (torusIndAux_torusCVal D H v (unifLoc v) u ^ k)⁻¹ := by
      rw [torusIndAux_torusCVal_zpow_left]
    _ = ((torusIndAux_torusRhoUnit D H v u : ℂˣ) : ℂ) ^ k := by rw [hbase]; simp [zpow_neg]

theorem torusIndAux_torusCVal_unifPowers (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (j k : ℤ) :
    torusIndAux_torusCVal D H v (unifLoc v ^ j) (unifLoc v ^ k) = 1 := by
  have hskew : (H.hilb v (unifLoc v) (unifLoc v)) ^ 2 = 1 := by
    simpa [pow_two] using H.skew v (unifLoc v) (unifLoc v)
  have hbase : muThree D (H.hilb v (unifLoc v) (unifLoc v)) = 1 :=
    torusIndAux_muThree_sq_one D (H.hilb v (unifLoc v) (unifLoc v)) hskew
  rw [torusIndAux_torusCVal_zpow_left, torusIndAux_torusCVal_zpow_right]
  change (torusIndAux_torusCVal D H v (unifLoc v) (unifLoc v) ^ k) ^ j = 1
  rw [show torusIndAux_torusCVal D H v (unifLoc v) (unifLoc v) = 1 by
    simpa [torusIndAux_torusCVal] using congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ)) hbase]
  simp

theorem torusIndAux_torus_tame_pair_formula (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x y : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCVal D H v x y =
      ((torusIndAux_torusRhoUnit D H v (unitPart v x) : ℂˣ) : ℂ) ^ (ordv v y) *
        ((torusIndAux_torusRhoUnit D H v (unitPart v y) : ℂˣ) : ℂ) ^ (-(ordv v x)) := by
  let π := unifLoc v
  let j := ordv v x
  let k := ordv v y
  let u := unitPart v x
  let u' := unitPart v y
  have hu : IsLocUnit v u := torusIndAux_torus_unitPart_isLocUnit v x
  have hu' : IsLocUnit v u' := torusIndAux_torus_unitPart_isLocUnit v y
  have hx : x = π ^ j * u := by
    simpa [π, j, u] using torusIndAux_torus_ordv_decomp v x
  have hy : y = π ^ k * u' := by
    simpa [π, k, u'] using torusIndAux_torus_ordv_decomp v y
  have hordx : ordv v (π ^ j * u) = j := by
    simpa [π] using torusIndAux_torus_ordv_uniformizer_mul_unit v j u hu
  have hordy : ordv v (π ^ k * u') = k := by
    simpa [π] using torusIndAux_torus_ordv_uniformizer_mul_unit v k u' hu'
  have hpartx : unitPart v (π ^ j * u) = u := by
    simpa [π] using torusIndAux_torus_unitPart_uniformizer_mul_unit v j u hu
  have hparty : unitPart v (π ^ k * u') = u' := by
    simpa [π] using torusIndAux_torus_unitPart_uniformizer_mul_unit v k u' hu'
  have hunit : torusIndAux_torusCVal D H v u u' = 1 := by
    change ((muThree D (H.hilb v u u') : ℂˣ) : ℂ) = 1
    rw [torusIndAux_torus_hilb_units_one H v hv u u' hu hu']
    simp [torusIndAux_torusCVal, torusIndAux_torus_muThree_one]
  rw [hx, hy, torusIndAux_torusCVal_mul_left, torusIndAux_torusCVal_mul_right, torusIndAux_torusCVal_mul_right]
  rw [torusIndAux_torusCVal_unifPowers D H v j k, torusIndAux_torusCVal_unifPow_unit D H v j u' hu' hv,
    torusIndAux_torusCVal_unit_unifPow D H v u hu k hv, hunit, hpartx, hparty, hordx, hordy]
  ring

theorem torusIndAux_torusRhoUnit_cube (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    torusIndAux_torusRhoUnit D H v u ^ 3 = 1 := by
  have hbase : (muThree D (H.hilb v (unifLoc v) u) : ℂˣ) ^ 3 = 1 :=
    (mem_rootsOfUnity 3 (muThree D (H.hilb v (unifLoc v) u) : ℂˣ)).mp
      (muThree D (H.hilb v (unifLoc v) u)).property
  dsimp [torusIndAux_torusRhoUnit]
  rw [inv_pow, hbase]
  simp

theorem torusIndAux_torusRhoUnit_sq_cube (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    (torusIndAux_torusRhoUnit D H v u ^ 2) ^ 3 = 1 := by
  calc
    (torusIndAux_torusRhoUnit D H v u ^ 2) ^ 3 =
        torusIndAux_torusRhoUnit D H v u ^ (2 * 3) := by rw [pow_mul]
    _ = torusIndAux_torusRhoUnit D H v u ^ (3 * 2) := by congr 1 <;> norm_num
    _ = (torusIndAux_torusRhoUnit D H v u ^ 3) ^ 2 := by rw [pow_mul]
    _ = 1 := by rw [torusIndAux_torusRhoUnit_cube]; simp

def torusIndAux_torusPhaseHom (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) : ZMod 3 →+ Additive ℂˣ :=
  ZMod.lift 3 ⟨{
    toFun := fun n => Additive.ofMul (ρ ^ n)
    map_zero' := by apply Additive.ext; simp
    map_add' := by intro m n; apply Additive.ext; simp [zpow_add]
  }, by
    apply Additive.ext
    simp [hρ]⟩

def torusIndAux_torusPhaseUnit (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) (k : ZMod 3) : ℂˣ :=
  (torusIndAux_torusPhaseHom ρ hρ k).toMul

theorem torusIndAux_torusPhaseUnit_add (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) (k l : ZMod 3) :
    torusIndAux_torusPhaseUnit ρ hρ (k + l) = torusIndAux_torusPhaseUnit ρ hρ k * torusIndAux_torusPhaseUnit ρ hρ l := by
  change (torusIndAux_torusPhaseHom ρ hρ (k + l)).toMul = _
  rw [(torusIndAux_torusPhaseHom ρ hρ).map_add]
  rfl

theorem torusIndAux_torusPhaseUnit_intCast (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) (j : ℤ) :
    torusIndAux_torusPhaseUnit ρ hρ (j : ZMod 3) = ρ ^ j := by
  simp [torusIndAux_torusPhaseUnit, torusIndAux_torusPhaseHom, ZMod.lift_coe]

theorem torusIndAux_torusPhaseUnit_val (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) (k : ZMod 3) :
    torusIndAux_torusPhaseUnit ρ hρ k = ρ ^ (k.val : ℤ) := by
  calc
    torusIndAux_torusPhaseUnit ρ hρ k = torusIndAux_torusPhaseUnit ρ hρ (k.val : ZMod 3) := by
      rw [ZMod.natCast_zmod_val]
    _ = torusIndAux_torusPhaseUnit ρ hρ ((k.val : ℤ) : ZMod 3) := by norm_cast
    _ = ρ ^ (k.val : ℤ) := torusIndAux_torusPhaseUnit_intCast ρ hρ _

theorem torusIndAux_torusPhaseUnit_mul_base (ρ σ : ℂˣ) (hρ : ρ ^ 3 = 1)
    (hσ : σ ^ 3 = 1) (k : ZMod 3) :
    torusIndAux_torusPhaseUnit (ρ * σ) (by rw [mul_pow, hρ, hσ]; simp) k =
      torusIndAux_torusPhaseUnit ρ hρ k * torusIndAux_torusPhaseUnit σ hσ k := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  simp [torusIndAux_torusPhaseUnit_intCast, mul_zpow]

theorem torusIndAux_torusPhaseUnit_shift (ρ : ℂˣ) (hρ : ρ ^ 3 = 1)
    (k : ZMod 3) (j : ℤ) :
    torusIndAux_torusPhaseUnit ρ hρ (k + (j : ZMod 3)) =
      torusIndAux_torusPhaseUnit ρ hρ k * ρ ^ j := by
  rw [torusIndAux_torusPhaseUnit_add, torusIndAux_torusPhaseUnit_intCast]

theorem torusIndAux_torus_sq_cube (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) : (ρ ^ 2) ^ 3 = 1 := by
  calc
    (ρ ^ 2) ^ 3 = ρ ^ (2 * 3) := by rw [pow_mul]
    _ = ρ ^ (3 * 2) := by congr 1 <;> norm_num
    _ = (ρ ^ 3) ^ 2 := by rw [pow_mul]
    _ = 1 := by rw [hρ]; simp

def torusIndAux_torusTameCoeffParam (ρ : ℂˣ) (hρ : ρ ^ 3 = 1) (j : ℤ)
    (k : ZMod 3) : ℂˣ :=
  ρ ^ j * torusIndAux_torusPhaseUnit (ρ ^ 2) (torusIndAux_torus_sq_cube ρ hρ) k

def torusIndAux_torusTameCoeffUnit (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) (k : ZMod 3) : ℂˣ :=
  let ρ := torusIndAux_torusRhoUnit D H v (unitPart v x)
  torusIndAux_torusTameCoeffParam ρ (torusIndAux_torusRhoUnit_cube D H v (unitPart v x)) (ordv v x) k

theorem torusIndAux_torusTameCoeffParam_mul (ρ σ : ℂˣ) (hρ : ρ ^ 3 = 1)
    (hσ : σ ^ 3 = 1) (j j' : ℤ) (k : ZMod 3) :
    torusIndAux_torusTameCoeffParam σ hσ j' k *
        torusIndAux_torusTameCoeffParam ρ hρ j (k + (j' : ZMod 3)) =
      (ρ ^ j' * σ ^ (-j)) *
        torusIndAux_torusTameCoeffParam (ρ * σ) (by rw [mul_pow, hρ, hσ]; simp) (j + j') k := by
  let hρ2 := torusIndAux_torus_sq_cube ρ hρ
  let hσ2 := torusIndAux_torus_sq_cube σ hσ
  let hρσ : (ρ * σ) ^ 3 = 1 := by rw [mul_pow, hρ, hσ]; simp
  let hρσ2 := torusIndAux_torus_sq_cube (ρ * σ) hρσ
  have hsquare (a : ℂˣ) (j : ℤ) : (a ^ 2) ^ j = a ^ (2 * j) := by
    calc
      (a ^ 2) ^ j = (a ^ (2 : ℤ)) ^ j := by simp
      _ = a ^ ((2 : ℤ) * j) := by rw [zpow_mul]
  have hshift : torusIndAux_torusPhaseUnit (ρ ^ 2) hρ2 (k + (j' : ZMod 3)) =
      torusIndAux_torusPhaseUnit (ρ ^ 2) hρ2 k * ρ ^ (2 * j') := by
    rw [torusIndAux_torusPhaseUnit_shift]
    rw [hsquare]
  have hphase : torusIndAux_torusPhaseUnit ((ρ * σ) ^ 2) hρσ2 k =
      torusIndAux_torusPhaseUnit (ρ ^ 2) hρ2 k * torusIndAux_torusPhaseUnit (σ ^ 2) hσ2 k := by
    convert torusIndAux_torusPhaseUnit_mul_base (ρ ^ 2) (σ ^ 2) hρ2 hσ2 k using 1 <;>
      simp [mul_pow]
  have hrho : ρ ^ (2 * j') = ρ ^ j' * ρ ^ j' := by
    calc
      ρ ^ (2 * j') = ρ ^ (j' + j') := by congr 1 <;> ring
      _ = ρ ^ j' * ρ ^ j' := by rw [zpow_add]
  have hrho' : ρ ^ (j' * 2) = ρ ^ j' * ρ ^ j' := by
    have he : j' * 2 = 2 * j' := by ring
    rw [he]
    exact hrho
  have hprod : (ρ * σ) ^ (j + j') =
      (ρ ^ j * ρ ^ j') * (σ ^ j * σ ^ j') := by
    rw [mul_zpow, zpow_add, zpow_add]
  simp only [torusIndAux_torusTameCoeffParam]
  rw [hshift, hphase, hprod]
  first | rw [hrho] | rw [hrho']
  have hσcancel : σ ^ (-j) * σ ^ j = 1 := by
    rw [← zpow_add]
    simp
  calc
    _ = (ρ ^ j * ρ ^ j' * ρ ^ j') *
        (σ ^ j' * torusIndAux_torusPhaseUnit (σ ^ 2) hσ2 k * torusIndAux_torusPhaseUnit (ρ ^ 2) hρ2 k) := by ac_rfl
    _ = ((ρ ^ j * ρ ^ j' * ρ ^ j') *
        (σ ^ j' * torusIndAux_torusPhaseUnit (σ ^ 2) hσ2 k * torusIndAux_torusPhaseUnit (ρ ^ 2) hρ2 k)) *
        (σ ^ (-j) * σ ^ j) := by rw [hσcancel]; simp
    _ = _ := by ac_rfl


end Torus

end ArtinPrimitiveRoots.A1.Theta
