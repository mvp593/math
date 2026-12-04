import ArtinPrimitiveRoots.Theta.TorusIndPart8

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

def torusIndAux_torusTameSigma (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) :
    (ZMod 3 → ℂ) →ₗ[ℂ] (ZMod 3 → ℂ) :=
  (Pi.basisFun ℂ (ZMod 3)).constr ℂ fun k =>
    ((torusIndAux_torusTameCoeffUnit D H v x k : ℂˣ) : ℂ) •
      Pi.basisFun ℂ (ZMod 3) (k + (ordv v x : ZMod 3))

def torusIndAux_torusRhoRoot (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) : rootsOfUnity 3 ℂ :=
  (muThree D (H.hilb v (unifLoc v) u))⁻¹

def torusIndAux_torusTameParamSigma (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (j : ZMod 3) (ζ : rootsOfUnity 3 ℂ) :
    (ZMod 3 → ℂ) →ₗ[ℂ] (ZMod 3 → ℂ) :=
  let ρ : ℂˣ := ζ
  let hρ : ρ ^ 3 = 1 :=
    (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.property
  (Pi.basisFun ℂ (ZMod 3)).constr ℂ fun k =>
    ((torusIndAux_torusTameCoeffParam ρ hρ (j.val : ℤ) k : ℂˣ) : ℂ) •
      Pi.basisFun ℂ (ZMod 3) (k + j)

theorem torusIndAux_torusTameParamSigma_basis (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (j : ZMod 3) (ζ : rootsOfUnity 3 ℂ) (k : ZMod 3) :
    torusIndAux_torusTameParamSigma D H v j ζ (Pi.basisFun ℂ (ZMod 3) k) =
      ((torusIndAux_torusTameCoeffParam (ζ : ℂˣ)
          ((mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.property) (j.val : ℤ) k : ℂˣ) : ℂ) •
        Pi.basisFun ℂ (ZMod 3) (k + j) := by
  simp [torusIndAux_torusTameParamSigma]

theorem torusIndAux_torusTameSigma_basis (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (k : ZMod 3) :
    torusIndAux_torusTameSigma D H v x (Pi.basisFun ℂ (ZMod 3) k) =
      ((torusIndAux_torusTameCoeffUnit D H v x k : ℂˣ) : ℂ) •
        Pi.basisFun ℂ (ZMod 3) (k + (ordv v x : ZMod 3)) := by
  simp [torusIndAux_torusTameSigma]

theorem torusIndAux_torusTameSigma_eq_param (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    torusIndAux_torusTameSigma D H v x =
      torusIndAux_torusTameParamSigma D H v (ordv v x : ZMod 3) (torusIndAux_torusRhoRoot D H v (unitPart v x)) := by
  apply LinearMap.ext_on_range (Pi.basisFun ℂ (ZMod 3)).span_eq
  intro k
  rw [torusIndAux_torusTameSigma_basis, torusIndAux_torusTameParamSigma_basis]
  let ρ := torusIndAux_torusRhoUnit D H v (unitPart v x)
  have hρ : ρ ^ 3 = 1 := torusIndAux_torusRhoUnit_cube D H v (unitPart v x)
  have hρroot : (torusIndAux_torusRhoRoot D H v (unitPart v x) : ℂˣ) = ρ := by rfl
  have hpow : ρ ^ (ordv v x) = ρ ^ ((ordv v x : ZMod 3).val : ℤ) := by
    have hemod := zpow_eq_zpow_emod' (x := ρ) (ordv v x) hρ
    have hval : ((ordv v x : ZMod 3).val : ℤ) = ordv v x % 3 := by
      exact ZMod.val_intCast (ordv v x)
    calc
      ρ ^ (ordv v x) = ρ ^ (ordv v x % 3) := hemod
      _ = ρ ^ ((ordv v x : ZMod 3).val : ℤ) := by rw [← hval]
  have hcoeff : torusIndAux_torusTameCoeffUnit D H v x k =
      torusIndAux_torusTameCoeffParam ρ hρ (ordv v x) k := by
    dsimp [torusIndAux_torusTameCoeffUnit, torusIndAux_torusTameCoeffParam, ρ]
  have hcoeffRoot : torusIndAux_torusTameCoeffUnit D H v x k =
      torusIndAux_torusTameCoeffParam (torusIndAux_torusRhoRoot D H v (unitPart v x))
        ((mem_rootsOfUnity 3 (torusIndAux_torusRhoRoot D H v (unitPart v x) : ℂˣ)).mp
          (torusIndAux_torusRhoRoot D H v (unitPart v x)).property)
        ((ordv v x : ZMod 3).val : ℤ) k := by
    simpa [torusIndAux_torusTameCoeffParam, hρroot, hpow] using hcoeff
  have hval := congrArg (fun z : ℂˣ => (z : ℂ)) hcoeffRoot
  simpa [Units.val_mul] using hval

theorem torusIndAux_torusTameCoeff_act (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (j : ℤ) (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) (k : ZMod 3) :
    ((torusIndAux_torusTameCoeffParam (torusIndAux_torusRhoUnit D H v u)
        (torusIndAux_torusRhoUnit_cube D H v u) j k : ℂˣ) : ℂ) =
      localChi D v u ^ (2 * (j + 2 * (k.val : ℤ))) := by
  let ρ := torusIndAux_torusRhoUnit D H v u
  have hρval : ((ρ : ℂˣ) : ℂ) = localChi D v u ^ 2 :=
    torusIndAux_torusRhoUnit_val D H v hv u hu
  have hχne : localChi D v u ≠ 0 := torusIndAux_torus_localChi_nezero D v u hu
  let χu : ℂˣ := Units.mk0 (localChi D v u) hχne
  have hρχ : ρ = χu ^ 2 := by
    apply Units.ext
    simpa [χu, Units.val_pow_eq_pow_val] using hρval
  have hphase : torusIndAux_torusPhaseUnit (ρ ^ 2) (torusIndAux_torusRhoUnit_sq_cube D H v u) k =
      ρ ^ (2 * (k.val : ℤ)) := by
    rw [torusIndAux_torusPhaseUnit_val]
    calc
      (ρ ^ 2) ^ (k.val : ℤ) = (ρ ^ (2 : ℤ)) ^ (k.val : ℤ) := by simp
      _ = ρ ^ (2 * (k.val : ℤ)) := by rw [zpow_mul]
  have hcoeff : torusIndAux_torusTameCoeffParam ρ (torusIndAux_torusRhoUnit_cube D H v u) j k =
      χu ^ (2 * (j + 2 * (k.val : ℤ))) := by
    dsimp [torusIndAux_torusTameCoeffParam]
    rw [hphase]
    calc
      ρ ^ j * ρ ^ (2 * (k.val : ℤ)) = ρ ^ (j + 2 * (k.val : ℤ)) := by
        rw [← zpow_add]
      _ = χu ^ (2 * (j + 2 * (k.val : ℤ))) := by
        rw [hρχ]
        exact (zpow_mul χu 2 (j + 2 * (k.val : ℤ))).symm
  have hval := congrArg (fun z : ℂˣ => (z : ℂ)) hcoeff
  simpa [χu] using hval

theorem torusIndAux_torusPhaseUnit_one (k : ZMod 3) :
    torusIndAux_torusPhaseUnit (1 : ℂˣ) (by simp) k = 1 := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  simp [torusIndAux_torusPhaseUnit_intCast]

theorem torusIndAux_torusRhoUnit_pow_three (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    torusIndAux_torusRhoUnit D H v (u ^ 3) = torusIndAux_torusRhoUnit D H v u ^ 3 := by
  calc
    torusIndAux_torusRhoUnit D H v (u ^ 3) = torusIndAux_torusRhoUnit D H v (u ^ 2 * u) := by rw [pow_succ]
    _ = torusIndAux_torusRhoUnit D H v (u ^ 2) * torusIndAux_torusRhoUnit D H v u := torusIndAux_torusRhoUnit_mul D H v _ _
    _ = torusIndAux_torusRhoUnit D H v (u * u) * torusIndAux_torusRhoUnit D H v u := by rw [pow_two]
    _ = torusIndAux_torusRhoUnit D H v u * torusIndAux_torusRhoUnit D H v u * torusIndAux_torusRhoUnit D H v u := by
      rw [torusIndAux_torusRhoUnit_mul]
    _ = torusIndAux_torusRhoUnit D H v u ^ 3 := by simp [pow_succ, pow_two]

theorem torusIndAux_torusUnitPart_pow_three (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) :
    unitPart v (u ^ 3) = unitPart v u ^ 3 := by
  calc
    unitPart v (u ^ 3) = unitPart v (u ^ 2 * u) := by rw [pow_succ]
    _ = unitPart v (u ^ 2) * unitPart v u := torusIndAux_torus_unitPart_mul v _ _
    _ = unitPart v (u * u) * unitPart v u := by rw [pow_two]
    _ = unitPart v u * unitPart v u * unitPart v u := by
      rw [torusIndAux_torus_unitPart_mul v u u]
    _ = unitPart v u ^ 3 := by simp [pow_succ, pow_two]

theorem torusIndAux_torusTameSigma_one (D : FieldData F) (H : HilbertData F) (v : FinPlace F) :
    torusIndAux_torusTameSigma D H v 1 = LinearMap.id := by
  apply LinearMap.ext_on_range (Pi.basisFun ℂ (ZMod 3)).span_eq
  intro k
  rw [torusIndAux_torusTameSigma_basis]
  simp [torusIndAux_torusTameCoeffUnit, torusIndAux_torusTameCoeffParam, torusIndAux_torusRhoUnit_one,
    torusIndAux_torusPhaseUnit_one, torusIndAux_torus_ordv_one, torusIndAux_torus_unitPart_one]

theorem torusIndAux_torusTameSigma_cube (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (t : (v.adicCompletion F)ˣ) : torusIndAux_torusTameSigma D H v (t ^ 3) = LinearMap.id := by
  apply LinearMap.ext_on_range (Pi.basisFun ℂ (ZMod 3)).span_eq
  intro k
  rw [torusIndAux_torusTameSigma_basis]
  have hρ : torusIndAux_torusRhoUnit D H v (unitPart v (t ^ 3)) = 1 := by
    rw [torusIndAux_torusUnitPart_pow_three, torusIndAux_torusRhoUnit_pow_three, torusIndAux_torusRhoUnit_cube]
  have hj : ordv v (t ^ 3) = 3 * ordv v t := by
    simpa using torusIndAux_torus_ordv_zpow v t 3
  have h3 : (3 : ZMod 3) = 0 := by exact ZMod.natCast_self 3
  have hshift : (3 : ZMod 3) * (ordv v t : ZMod 3) = 0 := by
    rw [h3]
    simp
  simp [torusIndAux_torusTameCoeffUnit, torusIndAux_torusTameCoeffParam, hρ, hj, hshift, torusIndAux_torusPhaseUnit_one]

def torusIndAux_torusCUnit (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) : ℂˣ :=
  (muThree D (H.hilb v x y) : ℂˣ)

theorem torusIndAux_torusCUnit_tame_formula (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x y : (v.adicCompletion F)ˣ) :
    torusIndAux_torusCUnit D H v x y =
      torusIndAux_torusRhoUnit D H v (unitPart v x) ^ (ordv v y) *
        torusIndAux_torusRhoUnit D H v (unitPart v y) ^ (-(ordv v x)) := by
  apply Units.ext
  simpa [torusIndAux_torusCUnit, torusIndAux_torusCVal] using torusIndAux_torus_tame_pair_formula D H v hv x y

theorem torusIndAux_torusTameCoeffUnit_mul (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x y : (v.adicCompletion F)ˣ) (k : ZMod 3) :
    torusIndAux_torusTameCoeffUnit D H v y k *
        torusIndAux_torusTameCoeffUnit D H v x (k + (ordv v y : ZMod 3)) =
      torusIndAux_torusCUnit D H v x y * torusIndAux_torusTameCoeffUnit D H v (x * y) k := by
  let u := unitPart v x
  let u' := unitPart v y
  let ρ := torusIndAux_torusRhoUnit D H v u
  let σ := torusIndAux_torusRhoUnit D H v u'
  have hu : IsLocUnit v u := torusIndAux_torus_unitPart_isLocUnit v x
  have hu' : IsLocUnit v u' := torusIndAux_torus_unitPart_isLocUnit v y
  have hρ : ρ ^ 3 = 1 := torusIndAux_torusRhoUnit_cube D H v u
  have hσ : σ ^ 3 = 1 := torusIndAux_torusRhoUnit_cube D H v u'
  have hord : ordv v (x * y) = ordv v x + ordv v y := torusIndAux_torus_ordv_mul v x y
  have hpart : unitPart v (x * y) = u * u' := by
    dsimp [u, u']
    exact torusIndAux_torus_unitPart_mul v x y
  have hrho : torusIndAux_torusRhoUnit D H v (u * u') = ρ * σ := by
    dsimp [ρ, σ]
    exact torusIndAux_torusRhoUnit_mul D H v u u'
  have hcoeff := torusIndAux_torusTameCoeffParam_mul ρ σ hρ hσ (ordv v x) (ordv v y) k
  have hcentral := torusIndAux_torusCUnit_tame_formula D H v hv x y
  have hraw : torusIndAux_torusTameCoeffUnit D H v y k *
      torusIndAux_torusTameCoeffUnit D H v x (k + (ordv v y : ZMod 3)) =
        (ρ ^ (ordv v y) * σ ^ (-(ordv v x))) *
          torusIndAux_torusTameCoeffUnit D H v (x * y) k := by
    simpa [torusIndAux_torusTameCoeffUnit, torusIndAux_torusTameCoeffParam, u, u', ρ, σ, hpart, hord, hrho] using hcoeff
  calc
    _ = (ρ ^ (ordv v y) * σ ^ (-(ordv v x))) *
        torusIndAux_torusTameCoeffUnit D H v (x * y) k := hraw
    _ = _ := by rw [← hcentral]

theorem torusIndAux_torusTameSigma_mul (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x y : (v.adicCompletion F)ˣ) :
    (torusIndAux_torusTameSigma D H v x).comp (torusIndAux_torusTameSigma D H v y) =
      ((torusIndAux_torusCUnit D H v x y : ℂˣ) : ℂ) • torusIndAux_torusTameSigma D H v (x * y) := by
  apply LinearMap.ext_on_range (Pi.basisFun ℂ (ZMod 3)).span_eq
  intro k
  have hindex : k + (ordv v y : ZMod 3) + (ordv v x : ZMod 3) =
      k + (ordv v (x * y) : ZMod 3) := by
    simp [torusIndAux_torus_ordv_mul, add_comm, add_left_comm, add_assoc]
  have hcoeff := congrArg (fun c : ℂˣ => (c : ℂ))
    (torusIndAux_torusTameCoeffUnit_mul D H v hv x y k)
  have hcoeff' := hcoeff
  simp only [Units.val_mul] at hcoeff'
  calc
    (torusIndAux_torusTameSigma D H v x).comp (torusIndAux_torusTameSigma D H v y)
        (Pi.basisFun ℂ (ZMod 3) k) =
        torusIndAux_torusTameSigma D H v x
          (((torusIndAux_torusTameCoeffUnit D H v y k : ℂˣ) : ℂ) •
            Pi.basisFun ℂ (ZMod 3) (k + (ordv v y : ZMod 3))) := by
              rw [LinearMap.comp_apply, torusIndAux_torusTameSigma_basis]
    _ = ((torusIndAux_torusTameCoeffUnit D H v y k : ℂˣ) : ℂ) •
          torusIndAux_torusTameSigma D H v x (Pi.basisFun ℂ (ZMod 3)
            (k + (ordv v y : ZMod 3))) := by rw [map_smul]
    _ = ((torusIndAux_torusTameCoeffUnit D H v y k : ℂˣ) : ℂ) •
          (((torusIndAux_torusTameCoeffUnit D H v x (k + (ordv v y : ZMod 3)) : ℂˣ) : ℂ) •
            Pi.basisFun ℂ (ZMod 3)
              (k + (ordv v y : ZMod 3) + (ordv v x : ZMod 3))) := by
                rw [torusIndAux_torusTameSigma_basis]
    _ = (((torusIndAux_torusTameCoeffUnit D H v y k : ℂˣ) : ℂ) *
          ((torusIndAux_torusTameCoeffUnit D H v x (k + (ordv v y : ZMod 3)) : ℂˣ) : ℂ)) •
            Pi.basisFun ℂ (ZMod 3)
              (k + (ordv v y : ZMod 3) + (ordv v x : ZMod 3)) := by rw [smul_smul]
    _ = (((torusIndAux_torusCUnit D H v x y : ℂˣ) : ℂ) *
          ((torusIndAux_torusTameCoeffUnit D H v (x * y) k : ℂˣ) : ℂ)) •
            Pi.basisFun ℂ (ZMod 3) (k + (ordv v (x * y) : ZMod 3)) := by
          rw [hcoeff', hindex]
    _ = ((torusIndAux_torusCUnit D H v x y : ℂˣ) : ℂ) •
          torusIndAux_torusTameSigma D H v (x * y) (Pi.basisFun ℂ (ZMod 3) k) := by
          rw [torusIndAux_torusTameSigma_basis, smul_smul]


end Torus

end ArtinPrimitiveRoots.A1.Theta
