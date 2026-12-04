import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Theta.CoverLocalPart
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import ArtinPrimitiveRoots.Vendor.TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import ArtinPrimitiveRoots.Vendor.TauCeti.NumberTheory.LocalField.UnitFiltration.Pow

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

/-- The fixed uniformizer of `K_v` (image of the global `unif v`). -/
def unifLoc (v : FinPlace F) : (v.adicCompletion F)ˣ := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))

/-- Local units `O_v^×` as a predicate on `K_v^×`. -/
def IsLocUnit (v : FinPlace F) (u : (v.adicCompletion F)ˣ) : Prop :=
  (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F ∧
    ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F

/-- Commutator pairing of the covering torus: `[a(x), a(y)] = z(⟨x,y⟩)`. -/
def torusPairing (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) : rootsOfUnity 3 ℂ :=
  muThree D (H.hilb v x y) * (muThree D (H.hilb v y x))⁻¹

theorem torusIndAux_muThree_pow_three_eq_one (D : FieldData F) (ζ : rootsOfUnity 6 F) :
    muThree D (ζ ^ 3) = 1 := by
  have h6 : (ζ : Fˣ) ^ 6 = 1 := (mem_rootsOfUnity 6 (ζ : Fˣ)).mp ζ.2
  apply rootsOfUnity.coe_injective
  change D.σ0 (((((ζ ^ 3) ^ 2 : rootsOfUnity 6 F) : Fˣ) : F)) = 1
  have hz : (((ζ ^ 3) ^ 2 : rootsOfUnity 6 F) : Fˣ) = 1 := by
    change ((ζ : Fˣ) ^ 3) ^ 2 = 1
    calc
      ((ζ : Fˣ) ^ 3) ^ 2 = (ζ : Fˣ) ^ (3 * 2) := by rw [pow_mul]
      _ = (ζ : Fˣ) ^ 6 := by norm_num
      _ = 1 := h6
  rw [hz]
  simp

/-- **tor:pairing**: the commutator formula. -/
theorem torus_commutator (L : FinLocalCover D H v) (x y : (v.adicCompletion F)ˣ) :
    L.a x * L.a y * (L.a x)⁻¹ * (L.a y)⁻¹ = L.z (torusPairing D H v x y) := by
  let cxy := muThree D (H.hilb v x y)
  let cyx := muThree D (H.hilb v y x)
  have hc : L.z cxy * (L.z cyx)⁻¹ = L.z (cxy * cyx⁻¹) := by
    simp [cxy, cyx]
  have hswap : L.a x * L.a y = L.z (cxy * cyx⁻¹) * (L.a y * L.a x) := by
    calc
      L.a x * L.a y = L.z cxy * L.a (x * y) := L.a_mul x y
      _ = (L.z cxy * (L.z cyx)⁻¹) * (L.z cyx * L.a (x * y)) := by group
      _ = (L.z cxy * (L.z cyx)⁻¹) * (L.z cyx * L.a (y * x)) := by rw [mul_comm x y]
      _ = L.z (cxy * cyx⁻¹) * (L.a y * L.a x) := by
        rw [hc, L.a_mul y x]
  calc
    L.a x * L.a y * (L.a x)⁻¹ * (L.a y)⁻¹ =
        (L.z (cxy * cyx⁻¹) * (L.a y * L.a x)) * (L.a x)⁻¹ * (L.a y)⁻¹ := by rw [hswap]
    _ = L.z (cxy * cyx⁻¹) := by group
    _ = L.z (torusPairing D H v x y) := by rfl


end Torus

end ArtinPrimitiveRoots.A1.Theta
