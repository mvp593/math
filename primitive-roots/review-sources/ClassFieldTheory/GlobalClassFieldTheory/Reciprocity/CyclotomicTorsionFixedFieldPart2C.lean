import ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicTorsionFixedFieldPart2B

set_option autoImplicit false
noncomputable section
namespace GlobalClassFieldTheory
namespace Reciprocity
open scoped IsMulCommutative
open KummerTheory
open ClassFormation

/-- Restriction of an actual automorphism of the full rational
cyclotomic field to the torsion fixed field is sent to the genuine
torsion-free coordinate of its cyclotomic character. -/
@[simp]
theorem
    rationalCyclotomicTorsionFixedFieldGalEquivZHat_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionFixedFieldGalEquivZHat
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  change
    torsionQuotientEquivOfZHatMulDecomposition
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField)
        CyclotomicFinitePart
        (rationalCyclotomicCharacterContinuousMulEquiv.trans
          zHatUnitsDecomposition)
        dense_torsion_cyclotomicFinitePart
        (rationalCyclotomicTorsionRestrictionEquiv.symm
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicTorsionFixedField σ)) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1
  exact rationalCyclotomicTorsionCoordinate_restrictNormal σ

end Reciprocity
end GlobalClassFieldTheory
