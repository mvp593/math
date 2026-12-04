import ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicTorsionFixedFieldPart2A

set_option autoImplicit false
noncomputable section
namespace GlobalClassFieldTheory
namespace Reciprocity
open scoped IsMulCommutative
open KummerTheory
open ClassFormation

theorem rationalCyclotomicTorsionRestrictionEquiv_apply_mk
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv
        (QuotientGroup.mk σ) =
      AlgEquiv.restrictNormalHom
        rationalCyclotomicTorsionFixedField σ := by
  exact
    InfiniteGalois.normalAutEquivQuotient_apply
      rationalCyclotomicTorsionClosure σ

theorem rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv.symm
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      QuotientGroup.mk σ := by
  apply rationalCyclotomicTorsionRestrictionEquiv.symm_apply_eq.mpr
  exact (rationalCyclotomicTorsionRestrictionEquiv_apply_mk σ).symm

theorem rationalCyclotomicTorsionCoordinate_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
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
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  rw [rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal]
  exact
    torsionQuotientEquivOfZHatMulDecomposition_mk
      (rationalCyclotomicField ≃ₐ[ℚ] rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart σ

end Reciprocity
end GlobalClassFieldTheory
