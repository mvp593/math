import ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicTorsionFixedFieldPart1

set_option autoImplicit false
noncomputable section
namespace GlobalClassFieldTheory
namespace Reciprocity
open scoped IsMulCommutative
open KummerTheory
open ClassFormation

/-- The Galois group of the actual torsion fixed field in
`ℚ(μ∞)` is the additive group of the profinite integers, written
multiplicatively. -/
noncomputable def rationalCyclotomicTorsionFixedFieldGalEquivZHat :
    (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
      rationalCyclotomicTorsionFixedField) ≃ₜ*
        Multiplicative ZHat := by
  exact rationalCyclotomicTorsionRestrictionEquiv.symm.trans <|
    torsionQuotientEquivOfZHatMulDecomposition
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart

end Reciprocity
end GlobalClassFieldTheory
