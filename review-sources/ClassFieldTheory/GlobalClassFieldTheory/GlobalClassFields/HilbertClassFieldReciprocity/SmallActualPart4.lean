import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallActualPart3
set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open NumberField
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart4
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- Representative form of small-Hilbert reciprocity: the global
norm-residue symbol of an actual idèle maps to its ordinary ideal
class, with only the canonical base-field transport remaining. -/
@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_idele
    (a : IdeleGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (smallHilbertClassFieldBase K)) a)) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (IdeleGroup.idealClass a) := by
  calc
    _ = smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm
          (smallHilbertClassFieldQuotientEquivClassGroup
            (K := smallHilbertClassFieldBase K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup
                (K := smallHilbertClassFieldBase K))
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup
                  (smallHilbertClassFieldBase K)) a))) :=
      (smallHilbertClassFieldReciprocityData (K := K)).2 _
    _ = _ :=
      congrArg
        (smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm)
        (smallHilbertClassFieldQuotientEquivClassGroup_mk
          (K := smallHilbertClassFieldBase K) a)

end GlobalClassFields
end GlobalClassFieldTheory
