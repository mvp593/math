import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigActualPart2

set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance bigHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart3
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroup_globalNormResidue
    (c : IdeleClassGroup (bigHilbertClassFieldBase K)) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroup (K := K)
        (globalNormResidueMonoidHom
          (bigHilbertClassFieldBase K) (bigHilbertClassField K) c) =
      bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := bigHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (bigHilbertClassFieldNormSubgroup
              (K := bigHilbertClassFieldBase K)) c)) := by
  exact (bigHilbertClassFieldReciprocityData (K := K)).2 c

end GlobalClassFields
end GlobalClassFieldTheory
