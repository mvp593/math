import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallActualPart2
set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open NumberField
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart3
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
/-- Under the small-Hilbert reciprocity equivalence, the actual global
norm-residue symbol of an idèle class is its ordinary ideal class,
transported back from the concrete base fixed field to the original
number field. -/
@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_globalNormResidue
    (c : IdeleClassGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K) c) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup
              (K := smallHilbertClassFieldBase K)) c)) := by
  exact (smallHilbertClassFieldReciprocityData (K := K)).2 c
end GlobalClassFields
end GlobalClassFieldTheory
