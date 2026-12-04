import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallActualPart1
set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open NumberField
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart2
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
/-- The reciprocity equivalence from the actual small Hilbert Galois group
to the ordinary ideal class group of the original number field. -/
noncomputable def smallHilbertClassFieldGaloisEquivClassGroup :
    Gal((smallHilbertClassField K) /
        (smallHilbertClassFieldBase K)) ≃*
      ClassGroup (𝓞 K) :=
  (smallHilbertClassFieldReciprocityData (K := K)).1

end GlobalClassFields
end GlobalClassFieldTheory
