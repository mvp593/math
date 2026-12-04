import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigActualPart1

set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance bigHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart2
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- The reciprocity equivalence from the actual big Hilbert Galois group
 to the narrow class group of the original number field. -/
noncomputable def bigHilbertClassFieldGaloisEquivNarrowClassGroup :
    Gal((bigHilbertClassField K) /
        (bigHilbertClassFieldBase K)) ≃*
      RayClass.NarrowClassGroup K :=
  (bigHilbertClassFieldReciprocityData (K := K)).1

end GlobalClassFields
end GlobalClassFieldTheory
