/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.Transport
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldNaturality

set_option autoImplicit false
open scoped Classical IsMulCommutative NumberField
noncomputable section
namespace GlobalClassFieldTheory
namespace GlobalClassFields
open NumberField
open Reciprocity
variable {K : Type} [Field K] [NumberField K]
local instance smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativePart1
    {F : Type} [Field F] [NumberField F] : IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
/-- The actual norm range of the selected small Hilbert class field is
the intrinsic small-Hilbert norm subgroup of its actual base field. -/
theorem smallHilbertClassField_ideleClassNorm_range_eq_intrinsic :
    (_root_.ideleClassNorm
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range =
      smallHilbertClassFieldNormSubgroup
        (K := smallHilbertClassFieldBase K) := by
  rw [smallHilbertClassField_ideleClassNorm_range]
  exact
    smallHilbertClassFieldNormSubgroup_map_ideleClassCongr
      (smallHilbertClassFieldBaseEquiv (K := K))

/-- Global reciprocity identifies the genuine Galois group of the
selected small Hilbert class field with the ordinary ideal class group
of the original number field. -/
noncomputable def smallHilbertClassFieldReciprocityData :
    {e : Gal((smallHilbertClassField K) /
          (smallHilbertClassFieldBase K)) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup (smallHilbertClassFieldBase K),
        e (globalNormResidueMonoidHom
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K) c) =
          smallHilbertClassGroupCongr
            (smallHilbertClassFieldBaseEquiv (K := K)).symm
            (smallHilbertClassFieldQuotientEquivClassGroup
              (K := smallHilbertClassFieldBase K)
              (QuotientGroup.mk'
                (smallHilbertClassFieldNormSubgroup
                  (K := smallHilbertClassFieldBase K)) c))} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (smallHilbertClassFieldNormSubgroup
      (K := smallHilbertClassFieldBase K))
    (smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
      (K := K))
    ((smallHilbertClassFieldQuotientEquivClassGroup
        (K := smallHilbertClassFieldBase K)).trans
      (smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

end GlobalClassFields
end GlobalClassFieldTheory
