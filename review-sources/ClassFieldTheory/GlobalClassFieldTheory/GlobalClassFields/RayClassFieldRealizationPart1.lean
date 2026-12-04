/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquiv
import ClassFieldTheory.AlgebraicNumberTheory.Galois.NormalFieldRange
import ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorLattice
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldContainment
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Degree
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.QuotientTransport
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Construction
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationValue
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationCore
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Evaluation
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Construction
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Evaluation
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.GlobalNormResidue
import ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.TopologicalGlobalNormResidue

set_option autoImplicit false

/-!
# Actual ray class fields

For a modulus `m` of a number field `K`, its ray congruence subgroup
`C_K^m` is closed and has finite index.  The finite-index class-field
construction therefore selects an actual finite abelian extension whose
determinant-norm range is exactly `C_K^m`.

The construction first occurs over the canonical fixed-field copy of `K`
inside the rational separable closure.  We then install the canonical
scalar structure from the original field, identify the norm range over
that original field, and obtain the genuine reciprocity equivalence

`Gal(K^m / K) ≃ C_K / C_K^m`.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open NumberField
open Reciprocity
open CyclicCohomology

variable {K : Type} [Field K] [NumberField K]

/-- The concrete finite Galois norm neighbourhood used to select the
ray class field attached to `m`. -/
noncomputable abbrev rayClassFieldNormAmbient
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The compatible abstract base subgroup used by the selected ray
class-field realization. -/
noncomputable abbrev rayClassFieldBaseSubgroup
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The finite abelian subextension selected by the ray congruence
subgroup `C_K^m`. -/
noncomputable abbrev rayClassFieldSubextension
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    FiniteAbelianSubextension
      (rayClassFieldBaseSubgroup K m) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical fixed-field copy of the original number field in the
selected ray class-field realization. -/
noncomputable abbrev rayClassFieldBase
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- A chosen finite ray-class-field realization attached to `m`, selected
inside the rational separable closure.  Its intrinsic realization in the
fixed separable closure of `K` is `rayClassFieldSubfield`. -/
noncomputable abbrev rayClassField
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassField
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical equivalence from `K` to the fixed-field base of its
selected ray class field. -/
noncomputable abbrev rayClassFieldBaseEquiv
    (m : RayClass.Modulus K) :
    K ≃ₐ[ℚ] rayClassFieldBase K m :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The ray congruence subgroup transported to the fixed-field base of
the selected realization. -/
def rayClassFieldTransportedCongruenceSubgroup
    (m : RayClass.Modulus K) :
    Subgroup
      (IdeleClassGroup (rayClassFieldBase K m)) :=
  (RayClass.Modulus.congruenceSubgroup m).map
    (ideleClassCongr
      (rayClassFieldBaseEquiv (K := K) m)).toMonoidHom

/-- The determinant-norm range over the fixed-field base of the
selected ray class field is the transported ray congruence subgroup. -/
theorem rayClassField_ideleClassNorm_range
    (m : RayClass.Modulus K) :
    (_root_.ideleClassNorm
      (rayClassFieldBase K m)
      (rayClassField K m)).range =
      rayClassFieldTransportedCongruenceSubgroup
        (K := K) m := by
  simpa only [rayClassFieldTransportedCongruenceSubgroup,
    rayClassFieldBaseEquiv, rayClassField, rayClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m))

/-- The fixed-field base of the selected ray class field, regarded as
an algebra over the original number field. -/
noncomputable abbrev rayClassFieldBaseAlgebraOverOriginal
    (m : RayClass.Modulus K) :
    Algebra K (rayClassFieldBase K m) :=
  closedFiniteIndexClassFieldBaseAlgebraOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical fixed-field identification as an equivalence over
the original number field. -/
noncomputable abbrev rayClassFieldBaseEquivOverOriginal
    (m : RayClass.Modulus K) :
    K ≃ₐ[K] rayClassFieldBase K m :=
  closedFiniteIndexClassFieldBaseEquivOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The selected ray class field as an algebra over the original
number field. -/
noncomputable abbrev rayClassFieldAlgebraOverOriginal
    (m : RayClass.Modulus K) :
    Algebra K (rayClassField K m) :=
  closedFiniteIndexClassFieldAlgebraOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The scalar map into the ray class field is the canonical base
equivalence followed by fixed-field inclusion. -/
@[simp]
theorem rayClassField_algebraMap_original
    (m : RayClass.Modulus K) (x : K) :
    algebraMap K (rayClassField K m) x =
      algebraMap
        (rayClassFieldBase K m)
        (rayClassField K m)
        (rayClassFieldBaseEquiv (K := K) m x) := by
  simpa only [rayClassField, rayClassFieldBase,
    rayClassFieldBaseEquiv] using
    (closedFiniteIndexClassField_algebraMap_original
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m) x)

/-- A chosen embedding of the finite ray-class-field realization into the
fixed separable closure of its original base field. -/
noncomputable def rayClassFieldEmbedding
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    rayClassField K m →ₐ[K] SeparableClosure K :=
  IsSepClosed.lift

/-- The intrinsic ray class field as an intermediate field of the fixed
separable closure of `K`. -/
noncomputable def rayClassFieldSubfield
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    IntermediateField K (SeparableClosure K) :=
  (rayClassFieldEmbedding K m).fieldRange

/-- Every embedding of the chosen finite ray-class-field realization into
the fixed separable closure has the intrinsic ray-class-field range. -/
theorem rayClassFieldSubfield_eq_fieldRange
    (m : RayClass.Modulus K)
    (f : rayClassField K m →ₐ[K] SeparableClosure K) :
    rayClassFieldSubfield K m = f.fieldRange :=
  AlgHom.fieldRange_eq_of_normal
    (rayClassFieldEmbedding K m) f

/-- Over the original number field, the determinant-norm range of the
selected ray class field is exactly `C_K^m`. -/
theorem rayClassField_ideleClassNorm_range_over_original
    (m : RayClass.Modulus K) :
    (_root_.ideleClassNorm K (rayClassField K m)).range =
      RayClass.Modulus.congruenceSubgroup m := by
  simpa only [rayClassField] using
    (closedFiniteIndexClassField_ideleClassNorm_range
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m))

/-- A finite abelian extension is isomorphic over `K` to the selected
ray class field of modulus `m` exactly when its genuine idèle-class
norm range is `C_K^m`.  This is the actual-field uniqueness statement
for ray class fields. -/
theorem
    nonempty_algEquiv_rayClassField_iff_ideleClassNorm_range_eq
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty (L ≃ₐ[K] rayClassField K m) ↔
      (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup m := by
  rw [
    nonempty_algEquiv_iff_ideleClassNorm_range_eq,
    rayClassField_ideleClassNorm_range_over_original]

/-- Increasing the modulus decreases the actual determinant-norm
range of the selected ray class field.  This is the norm-subgroup
form of the contravariant inclusion of ray class fields. -/
theorem rayClassField_ideleClassNorm_range_antitone
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    (_root_.ideleClassNorm K (rayClassField K n)).range ≤
      (_root_.ideleClassNorm K (rayClassField K m)).range := by
  calc
    (_root_.ideleClassNorm K (rayClassField K n)).range =
        RayClass.Modulus.congruenceSubgroup n :=
      rayClassField_ideleClassNorm_range_over_original
        (K := K) n
    _ ≤ RayClass.Modulus.congruenceSubgroup m :=
      rayClassCongruenceSubgroup_antitone
        (K := K) hmn
    _ = (_root_.ideleClassNorm K (rayClassField K m)).range :=
      (rayClassField_ideleClassNorm_range_over_original
        (K := K) m).symm

/-- Divisibility of moduli produces an embedding between the selected
ray-class-field types over the original number field.  Literal containment
inside the fixed separable closure is instead stated by
`rayClassFieldSubfield_mono`. -/
theorem rayClassField_nonempty_algHom_of_le
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    Nonempty
      (rayClassField K m →ₐ[K]
        rayClassField K n) :=
  finiteAbelianExtension_nonempty_algHom_of_normRange_le
    (K := K)
    (rayClassField K m)
    (rayClassField K n)
    (rayClassField_ideleClassNorm_range_antitone
      (K := K) hmn)

end GlobalClassFields
end GlobalClassFieldTheory
