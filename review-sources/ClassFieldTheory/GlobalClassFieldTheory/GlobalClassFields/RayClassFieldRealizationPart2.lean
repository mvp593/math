import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassFieldRealizationPart1

set_option autoImplicit false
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

/-- Divisibility of moduli gives literal inclusion of the corresponding
intrinsic ray class fields inside the fixed separable closure. -/
theorem rayClassFieldSubfield_mono
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    rayClassFieldSubfield K m ≤ rayClassFieldSubfield K n := by
  let f : rayClassField K m →ₐ[K] rayClassField K n :=
    Classical.choice
      (rayClassField_nonempty_algHom_of_le (K := K) hmn)
  calc
    rayClassFieldSubfield K m =
        ((rayClassFieldEmbedding K n).comp f).fieldRange :=
      rayClassFieldSubfield_eq_fieldRange
        (K := K) m ((rayClassFieldEmbedding K n).comp f)
    _ ≤ (rayClassFieldEmbedding K n).fieldRange := by
      intro x hx
      rcases AlgHom.mem_fieldRange.mp hx with ⟨y, rfl⟩
      exact AlgHom.mem_fieldRange.mpr ⟨f y, rfl⟩
    _ = rayClassFieldSubfield K n := rfl

/-- A finite abelian extension embeds in the selected ray class field
of modulus `m` exactly when `m` is a defining modulus for its genuine
idèle-class norm subgroup. -/
theorem
    nonempty_algHom_to_rayClassField_iff_isDefiningModulus
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty (L →ₐ[K] rayClassField K m) ↔
      IsDefiningModulus
        ((_root_.ideleClassNorm K L).range) m := by
  change
    Nonempty (L →ₐ[K] rayClassField K m) ↔
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range
  rw [
    nonempty_algHom_iff_ideleClassNorm_range_le,
    rayClassField_ideleClassNorm_range_over_original]

/-- Actual containment in a narrow ray class field is equivalent to
divisibility by the exact narrow finite conductor. -/
theorem
    nonempty_algHom_to_rayClassField_narrowOfFinite_iff_narrowFiniteConductor_le
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (n : RayClass.FiniteModulus K) :
    Nonempty
        (L →ₐ[K]
          rayClassField K (RayClass.Modulus.narrowOfFinite n)) ↔
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) ≤ n := by
  rw [nonempty_algHom_to_rayClassField_iff_isDefiningModulus]
  constructor
  · intro hm
    simpa only [ideleClassNormNarrowFiniteConductor,
      RayClass.Modulus.finitePart_narrowOfFinite] using
      (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).narrowFiniteConductor_le hm
  · intro hn
    exact
      isDefiningModulus_mono
        ((_root_.ideleClassNorm K L).range)
        (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
          (K := K) (L := L))
        ⟨hn, Finset.subset_univ _⟩

/-- The ray class field of the exact narrow finite conductor genuinely
contains the given finite abelian extension. -/
theorem
    finiteAbelianExtension_nonempty_algHom_to_conductorRayClassField
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    Nonempty
      (L →ₐ[K]
        rayClassField K
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) :=
  (nonempty_algHom_to_rayClassField_iff_isDefiningModulus
    (K := K) L
    (RayClass.Modulus.narrowOfFinite
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)))).2
    (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
      (K := K) (L := L))

/-- Every finite abelian extension is genuinely contained in a ray
class field over the original base. -/
theorem finiteAbelianExtension_exists_rayClassFieldEmbedding
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    ∃ m : RayClass.Modulus K,
      Nonempty (L →ₐ[K] rayClassField K m) :=
  ⟨RayClass.Modulus.narrowOfFinite
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)),
    finiteAbelianExtension_nonempty_algHom_to_conductorRayClassField
      (K := K) L⟩

/-- The exact narrow finite conductor is the greatest common divisor
of the finite parts of the moduli of the actual ray class fields
containing a finite abelian extension. -/
theorem
    ideleClassNorm_narrowFiniteConductor_is_gcd_of_rayClassField_embeddings
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    (∀ m : RayClass.Modulus K,
        Nonempty (L →ₐ[K] rayClassField K m) →
          ideleClassNormNarrowFiniteConductor
              (K := K) (L := L) ≤ m.finitePart) ∧
      (∀ d : RayClass.FiniteModulus K,
        (∀ m : RayClass.Modulus K,
          Nonempty (L →ₐ[K] rayClassField K m) →
            d ≤ m.finitePart) →
          d ≤ ideleClassNormNarrowFiniteConductor
            (K := K) (L := L)) := by
  have hgcd :=
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_is_gcd
  constructor
  · intro m hm
    simpa only [ideleClassNormNarrowFiniteConductor] using
      hgcd.1 m
        ((nonempty_algHom_to_rayClassField_iff_isDefiningModulus
          (K := K) L m).1 hm)
  · intro d hd
    simpa only [ideleClassNormNarrowFiniteConductor] using
      hgcd.2 d (fun m hm =>
        hd m
          ((nonempty_algHom_to_rayClassField_iff_isDefiningModulus
            (K := K) L m).2 hm))

/-- Global reciprocity for the selected ray class field as a
homeomorphic multiplicative equivalence

`Gal(K^m / K) ≃ₜ* C_K / C_K^m`.

The topology is the genuine finite Krull topology on the Galois group
and the native quotient topology on the ray class group. -/
noncomputable def
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
    (m : RayClass.Modulus K) :
    Gal((rayClassField K m) / K) ≃ₜ*
      RayClass.RayClassGroup m := by
  letI : DiscreteTopology (RayClass.RayClassGroup m) :=
    QuotientGroup.discreteTopology
      (RayClass.isOpen_congruenceSubgroup m)
  exact
    { closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) (RayClass.Modulus.congruenceSubgroup m)
        (RayClass.isClosed_congruenceSubgroup m) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The underlying map of topological ray-class reciprocity is the
general closed-finite-index reciprocity equivalence. -/
@[simp]
theorem
    rayClassFieldGaloisContinuousMulEquivRayClassGroup_apply
    (m : RayClass.Modulus K)
    (σ : Gal((rayClassField K m) / K)) :
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m σ =
      closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) (RayClass.Modulus.congruenceSubgroup m)
        (RayClass.isClosed_congruenceSubgroup m) σ := by
  rfl

/-- On an idèle-class representative, topological ray-class
reciprocity sends its genuine global norm-residue symbol to its ray
class modulo `C_K^m`. -/
@[simp]
theorem
    rayClassFieldGaloisContinuousMulEquivRayClassGroup_globalNormResidue
    (m : RayClass.Modulus K)
    (c : IdeleClassGroup K) :
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m
        (Reciprocity.globalNormResidueMonoidHom
          K (rayClassField K m) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup m) c := by
  rw [rayClassFieldGaloisContinuousMulEquivRayClassGroup_apply]
  simpa only [rayClassField] using
    (closedFiniteIndexClassFieldGaloisEquivNormQuotient_globalNormResidue
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m) c)

/-- The degree of the selected ray class field is the order of the ray
class group. -/
theorem rayClassField_finrank_eq_rayClassGroup_card
    (m : RayClass.Modulus K) :
    Module.finrank K (rayClassField K m) =
      Nat.card (RayClass.RayClassGroup m) := by
  calc
    Module.finrank K (rayClassField K m) =
        (RayClass.Modulus.congruenceSubgroup m).index :=
      by
        simpa only [rayClassField] using
          (closedFiniteIndexClassField_finrank_eq_index
            (K := K) (RayClass.Modulus.congruenceSubgroup m)
            (RayClass.isClosed_congruenceSubgroup m))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            RayClass.Modulus.congruenceSubgroup m) :=
      Subgroup.index_eq_card
        (RayClass.Modulus.congruenceSubgroup m)
    _ =
        Nat.card (RayClass.RayClassGroup m) :=
      rfl

/-- Global reciprocity identifies the genuine Galois group of the
selected ray class field with the ray class group `C_K / C_K^m`. -/
noncomputable abbrev rayClassFieldGaloisEquivRayClassGroup
    (m : RayClass.Modulus K) :
    Gal((rayClassField K m) / K) ≃*
      RayClass.RayClassGroup m :=
  closedFiniteIndexClassFieldGaloisEquivNormQuotient
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

end GlobalClassFields
end GlobalClassFieldTheory
