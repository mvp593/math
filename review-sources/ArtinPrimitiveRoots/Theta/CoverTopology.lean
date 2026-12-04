import ArtinPrimitiveRoots.Theta.CoverLocalPart

set_option autoImplicit false

open NumberField IsDedekindDomain
open Filter Topology
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F} {A : AddCharData F}

/-- Archimedean central phases have already been absorbed into the common finite center
in this presentation, consistently with the existing `compC` and `q_eq` fields. -/
def LocalComponent (P : CoverPackage D S H A) : Place F → Type :=
  Sum.elim (fun v => (P.loc v).L) (fun _ => PGL2 ℂ)

instance localComponentTopology (P : CoverPackage D S H A) (p : Place F) :
    TopologicalSpace (LocalComponent P p) := by
  cases p with
  | inl v => exact (P.loc v).top
  | inr w => exact inferInstanceAs (TopologicalSpace (PGL2 ℂ))

/-- All components at S are unrestricted; exterior finite components use their actual
tame compact subgroups. -/
def referenceSubset (P : CoverPackage D S H A) : (p : Place F) → Set (LocalComponent P p)
  | .inl v => if hv : v ∉ S.Sf then ((P.tame v hv).Kmax : Set (P.loc v).L) else Set.univ
  | .inr _ => Set.univ

abbrev CanonicalRP (P : CoverPackage D S H A) :=
  RestrictedProduct (LocalComponent P) (referenceSubset P) cofinite

/-- This pins the topology, rather than merely naming a supplied group topology.
The algebraic component equivalence comes from `comp_ext`, `comp_restricted`, and
`comp_surj`; its homeomorphism property is the missing construction obligation. This is the
restricted-product topology correction from `sol-gate-theta2`. -/
def HasRestrictedProductTopology (P : CoverPackage D S H A) : Prop :=
  ∃ e : @Homeomorph P.RP (CanonicalRP P) P.rpTopology inferInstance,
    (∀ x v, e x (.inl v) = P.compF v x) ∧
    ∀ x w, e x (.inr w) = P.compC w x

/-- The component axioms identify the package's tuples with the canonical restricted product.
Continuity of this equivalence is a separate obligation of the global construction. -/
theorem coverPackage_components_equiv (P : CoverPackage D S H A) :
    ∃ e : P.RP ≃ CanonicalRP P,
      (∀ x v, e x (.inl v) = P.compF v x) ∧
      ∀ x w, e x (.inr w) = P.compC w x := by
  have he := TH_COVER.restrictedSum_componentEquiv S.Sf
    (fun v hv => ((P.tame v hv).Kmax : Set (P.loc v).L))
    (fun v x => P.compF v x) (fun w x => P.compC w x)
    P.comp_ext P.comp_restricted P.comp_surj
  have href :
      (TH_COVER.sumReference S.Sf (fun v hv => ((P.tame v hv).Kmax : Set (P.loc v).L)) :
        (p : Place F) → Set (LocalComponent P p)) = referenceSubset P := by
    funext p
    cases p with
    | inl v =>
      by_cases hv : v ∉ S.Sf <;>
        simp [TH_COVER.sumReference, referenceSubset, LocalComponent, hv]
    | inr w => rfl
  rw [href] at he
  exact he


end ArtinPrimitiveRoots.A1.Theta
