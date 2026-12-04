import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.DefsPrefix

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec


open scoped RellichChart

variable {F : Type} [Field F] [NumberField F]

/-- The supported H¹ linear map used by each component of a test chart. -/
abbrev RellichChartMap (Γ : Subgroup SL(2,𝓞 F)) (K : Set (RellichCoord F))
    (hK : IsCompact K) := testSubmodule F Γ →ₗ[ℝ] ↥(RellichEuclidean.h1On K hK.measurableSet)

def rellichChartMassRep {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (ψ : X F → ℝ) (part : ℂ → ℝ) (u : RellichChartMap Γ K hK) : Prop :=
  ∀ f, ∀ᵐ p ∂(volume : Measure (RellichCoord F)),
    RellichEuclidean.h1OnToL2 K hK.measurableSet (u f) p =
      part (rellichLocalized F ψ (f : X F → ℂ) p)

def rellichChartGradRep {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (ψ : X F → ℝ) (part : ℂ → ℝ) (u : RellichChartMap Γ K hK) : Prop :=
  ∀ f, ∀ᵐ p ∂(volume : Measure (RellichCoord F)),
    rellichChartGradient K hK.measurableSet (u f) p =
      RellichEuclidean.grad (fun q => part (rellichLocalized F ψ (f : X F → ℂ) q)) p

def rellichChartReI {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (u v : RellichChartMap Γ K hK) : Prop := ∀ f, u (Complex.I • f) = -v f

def rellichChartImI {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (u v : RellichChartMap Γ K hK) : Prop := ∀ f, v (Complex.I • f) = u f

end ArtinPrimitiveRoots.A1.Spec
