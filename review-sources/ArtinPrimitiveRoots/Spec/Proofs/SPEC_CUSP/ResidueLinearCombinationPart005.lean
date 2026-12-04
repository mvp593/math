import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart004

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

set_option genSizeOf false
set_option genInjectivity false

structure C3SpectralSetup (F : Type) [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (s₁ : ℝ) where
  siegel : SiegelData F Γ
  D : Set (X F)
  hD : IsFundamentalDomain Γ D (volX F)
  E : FAEnergySpace (L2Space F D) (GradientL2Space F D)
  context : EnergyContext F Γ D E
  gap : SpectralGapData E s₁
  lam : ℝ
  hLam : lam = placeCount F * (1 - 4 * s₁ ^ 2)
  hlam_nonneg : 0 ≤ lam
  N : Submodule ℂ E.V
  hN : N = (E.A (lam : ℂ)).toLinearMap.ker
  P : E.V →L[ℂ] E.V
  hP : P.range = N ∧ P.comp P = P ∧ IsSelfAdjoint P
  hPnorm : ∀ G₀ : L2Space F D,
    (‖E.M (P (E.M.adjoint G₀))‖ ^ 2 : ℂ) =
      (((lam + 1)⁻¹ : ℝ) : ℂ) *
        inner ℂ G₀ (E.M (P (E.M.adjoint G₀)))
  κ : ℝ
  hκ : κ = (lam + 1) / (8 * placeCount F * s₁)



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
