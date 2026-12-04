import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart002

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem specResidueAux_c3_eisSeedDefect_invariant
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (s : ℂ) (τ : ℝ → ℝ)
    (hseed : IsSmoothX F (eisSeed F Γ σ τ s) ∧
      IsGammaInvariant F Γ (eisSeed F Γ σ τ s)) :
    IsGammaInvariant F Γ (eisSeedDefect F Γ σ τ s) := by
  intro γ hγ z
  have hLap : totalLap F (eisSeed F Γ σ τ s)
        ((γ : SL(2,𝓞 F)) • z) =
      totalLap F (eisSeed F Γ σ τ s) z := by
    unfold totalLap
    apply Finset.sum_congr rfl
    intro w hw
    exact specResidueAux_c3_partialLap_invariant Γ _ hseed.2 hseed.1 ⟨γ, hγ⟩ w z
  simp only [eisSeedDefect]
  rw [hLap, hseed.2 γ hγ z]



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
