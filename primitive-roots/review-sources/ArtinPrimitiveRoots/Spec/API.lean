import ArtinPrimitiveRoots.Spec.APICore
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombination

/-! Consumer API nodes C2--C3. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

/-- C3 `spec:cuspidal` — P-SPEC.md:250, 435–440. A finite linear combination of continued
Eisenstein residues with every cusp constant term zero vanishes identically. -/
theorem C3_cuspidal (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (hfree : FreeAction F Γ) (s₁ : ℝ) (h₀ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2)
    {ι : Type} [Fintype ι] (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ)
    (hct : ∀ (τ : SL(2,F)) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      ∃ P : Set (InfinitePlace F → ℂ),
        IsAddFundamentalDomain (cuspTranslations F Γ τ) P ∧
          ∫ x in P, (∑ i, c i * (d i).res (τ • ptX' F x y)) = 0) :
    ∀ z, ∑ i, c i * (d i).res z = 0 := by
  exact ArtinPrimitiveRoots.Proofs.spec_domcusp_sol.c3_cuspidal_core
    Γ hfree s₁ h₀ h₁ σ d c hct

end ArtinPrimitiveRoots.A1.Spec
