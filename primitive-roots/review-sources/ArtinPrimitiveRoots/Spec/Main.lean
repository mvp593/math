import ArtinPrimitiveRoots.Spec.Stage2
import ArtinPrimitiveRoots.Spec.MainCore

/-!
# P-SPEC: the package's top theorems

Moved here from `Spec/Interface.lean` on 2026-10-07 with unchanged statements: they are proved from the P-SPEC node
modules, which import `Interface.lean`, so they must come after them.
-/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec
section C
variable (F : Type) [Field F] [NumberField F]
variable [IsTotallyComplex F]
/-- **`spec:cuspidal`.** A finite linear combination of residues (same `Γ`, same `s₁`) all of whose
constant terms vanish is zero. The constant term along `τ` at height vector `y` is the integral over
a fundamental domain `P` of the cusp lattice of `τ`. (Consumer: P-RES, "θ_f depends only on M*f".) -/
theorem res_lincomb_eq_zero (Γ : Subgroup SL(2, 𝓞 F)) [Γ.FiniteIndex] (hfree : FreeAction F Γ)
    (s₁ : ℝ) (h₀ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2) {ι : Type} [Fintype ι] (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ)
    (hct : ∀ (τ : SL(2,F)) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      ∃ P : Set (InfinitePlace F → ℂ), IsAddFundamentalDomain (cuspTranslations F Γ τ) P ∧
        ∫ x in P, (∑ i, c i * (d i).res (τ • ptX' F x y)) = 0) :
    ∀ z, ∑ i, c i * (d i).res z = 0 := by
  exact C3_cuspidal Γ hfree s₁ h₀ h₁ σ d c hct

end C

end ArtinPrimitiveRoots.A1.Spec
