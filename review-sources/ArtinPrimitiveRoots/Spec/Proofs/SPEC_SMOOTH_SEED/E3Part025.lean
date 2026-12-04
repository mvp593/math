import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part024

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem e5EasyClauses
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) :
    (∀ s z,
      {q : CuspCosets F Γ σ | seedTerm F Γ σ τ s z q ≠ 0}.Finite ∧
      (Nat.card {q : CuspCosets F Γ σ | seedTerm F Γ σ τ s z q ≠ 0} ≤ 1)) ∧
    (∀ s, IsSmoothX F (eisSeed F Γ σ τ s) ∧
      IsGammaInvariant F Γ (eisSeed F Γ σ τ s) ∧
      ∀ z, totalLap F (eisSeed F Γ σ τ s) z -
        spectralParameter F s * eisSeed F Γ σ τ s z = eisSeedDefect F Γ σ τ s z) ∧
    (∃ K : Set (X F), IsCompact K ∧ ∀ s,
      {z | eisSeedDefect F Γ σ τ s z ≠ 0} ⊆ orbitSaturation F Γ K) ∧
    (∀ s z, z ∈ cuspTail F Γ σ A₀ →
      ∃ γ : Γ,
        eisSeedDefect F Γ σ τ s z =
          -(placeCount F : ℂ) *
            (((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^ 2 *
                deriv (deriv (fun t : ℝ => (τ t : ℂ)))
                  (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) +
              (1 + 4 * s) *
                ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) *
                deriv (fun t : ℝ => (τ t : ℂ))
                  (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) ) ) *
            ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^ (1 + 2 * s)) := by
  refine ⟨?_, ?_⟩
  · intro s z
    exact seedActiveFiniteOne Γ σ A₀ A hA₀ hA hsep τ hτ s z
  refine ⟨?_, ?_⟩
  · intro s
    refine ⟨seedAux_eisSeed_isSmooth Γ σ A (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (le_trans hA₀ hA)) τ hτ s, ?_⟩
    refine ⟨seedAux_eisSeed_isGammaInvariant Γ σ τ s, ?_⟩
    intro z
    rfl
  refine ⟨seedAux_eisSeedDefect_compactSupport Γ σ A₀ A hA₀ hA τ hτ, ?_⟩
  intro s z hz
  obtain ⟨γ, hγ⟩ := seedAux_eisSeedDefect_tail_formula Γ σ A₀ A hA₀ hA hsep τ hτ s z hz
  refine ⟨γ, ?_⟩
  rw [hγ]
  simp only [seedAux_seedRadialDefect]
  ring



end ArtinPrimitiveRoots.Proofs.spec_seed_p
