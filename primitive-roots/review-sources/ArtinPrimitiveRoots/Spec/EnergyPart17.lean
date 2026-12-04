import ArtinPrimitiveRoots.Spec.EnergyPart16

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem T2_tests (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F)) :
    (∀ f : X F → ℂ, f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f) ∧
    ∃ (toL2 : testSubmodule F Γ →ₗ[ℂ] L2Space F D)
      (gradL2 : testSubmodule F Γ →ₗ[ℂ] GradientL2Space F D),
      (∀ f, ∀ᵐ z ∂(volX F), z ∈ D → toL2 f z = (f : X F → ℂ) z) ∧
      (∀ f, ∀ᵐ z ∂(volX F), z ∈ D → gradL2 f z = fullGradient F (f : X F → ℂ) z) ∧
      (∀ K : Set (X F), IsCompact K →
        ∃ ψ : X F → ℝ,
          IsSmoothRealX F ψ ∧ HasCompactSupportX F (fun z => (ψ z : ℂ)) ∧
          (∀ z, 0 ≤ ψ z) ∧
          (∀ z, ∃ U : Set (X F), IsOpen U ∧ z ∈ U ∧
            {γ : Γ | ∃ x ∈ U, ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0}.Finite) ∧
          (∃ U : Set (X F), IsOpen U ∧ orbitSaturation F Γ K ⊆ U ∧
            ∀ z ∈ U, ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1) ∧
          ∀ f ∈ testSubmodule F Γ,
            {z | (f : X F → ℂ) z ≠ 0} ⊆ orbitSaturation F Γ K →
            ∀ z, (f : X F → ℂ) z =
              ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) * (f : X F → ℂ) ((γ : SL(2,𝓞 F)) • z)) := by
  have hspan : testSubmodule F Γ = energyAux_t2_gammaTestSubmodule Γ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro f hf
      exact hf
    · intro f hf
      change IsGammaTest F Γ f at hf
      exact Submodule.subset_span hf
  have hmem : ∀ f : X F → ℂ, f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f := by
    intro f
    change f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f
    rw [hspan]
    rfl
  have hmass : ∀ f : testSubmodule F Γ,
      MemLp (f : X F → ℂ) 2 ((volX F).restrict D) := fun f =>
    energyAux_t2_test_mass_memLp Γ D hD (f : X F → ℂ) (hmem (f : X F → ℂ) |>.mp f.property)
  have hgrad : ∀ f : testSubmodule F Γ,
      MemLp (fullGradient F (f : X F → ℂ)) 2 ((volX F).restrict D) := fun f =>
    energyAux_t2_test_gradient_memLp Γ D hD (f : X F → ℂ) (hmem (f : X F → ℂ) |>.mp f.property)
  let toL2 : testSubmodule F Γ →ₗ[ℂ] L2Space F D := {
    toFun := fun f => (hmass f).toLp (f : X F → ℂ)
    map_add' := by
      intro f g
      change (hmass (f + g)).toLp ((f + g : testSubmodule F Γ) : X F → ℂ) =
        (hmass f).toLp (f : X F → ℂ) + (hmass g).toLp (g : X F → ℂ)
      have hproof : hmass (f + g) = (hmass f).add (hmass g) := Subsingleton.elim _ _
      rw [hproof]
      exact MemLp.toLp_add (f := (f : X F → ℂ)) (g := (g : X F → ℂ))
        (hmass f) (hmass g)
    map_smul' := by
      intro c f
      change (hmass (c • f)).toLp ((c • f : testSubmodule F Γ) : X F → ℂ) =
        c • (hmass f).toLp (f : X F → ℂ)
      have hproof : hmass (c • f) = (hmass f).const_smul c := Subsingleton.elim _ _
      rw [hproof]
      exact MemLp.toLp_const_smul (f := (f : X F → ℂ)) c (hmass f)
  }
  let gradL2 : testSubmodule F Γ →ₗ[ℂ] GradientL2Space F D := {
    toFun := fun f => (hgrad f).toLp (fullGradient F (f : X F → ℂ))
    map_add' := by
      intro f g
      change (hgrad (f + g)).toLp (fullGradient F ((f + g : testSubmodule F Γ) : X F → ℂ)) =
        (hgrad f).toLp (fullGradient F (f : X F → ℂ)) +
          (hgrad g).toLp (fullGradient F (g : X F → ℂ))
      calc
        _ = ((hgrad f).add (hgrad g)).toLp
            (fullGradient F (f : X F → ℂ) + fullGradient F (g : X F → ℂ)) :=
          MemLp.toLp_congr
            (f := fullGradient F ((f + g : testSubmodule F Γ) : X F → ℂ))
            (g := fullGradient F (f : X F → ℂ) + fullGradient F (g : X F → ℂ))
            (hgrad (f + g)) ((hgrad f).add (hgrad g))
            (ae_of_all _ fun z => energyAux_t2_fullGradient_add (f : X F → ℂ) (g : X F → ℂ)
              (hmem (f : X F → ℂ) |>.mp f.property).2.1
              (hmem (g : X F → ℂ) |>.mp g.property).2.1 z)
        _ = _ := MemLp.toLp_add
          (f := fullGradient F (f : X F → ℂ))
          (g := fullGradient F (g : X F → ℂ)) (hgrad f) (hgrad g)
    map_smul' := by
      intro c f
      change (hgrad (c • f)).toLp (fullGradient F ((c • f : testSubmodule F Γ) : X F → ℂ)) =
        c • (hgrad f).toLp (fullGradient F (f : X F → ℂ))
      calc
        _ = ((hgrad f).const_smul c).toLp
            (c • fullGradient F (f : X F → ℂ)) :=
          MemLp.toLp_congr
            (f := fullGradient F ((c • f : testSubmodule F Γ) : X F → ℂ))
            (g := c • fullGradient F (f : X F → ℂ))
            (hgrad (c • f)) ((hgrad f).const_smul c)
            (ae_of_all _ fun z => energyAux_t2_fullGradient_smul c (f : X F → ℂ)
              (hmem (f : X F → ℂ) |>.mp f.property).2.1 z)
        _ = _ := MemLp.toLp_const_smul
          (f := fullGradient F (f : X F → ℂ)) c (hgrad f)
  }
  have hmass_rep : ∀ f, ∀ᵐ z ∂(volX F),
      z ∈ D → toL2 f z = (f : X F → ℂ) z := by
    intro f
    have hEq : ∀ᵐ z ∂(volX F).restrict D, toL2 f z = (f : X F → ℂ) z := by
      change ∀ᵐ z ∂(volX F).restrict D, (hmass f).toLp (f : X F → ℂ) z = _
      exact (hmass f).coeFn_toLp
    exact ae_imp_of_ae_restrict hEq
  have hgradient_rep : ∀ f, ∀ᵐ z ∂(volX F),
      z ∈ D → gradL2 f z = fullGradient F (f : X F → ℂ) z := by
    intro f
    have hEq : ∀ᵐ z ∂(volX F).restrict D,
        gradL2 f z = fullGradient F (f : X F → ℂ) z := by
      change ∀ᵐ z ∂(volX F).restrict D,
        (hgrad f).toLp (fullGradient F (f : X F → ℂ)) z = _
      exact (hgrad f).coeFn_toLp
    exact ae_imp_of_ae_restrict hEq
  refine ⟨?_, ⟨toL2, gradL2, hmass_rep, hgradient_rep, ?_⟩⟩
  · intro f
    change f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f
    rw [hspan]
    rfl
  · intro K hK
    rcases energyAux_t2_partition_of_compact Γ K hK with
      ⟨ψ, hψsmooth, hψcompact, hψnonneg, hψlocal,
        ⟨U, hUopen, hUsat, hpartitionU⟩⟩
    have hpartitionSat (z : X F) (hz : z ∈ orbitSaturation F Γ K) :
        ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1 := hpartitionU z (hUsat hz)
    refine ⟨ψ, hψsmooth, hψcompact, hψnonneg, hψlocal,
      ⟨U, hUopen, hUsat, hpartitionU⟩, ?_⟩
    intro f hf hfsupport
    exact energyAux_t2_partition_reconstruct Γ K ψ hψcompact hpartitionSat
      (f : X F → ℂ) (hmem (f : X F → ℂ) |>.mp hf).1 hfsupport


end ArtinPrimitiveRoots.A1.Spec
