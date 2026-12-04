import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart003

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem specResidueAux_ae_eq_of_invariant_on_fundamentalDomain_C3
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F))
    (f g : X F → ℂ)
    (hf : ∀ γ ∈ Γ, ∀ z, f ((γ : SL(2,𝓞 F)) • z) = f z)
    (hg : ∀ γ ∈ Γ, ∀ z, g ((γ : SL(2,𝓞 F)) • z) = g z)
    (hfg : ∀ᵐ z ∂(volX F), z ∈ D → f z = g z) :
    ∀ᵐ z ∂(volX F), f z = g z := by
  have hRow : Countable (Fin 2 → 𝓞 F) := by
    have hset : (Set.univ : Set (Fin 2 → 𝓞 F)).Countable := by
      have h := Set.countable_univ_pi (π := fun _ : Fin 2 => 𝓞 F)
        (s := fun _ => Set.univ) (by intro i; exact Set.countable_univ)
      simpa using h
    letI : Countable (↥(Set.univ : Set (Fin 2 → 𝓞 F))) := hset.to_subtype
    exact Countable.of_equiv _ (Equiv.Set.univ _)
  have hMatrix : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := by
    letI : Countable (Fin 2 → 𝓞 F) := hRow
    have hset : (Set.univ : Set (Matrix (Fin 2) (Fin 2) (𝓞 F))).Countable := by
      have h := Set.countable_univ_pi (π := fun _ : Fin 2 => (Fin 2 → 𝓞 F))
        (s := fun _ => Set.univ) (by intro i; exact Set.countable_univ)
      simpa [Matrix] using h
    letI : Countable (↥(Set.univ : Set (Matrix (Fin 2) (Fin 2) (𝓞 F)))) :=
      hset.to_subtype
    exact Countable.of_equiv _ (Equiv.Set.univ _)
  letI : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := hMatrix
  letI : Countable (SL(2,𝓞 F)) := Subtype.val_injective.countable
  letI : Countable Γ := Subtype.val_injective.countable
  letI : BorelSpace (X F) := specResidueAux_borelSpaceX_C3 (F := F)
  have hmp (γ : Γ) : MeasurePreserving
      (fun z : X F => (γ : SL(2,𝓞 F)) • z) (volX F) (volX F) := by
    have hfun : (fun z : X F => (γ : SL(2,𝓞 F)) • z) =
        (fun z : X F => toSLF F (γ : SL(2,𝓞 F)) • z) := by
      funext z
      rfl
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (specResidueAux_continuousSL2FAction_C3 (toSLF F (γ : SL(2,𝓞 F)))).measurable
    · rw [hfun]
      exact (G3_volume (F := F)).1 (toInf F (toSLF F (γ : SL(2,𝓞 F))))
  have htrans : ∀ᵐ z ∂(volX F),
      ∀ γ : Γ, (γ : SL(2,𝓞 F)) • z ∈ D →
        f ((γ : SL(2,𝓞 F)) • z) = g ((γ : SL(2,𝓞 F)) • z) := by
    apply ae_all_iff.2
    intro γ
    exact (hmp γ).quasiMeasurePreserving.tendsto_ae hfg
  filter_upwards [hD.ae_covers, htrans] with z hzcover hztrans
  obtain ⟨γ, hγ⟩ := hzcover
  calc
    f z = f ((γ : SL(2,𝓞 F)) • z) := (hf γ γ.property z).symm
    _ = g ((γ : SL(2,𝓞 F)) • z) := hztrans γ hγ
    _ = g z := hg γ γ.property z




end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
