import ArtinPrimitiveRoots.Spec.EnergyPart01

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t1_action_facts (Γ : Subgroup SL(2,𝓞 F)) :
    Countable Γ ∧ MeasurableConstSMul Γ (X F) ∧
      SMulInvariantMeasure Γ (X F) (volX F) := by
  classical
  letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
  letI : BorelSpace (H3) := ⟨rfl⟩
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := NumberField.RingOfIntegers.coe_injective.countable
  letI : Countable (Fin 2 → 𝓞 F) := inferInstance
  letI : Countable (Fin 2 → Fin 2 → 𝓞 F) := inferInstance
  letI : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := by
    change Countable (Fin 2 → Fin 2 → 𝓞 F)
    infer_instance
  letI : Countable (SL(2,𝓞 F)) := Subtype.val_injective.countable
  letI : Countable Γ := Subtype.val_injective.countable
  have hmeas (γ : Γ) : Measurable (fun z : X F => (γ : SL(2,𝓞 F)) • z) := by
    apply measurable_pi_iff.mpr
    intro w
    change Measurable (fun z : X F =>
      (toInf F (toSLF F (γ : SL(2,𝓞 F))) w) • z w)
    exact (continuous_const_smul _).measurable.comp (measurable_pi_apply w)
  have hmap (γ : Γ) :
      Measure.map (fun z : X F => (γ : SL(2,𝓞 F)) • z) (volX F) = volX F := by
    change Measure.map (fun z : X F => actAtPlaces F
      (toInf F (toSLF F (γ : SL(2,𝓞 F)))) z) (volX F) = _
    exact (G3_volume (F := F)).1 _
  let hmeasSMul : MeasurableConstSMul Γ (X F) := ⟨fun γ => by
    change Measurable (fun z : X F => (γ : SL(2,𝓞 F)) • z)
    exact hmeas γ⟩
  let hInvariant : SMulInvariantMeasure Γ (X F) (volX F) := by
    refine ⟨fun γ s hs => ?_⟩
    change (volX F) ((fun x : X F => (γ : SL(2,𝓞 F)) • x) ⁻¹' s) = _
    have hh := congrArg (fun μ : Measure (X F) => μ s) (hmap γ)
    rw [Measure.map_apply (hmeas γ) hs] at hh
    exact hh
  exact ⟨inferInstance, hmeasSMul, hInvariant⟩


end ArtinPrimitiveRoots.A1.Spec
