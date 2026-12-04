import ArtinPrimitiveRoots.Spec.EnergyPart02Action

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t1_l2Lift_properties (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F)) (u : L2Space F D) :
    AEStronglyMeasurable (l2Lift F Γ D u) (volX F) ∧
      ∀ γ ∈ Γ, ∀ z, l2Lift F Γ D u ((γ : SL(2,𝓞 F)) • z) = l2Lift F Γ D u z := by
  classical
  rcases energyAux_t1_action_facts (F := F) Γ with ⟨hCountable, hMeasurable, hInvariant⟩
  letI : Countable Γ := hCountable
  letI : MeasurableConstSMul Γ (X F) := hMeasurable
  letI : SMulInvariantMeasure Γ (X F) (volX F) := hInvariant
  have hu : AEStronglyMeasurable (u : X F → ℂ) ((volX F).restrict D) :=
    Lp.aestronglyMeasurable u
  have hext : AEStronglyMeasurable (D.indicator (u : X F → ℂ)) (volX F) :=
    (aestronglyMeasurable_indicator_iff₀ hD.nullMeasurableSet).2 hu
  constructor
  · apply AEStronglyMeasurable.tsum
    intro γ
    have hpres : MeasurePreserving (fun z : X F => (γ : SL(2,𝓞 F)) • z)
        (volX F) (volX F) := by
      change MeasurePreserving (fun z : X F => γ • z) (volX F) (volX F)
      exact measurePreserving_smul γ (volX F)
    convert hext.comp_measurePreserving hpres using 1
    ext z
    rfl
  · intro δ hδ z
    let δ' : Γ := ⟨δ, hδ⟩
    change (∑' γ : Γ,
        if (γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z) ∈ D then
          u ((γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z)) else 0) =
      ∑' γ : Γ,
        if (γ : SL(2,𝓞 F)) • z ∈ D then u ((γ : SL(2,𝓞 F)) • z) else 0
    let t : Γ → ℂ := fun γ =>
      if (γ : SL(2,𝓞 F)) • z ∈ D then u ((γ : SL(2,𝓞 F)) • z) else 0
    calc
      (∑' γ : Γ,
          if (γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z) ∈ D then
            u ((γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z)) else 0) =
        ∑' γ : Γ, t (γ * δ') := by
          apply tsum_congr
          intro γ
          simp [t, δ', smul_smul, Subgroup.coe_mul]
      _ = ∑' γ : Γ, t γ := (Equiv.mulRight δ').tsum_eq t


end ArtinPrimitiveRoots.A1.Spec
