import ArtinPrimitiveRoots.Spec.EnergyPart02

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
open scoped Pointwise in
theorem energyAux_t1_translate_support_card (Γ : Subgroup SL(2,𝓞 F))
    (K : Set (X F)) (hOverlap : (overlapSet F Γ K K).Finite) (z : X F) :
    ( {γ : Γ | z ∈ (γ : SL(2,𝓞 F)) • K}.Finite ∧
      Nat.card {γ : Γ | z ∈ (γ : SL(2,𝓞 F)) • K} ≤ Nat.card (overlapSet F Γ K K)) := by
  classical
  let S : Set Γ := {γ | z ∈ (γ : SL(2,𝓞 F)) • K}
  by_cases hS : S.Nonempty
  · rcases hS with ⟨γ₀val, hγ₀mem⟩
    let γ₀ : S := ⟨γ₀val, hγ₀mem⟩
    have hγ₀K : ((γ₀.1 : SL(2,𝓞 F))⁻¹) • z ∈ K :=
      (Set.mem_smul_set_iff_inv_smul_mem).mp γ₀.2
    letI : Finite (overlapSet F Γ K K) := hOverlap
    let e : S ↪ overlapSet F Γ K K :=
      { toFun := fun γ =>
          ⟨γ.1⁻¹ * γ₀.1, by
            have hγK : ((γ.1 : SL(2,𝓞 F))⁻¹) • z ∈ K :=
              (Set.mem_smul_set_iff_inv_smul_mem).mp γ.2
            refine ⟨((γ₀.1 : SL(2,𝓞 F))⁻¹) • z, hγ₀K, ?_⟩
            simpa [smul_smul, mul_assoc] using hγK⟩
        inj' := by
          intro γ γ' h
          apply Subtype.ext
          apply inv_injective
          exact mul_right_cancel (congrArg Subtype.val h) }
    exact ⟨Finite.of_injective e e.injective, Finite.card_le_of_embedding e⟩
  · have hEmpty : ({γ : Γ | z ∈ (γ : SL(2,𝓞 F)) • K} : Set Γ) = ∅ := by
      ext γ
      constructor
      · intro hγ
        exact (hS ⟨γ, hγ⟩).elim
      · intro hfalse
        exact hfalse.elim
    refine ⟨?_, ?_⟩
    · rw [hEmpty]
      exact Set.finite_empty
    · rw [hEmpty]
      simp

open scoped Classical in
theorem energyAux_t1_tsum_indicator_one {ι : Type*} [Countable ι]
    (S : Set ι) (hS : S.Finite) :
    ∑' i : ι, (if i ∈ S then (1 : ENNReal) else 0) = (Nat.card S : ENNReal) := by
  classical
  calc
    ∑' i : ι, (if i ∈ S then (1 : ENNReal) else 0) =
        ∑ i ∈ hS.toFinset, (if i ∈ S then (1 : ENNReal) else 0) :=
      tsum_eq_sum (s := hS.toFinset) (fun i hi => by
        have hnot : i ∉ S := fun h => hi (hS.mem_toFinset.mpr h)
        simp [hnot])
    _ = ∑ i ∈ hS.toFinset, (1 : ENNReal) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hmem : i ∈ S := hS.mem_toFinset.mp hi
      simp [hmem]
    _ = (hS.toFinset.card : ENNReal) := by simp
    _ = (S.ncard : ENNReal) := by rw [Set.ncard_eq_toFinset_card S hS]


end ArtinPrimitiveRoots.A1.Spec
