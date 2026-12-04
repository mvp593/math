import ArtinPrimitiveRoots.Spec.GeometryExtra
import ArtinPrimitiveRoots.Spec.ReductionExtra
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.Assembly
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_GAP.SiegelData
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_GAP.CuspSums
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_GAP.T5Core
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_GAP.GroundState

/-! L² and energy-space nodes T1--T7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem energyAux_t1_cuspUnits_finiteIndex (Γ : Subgroup SL(2,𝓞 F))
    [Γ.FiniteIndex] (σ : SL(2,F)) : (cuspUnits F Γ σ).FiniteIndex := by
  classical
  obtain ⟨N, hN, hfreeN⟩ := R11_free_level (F := F)
  letI : NeZero N := ⟨hN⟩
  letI : (congrSubgroup F N).FiniteIndex := by
    change (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk N)).ker.FiniteIndex
    infer_instance
  let Δ : Subgroup SL(2,𝓞 F) := Γ ⊓ congrSubgroup F N
  letI : Δ.FiniteIndex := inferInstance
  have hfreeΔ : FreeAction F Δ := by
    intro γ hγ z hz
    exact hfreeN γ hγ.2 z hz
  have hΔunits : (cuspUnits F Δ σ).FiniteIndex :=
    (R2_cusp_units Δ hfreeΔ σ).1
  have hset : cuspUnitSet F Δ σ ⊆ cuspUnitSet F Γ σ := by
    intro ε hε
    rcases hε with ⟨μ, γ, hγ⟩
    refine ⟨μ, ⟨(γ : SL(2,𝓞 F)), γ.property.1⟩, ?_⟩
    exact hγ
  have hle : cuspUnits F Δ σ ≤ cuspUnits F Γ σ :=
    Subgroup.closure_mono hset
  exact Subgroup.finiteIndex_of_le hle

theorem energyAux_t1_cuspTranslationFD (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) :
    ∃ P : Set (InfinitePlace F → ℂ),
      IsAddFundamentalDomain (cuspTranslations F Γ σ) P (volume) ∧
      Bornology.IsBounded P ∧ MeasurableSet P ∧
      ∀ x, ∃ μ ∈ cuspTranslations F Γ σ, μ + x ∈ P := by
  classical
  obtain ⟨_, _, _, hLatticeData, _⟩ := R1_cusp_lattice Γ σ
  rcases hLatticeData with ⟨hFull, _, _⟩
  rcases hFull with ⟨hdisc, hZLattice⟩
  let E := InfinitePlace F → ℂ
  let L : Submodule ℤ E := cuspTranslationsZ F Γ σ
  letI : DiscreteTopology L := hdisc
  letI : IsZLattice ℝ L := hZLattice
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let bE := b.ofZLatticeBasis ℝ
  let P : Set E := ZSpan.fundamentalDomain bE
  have hLcoe : (L : Set E) = cuspTranslations F Γ σ := by
    change (Submodule.span ℤ (cuspTranslations F Γ σ : Set E) : Set E) = _
    rw [show (cuspTranslations F Γ σ : Set E) =
      ((cuspTranslations F Γ σ).toIntSubmodule : Set E) by
        exact (AddSubgroup.coe_toIntSubmodule _).symm]
    rw [Submodule.span_eq, AddSubgroup.coe_toIntSubmodule]
  have hLadd : L.toAddSubgroup = cuspTranslations F Γ σ := by
    ext x
    change x ∈ (L : Set E) ↔ x ∈ cuspTranslations F Γ σ
    rw [hLcoe]
    rfl
  have hPfund : IsAddFundamentalDomain (cuspTranslations F Γ σ) P (volume : Measure E) := by
    have h := ZLattice.isAddFundamentalDomain b (volume : Measure E)
    let e : ↥(cuspTranslations F Γ σ) ≃ ↥L := Set.equivOfEq hLcoe.symm
    simpa [P] using h.image_of_equiv (Equiv.refl E)
      (MeasurePreserving.id (volume : Measure E)).quasiMeasurePreserving e (by
      intro g x
      rfl)
  have hPbounded : Bornology.IsBounded P := by
    exact ZSpan.fundamentalDomain_isBounded bE
  have hPmeas : MeasurableSet P := by
    exact ZSpan.fundamentalDomain_measurableSet bE
  have hfloor_mem (x : E) : (ZSpan.floor bE x : E) ∈ L := by
    have hspan_le : Submodule.span ℤ (Set.range bE) ≤ L := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change bE i ∈ L
      simpa [bE] using (b i).property
    exact hspan_le (ZSpan.floor bE x).property
  have hfloor_translation (x : E) : (ZSpan.floor bE x : E) ∈ cuspTranslations F Γ σ := by
    have hx : (ZSpan.floor bE x : E) ∈ (L : Set E) := hfloor_mem x
    rw [hLcoe] at hx
    exact hx
  refine ⟨P, hPfund, hPbounded, hPmeas, ?_⟩
  intro x
  refine ⟨-((ZSpan.floor bE x : E)), ?_, ?_⟩
  · exact (cuspTranslations F Γ σ).neg_mem (hfloor_translation x)
  · have hfract : -(ZSpan.floor bE x : E) + x = ZSpan.fract bE x := by
      simp [ZSpan.fract, sub_eq_add_neg, add_comm]
    rw [hfract]
    exact ZSpan.fract_mem_fundamentalDomain bE x

theorem energyAux_t1_siegelData_nonempty (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] :
    Nonempty (SiegelData F Γ) := by
  classical
  obtain ⟨⟨ι, hι, σ, hReps⟩, _, _, _⟩ := R3_cusps_finite (F := F) Γ
  letI : Fintype ι := hι
  obtain ⟨C_M, hC_M, hMinkowski⟩ := R7_minkowski (F := F)
  have hPData (i : ι) := energyAux_t1_cuspTranslationFD (F := F) Γ (σ i)
  choose P hPfund hPbounded hPmeas hPcover using hPData
  have hR4 (i : ι) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) →
        ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ (σ i) ∧ ∀ w,
          |Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) -
            (placeCount F)⁻¹ * ∑ w' : InfinitePlace F, Real.log (t w')| ≤ B := by
    letI : (cuspUnits F Γ (σ i)).FiniteIndex :=
      energyAux_t1_cuspUnits_finiteIndex (F := F) Γ (σ i)
    exact R4_unit_balance (cuspUnits F Γ (σ i))
  choose B hB hBalance using hR4
  refine ⟨{
    ι := ι
    fintype := hι
    σ := σ
    P := P
    B := B
    C_M := C_M
    C_M_pos := hC_M
    minkowski := hMinkowski
    P_fundamental := hPfund
    P_covers := hPcover
    P_bounded := hPbounded
    P_measurable := hPmeas
    balanced := hBalance
    reps_bijective := hReps
  }⟩


end ArtinPrimitiveRoots.A1.Spec
