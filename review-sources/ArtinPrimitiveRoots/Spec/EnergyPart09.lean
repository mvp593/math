import ArtinPrimitiveRoots.Spec.EnergyPart08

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
theorem energyAux_t2_orbitSaturation_closed (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (K : Set (X F)) (hK : IsCompact K) : IsClosed (orbitSaturation F Γ K) := by
  classical
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have d : SiegelData F Γ := Classical.choice (energyAux_t1_siegelData_nonempty (F := F) Γ)
  have hproper := (R9_proper Γ d).1
  rcases energyAux_t2_compact_neighborhood (F := F) z with
    ⟨N, Cpt, hN, hzN, hCpt, hNCpt⟩
  have hSL : {g : SL(2,𝓞 F) | ∃ x ∈ Cpt, g • x ∈ K}.Finite :=
    hproper Cpt K hCpt hK
  obtain ⟨chart, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  letI : T2Space Pos := inferInstance
  letI : T2Space (X F) := chart.t2Space
  have hActionCont (γ : Γ) : Continuous (fun x : X F => (γ : SL(2,𝓞 F)) • x) := by
    let A := energyAux_t2_actionCoord (γ : SL(2,𝓞 F))
    have hApos (p : Coord F) (hp : p ∈ posSet F) : A p ∈ posSet F :=
      energyAux_t2_actionCoord_mem_pos (γ : SL(2,𝓞 F)) p hp
    have hAcont : ContinuousOn A (posSet F) :=
      (energyAux_t2_actionCoord_contDiff (γ : SL(2,𝓞 F))).continuousOn
    have hAcontSub : Continuous (fun p : Pos => A p.1) :=
      continuousOn_univ.mp (hAcont.comp continuous_subtype_val.continuousOn
        (by intro p hp; exact p.2))
    let c : Pos → Pos := fun p => ⟨A p.1, hApos p.1 p.2⟩
    have hc : Continuous c := by
      exact Continuous.subtype_mk hAcontSub (fun p => hApos p.1 p.2)
    have hfactor : (fun x : X F => (γ : SL(2,𝓞 F)) • x) = chart ∘ c ∘ chart.symm := by
      funext x
      let p : Pos := chart.symm x
      have hcoords := energyAux_t2_action_coords (γ : SL(2,𝓞 F)) p.1 p.2
      have hpt : ptX F (A p.1) = (γ : SL(2,𝓞 F)) • ptX F p.1 := by
        have hptcoords := (G1_h3_basics (F := F)).2.2.2.2.2.2.2.1
        calc
          ptX F (A p.1) = ptX F (coordsX F ((γ : SL(2,𝓞 F)) • ptX F p.1)) := by
            change ptX F (energyAux_t2_actionCoord (γ : SL(2,𝓞 F)) p.1) = _
            rw [← hcoords]
          _ = (γ : SL(2,𝓞 F)) • ptX F p.1 := hptcoords _
      have heq : chart (c p) = (γ : SL(2,𝓞 F)) • chart p := by
        calc
          chart (c p) = ptX F (A p.1) := hept (c p)
          _ = (γ : SL(2,𝓞 F)) • ptX F p.1 := hpt
          _ = (γ : SL(2,𝓞 F)) • chart p := by rw [hept]
      simpa [p, heq]
    rw [hfactor]
    exact chart.continuous.comp (hc.comp chart.symm.continuous)
  let e : Γ ↪ SL(2,𝓞 F) :=
    ⟨fun γ => ((γ⁻¹ : Γ) : SL(2,𝓞 F)), by
      intro γ γ' h
      apply inv_injective
      exact Subtype.ext h⟩
  let S : Set Γ := {γ | ∃ x ∈ Cpt, ((γ⁻¹ : Γ) : SL(2,𝓞 F)) • x ∈ K}
  have hS : S.Finite := by
    have hpre := hSL.preimage_embedding e
    simpa [S, e] using hpre
  let C : Set (X F) := ⋃ γ ∈ hS.toFinset, (γ : SL(2,𝓞 F)) • K
  have hCclosed : IsClosed C := by
    apply isClosed_biUnion_finset
    intro γ hγ
    have himage : IsCompact ((γ : SL(2,𝓞 F)) • K) := by
      exact hK.image (hActionCont γ)
    exact himage.isClosed
  have hzC : z ∉ C := by
    intro hzC
    rcases Set.mem_iUnion.1 hzC with ⟨γ, hγ⟩
    rcases Set.mem_iUnion.1 hγ with ⟨hγT, hzγK⟩
    have hzK : ((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z ∈ K :=
      (Set.mem_smul_set_iff_inv_smul_mem).mp hzγK
    apply hz
    refine ⟨γ, ((γ⁻¹ : Γ) : SL(2,𝓞 F)) • z, hzK, ?_⟩
    simp
  have hcover : N ∩ orbitSaturation F Γ K ⊆ C := by
    rintro x ⟨hxN, ⟨γ, y, hyK, hxy⟩⟩
    have hinv : ((γ⁻¹ : Γ) : SL(2,𝓞 F)) • x = y := by
      calc
        _ = ((γ⁻¹ : Γ) : SL(2,𝓞 F)) • ((γ : SL(2,𝓞 F)) • y) := by rw [hxy]
        _ = (((γ⁻¹ : Γ) : SL(2,𝓞 F)) * (γ : SL(2,𝓞 F))) • y := by rw [mul_smul]
        _ = y := by simp
    have hγS : γ ∈ S := ⟨x, hNCpt hxN, by rw [hinv]; exact hyK⟩
    change x ∈ ⋃ δ ∈ hS.toFinset, (δ : SL(2,𝓞 F)) • K
    exact Set.mem_iUnion.2 ⟨γ, Set.mem_iUnion.2
      ⟨hS.mem_toFinset.mpr hγS, Set.mem_smul_set.mpr ⟨y, hyK, hxy⟩⟩⟩
  apply Filter.mem_of_superset ((hN.inter hCclosed.isOpen_compl).mem_nhds ⟨hzN, hzC⟩)
  intro x hx
  change x ∉ orbitSaturation F Γ K
  intro hxsat
  exact hx.2 (hcover ⟨hx.1, hxsat⟩)

def energyAux_t2_periodize (Γ : Subgroup SL(2,𝓞 F)) (ψ : X F → ℝ) : X F → ℝ :=
  fun z => ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z)

theorem energyAux_t2_periodize_smul (Γ : Subgroup SL(2,𝓞 F)) (ψ : X F → ℝ)
    (δ : Γ) (z : X F) : energyAux_t2_periodize Γ ψ ((δ : SL(2,𝓞 F)) • z) =
      energyAux_t2_periodize Γ ψ z := by
  classical
  let t : Γ → ℝ := fun γ => ψ ((γ : SL(2,𝓞 F)) • z)
  change (∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z))) =
    ∑' γ : Γ, t γ
  calc
    (∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • ((δ : SL(2,𝓞 F)) • z))) =
        ∑' γ : Γ, t (γ * δ) := by
      apply tsum_congr
      intro γ
      simp [t, smul_smul, Subgroup.coe_mul]
    _ = ∑' γ : Γ, t γ := (Equiv.mulRight δ).tsum_eq t

theorem energyAux_t2_periodize_eq_sum (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ))) (z : X F) :
    ∃ T : Finset Γ,
      energyAux_t2_periodize Γ ψ z = ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z) ∧
      ∀ γ ∉ T, ψ ((γ : SL(2,𝓞 F)) • z) = 0 := by
  classical
  rcases energyAux_t2_translate_locally_finite Γ ψ hψcompact z with ⟨U, hU, hzU, hfinite⟩
  let T := hfinite.toFinset
  have hzero (γ : Γ) (hγ : γ ∉ T) : ψ ((γ : SL(2,𝓞 F)) • z) = 0 := by
    by_contra hne
    have hmem : γ ∈ {γ : Γ | ∃ x ∈ U, ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0} :=
      ⟨z, hzU, hne⟩
    apply hγ
    simpa [T] using hmem
  refine ⟨T, ?_, hzero⟩
  rw [energyAux_t2_periodize]
  exact tsum_eq_sum (s := T) hzero


end ArtinPrimitiveRoots.A1.Spec
