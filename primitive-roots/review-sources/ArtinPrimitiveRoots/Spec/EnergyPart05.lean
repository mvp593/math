import ArtinPrimitiveRoots.Spec.EnergyPart04

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
noncomputable def energyAux_sgEnergyGraphTestPoint
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex]
    (D : Set (X F))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E) (t : testSubmodule F Γ) : E.V :=
  ⟨energyGraphMap e.toL2 e.gradL2 t, by
    rw [e.graph_eq]
    change energyGraphMap e.toL2 e.gradL2 t ∈
      closure (energyGraphMap e.toL2 e.gradL2).range
    exact subset_closure ⟨t, rfl⟩⟩

theorem energyAux_sgFullGradient_norm_sq (f : X F → ℂ) (z : X F) :
    ‖fullGradient F f z‖ ^ 2 = totalGradNormSq F f z := by
  rw [fullGradient, PiLp.norm_sq_eq_of_L2]
  simp [totalGradNormSq, placeGradNormSq, Complex.normSq_eq_norm_sq,
    Fintype.sum_prod_type]

/-- T2 `spec:tests` — P-SPEC.md:229, 349–352. Test functions form the stated submodule, their
mass and gradient have the quotient representatives, and an automorphic partition of unity is
locally finite and reconstructs each test function. -/
theorem energyAux_t2_gammaTest_zero (Γ : Subgroup SL(2,𝓞 F)) :
    IsGammaTest F Γ (0 : X F → ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ z
    rfl
  · unfold IsSmoothX
    change ContDiffOn ℝ ∞ (fun _ : Coord F => (0 : ℂ)) (posSet F)
    exact contDiffOn_const
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro z hz
    simp at hz

theorem energyAux_t2_gammaTest_add (Γ : Subgroup SL(2,𝓞 F))
    (f g : X F → ℂ) (hf : IsGammaTest F Γ f) (hg : IsGammaTest F Γ g) :
    IsGammaTest F Γ (f + g) := by
  rcases hf with ⟨hInvF, hSmoothF, hCompactF⟩
  rcases hg with ⟨hInvG, hSmoothG, hCompactG⟩
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ z
    change f ((γ : SL(2,𝓞 F)) • z) + g ((γ : SL(2,𝓞 F)) • z) = f z + g z
    rw [hInvF γ hγ z, hInvG γ hγ z]
  · change ContDiffOn ℝ ∞ (fun p => (f + g) (ptX F p)) (posSet F)
    simpa [Pi.add_apply] using hSmoothF.add hSmoothG
  · rcases hCompactF with ⟨K, hK, hSuppF⟩
    rcases hCompactG with ⟨K', hK', hSuppG⟩
    refine ⟨K ∪ K', hK.union hK', ?_⟩
    intro z hz
    have hne : f z ≠ 0 ∨ g z ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h.1, h.2] at hz
    rcases hne with hfz | hgz
    · rcases hSuppF hfz with ⟨γ, x, hx, hzx⟩
      exact ⟨γ, x, Set.mem_union_left _ hx, hzx⟩
    · rcases hSuppG hgz with ⟨γ, x, hx, hzx⟩
      exact ⟨γ, x, Set.mem_union_right _ hx, hzx⟩

theorem energyAux_t2_gammaTest_smul (Γ : Subgroup SL(2,𝓞 F))
    (c : ℂ) (f : X F → ℂ) (hf : IsGammaTest F Γ f) :
    IsGammaTest F Γ (c • f) := by
  rcases hf with ⟨hInv, hSmooth, hCompact⟩
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ z
    change c * f ((γ : SL(2,𝓞 F)) • z) = c * f z
    rw [hInv γ hγ z]
  · change ContDiffOn ℝ ∞ (fun p => c • f (ptX F p)) (posSet F)
    exact hSmooth.const_smul c
  · rcases hCompact with ⟨K, hK, hSupp⟩
    refine ⟨K, hK, ?_⟩
    intro z hz
    have hfz : f z ≠ 0 := by
      intro hzero
      simp [hzero] at hz
    exact hSupp hfz

def energyAux_t2_gammaTestSubmodule (Γ : Subgroup SL(2,𝓞 F)) :
    Submodule ℂ (X F → ℂ) where
  carrier := {f | IsGammaTest F Γ f}
  zero_mem' := energyAux_t2_gammaTest_zero Γ
  add_mem' := by
    intro f g hf hg
    exact energyAux_t2_gammaTest_add Γ f g hf hg
  smul_mem' := by
    intro c f hf
    exact energyAux_t2_gammaTest_smul Γ c f hf

theorem energyAux_t2_chartEquiv :
    ∃ e : {p : Coord F // p ∈ posSet F} ≃ₜ X F,
      (∀ p, e p = ptX F p.1) ∧ (∀ z, (e.symm z).1 = coordsX F z) := by
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hcoords⟩
  exact hcoords

theorem energyAux_t2_coordinate_bump (C : Set (Coord F)) (hC : IsCompact C)
    (hCpos : C ⊆ posSet F) :
    ∃ φ : Coord F → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ posSet F ∧
      (∀ p, 0 ≤ φ p) ∧ IsOpen {p | 0 < φ p} ∧ C ⊆ {p | 0 < φ p} := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  have hposOpen : IsOpen (posSet F) := by
    rw [show posSet F = ⋂ w : InfinitePlace F, {p : Coord F | 0 < (p w).2} by
      ext p
      simp [posSet]]
    exact isOpen_iInter_of_finite fun w => by
      have hcont : Continuous (fun p : Coord F => (p w).2) := by fun_prop
      exact isOpen_lt continuous_const hcont
  let ι := {p : Coord F // p ∈ C}
  let b : ι → Coord F → ℝ := fun p =>
    Classical.choose (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hposOpen.mem_nhds (hCpos p.2)))
  have hb (p : ι) :
      tsupport (b p) ⊆ posSet F ∧ HasCompactSupport (b p) ∧
        ContDiff ℝ ∞ (b p) ∧ Set.range (b p) ⊆ Set.Icc 0 1 ∧ b p p.1 = 1 := by
    exact Classical.choose_spec (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hposOpen.mem_nhds (hCpos p.2)))
  let U : ι → Set (Coord F) := fun p => {x | 0 < b p x}
  have hUopen (p : ι) : IsOpen (U p) := by
    exact isOpen_lt continuous_const (hb p).2.2.1.continuous
  have hcover : C ⊆ ⋃ p : ι, U p := by
    intro x hx
    let p : ι := ⟨x, hx⟩
    refine Set.mem_iUnion.2 ⟨p, ?_⟩
    change 0 < b p x
    rw [hb p |>.2.2.2.2]
    norm_num
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover U hUopen hcover
  let φ : Coord F → ℝ := fun x => ∑ i ∈ t, b i x
  have hφdiff : ContDiff ℝ ∞ φ := by
    change ContDiff ℝ ∞ (fun x => ∑ i ∈ t, b i x)
    exact ContDiff.sum fun i hi => (hb i).2.2.1
  have hsumCompact : ∀ s : Finset ι, IsCompact (⋃ i ∈ s, tsupport (b i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isCompact_empty
    | @insert i s hi ih =>
        simpa [Finset.biUnion_insert, hi] using (hb i).2.1.union ih
  have hsumSupport : ∀ s : Finset ι,
      Function.support (fun x => ∑ i ∈ s, b i x) ⊆ ⋃ i ∈ s, tsupport (b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Function.support]
    | @insert i s hi ih =>
        intro x hx
        have hnot : b i x ≠ 0 ∨ (∑ j ∈ s, b j x) ≠ 0 := by
          by_contra h
          simp only [not_or, not_ne_iff] at h
          simp [h.1, h.2] at hx
        rcases hnot with hxi | hxs
        · exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2
            ⟨Finset.mem_insert_self i s, subset_tsupport _ hxi⟩⟩
        · rcases Set.mem_iUnion.1 (ih hxs) with ⟨j, hj⟩
          rcases Set.mem_iUnion.1 hj with ⟨hjmem, hjx⟩
          exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2
            ⟨Finset.mem_insert_of_mem hjmem, hjx⟩⟩
  have hsumSupportT : Function.support φ ⊆ ⋃ i ∈ t, tsupport (b i) := by
    simpa [φ] using hsumSupport t
  have hclosed : IsClosed (⋃ i ∈ t, tsupport (b i)) :=
    isClosed_biUnion_finset fun i hi => isClosed_tsupport _
  have htsupportUnion : tsupport φ ⊆ ⋃ i ∈ t, tsupport (b i) :=
    closure_minimal hsumSupportT hclosed
  have hφcompact : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    exact (hsumCompact t).of_isClosed_subset (isClosed_tsupport _) htsupportUnion
  have hφsupport : tsupport φ ⊆ posSet F := by
    refine htsupportUnion.trans ?_
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    rcases Set.mem_iUnion.1 hi with ⟨hit, hix⟩
    exact (hb i).1 hix
  have hnonneg (i : ι) (x : Coord F) : 0 ≤ b i x := by
    exact ((hb i).2.2.2.1 ⟨x, rfl⟩).1
  have hpositive (x : Coord F) (hx : x ∈ C) : 0 < φ x := by
    have hxcover := ht hx
    rcases Set.mem_iUnion.1 hxcover with ⟨i, hi⟩
    rcases Set.mem_iUnion.1 hi with ⟨hit, hix⟩
    have hiPos : 0 < b i x := by
      change 0 < b i x at hix
      exact hix
    unfold φ
    exact Finset.sum_pos' (fun j hj => hnonneg j x) ⟨i, hit, hiPos⟩
  refine ⟨φ, hφdiff, hφcompact, hφsupport, ?_, ?_, ?_⟩
  · intro x
    unfold φ
    exact Finset.sum_nonneg fun i hi => hnonneg i x
  · exact isOpen_lt continuous_const hφdiff.continuous
  · intro x hx
    exact hpositive x hx


end ArtinPrimitiveRoots.A1.Spec
