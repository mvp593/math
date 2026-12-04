import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart3

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem rellichH1Aux_rellichPosSet_isOpen : IsOpen (rellichPosSet F) := by
  rw [show rellichPosSet F = ⋂ w : InfinitePlace F,
      {p : RellichCoord F | 0 < p (w, 2)} by
    ext p
    simp [rellichPosSet]]
  exact isOpen_iInter_of_finite fun w => by
    have hcoord : Continuous (fun p : RellichCoord F => p (w, 2)) := by fun_prop
    exact isOpen_Ioi.preimage hcoord

theorem rellichH1Aux_rellichCoordPosSet_isOpen : IsOpen (posSet F) := by
  rw [show posSet F = ⋂ w : InfinitePlace F,
      {q : Coord F | 0 < (q w).2} by
    ext q
    simp [posSet]]
  exact isOpen_iInter_of_finite fun w => by
    have hcoord : Continuous (fun q : Coord F => (q w).2) := by fun_prop
    exact isOpen_Ioi.preimage hcoord

theorem rellichH1Aux_rellichLocalized_component_value
    (ψ : X F → ℝ) (f : X F → ℂ) (T : ℂ →L[ℝ] ℝ)
    (q : Coord F) (hq : q ∈ posSet F) :
    T (rellichLocalized F ψ f (rellichH1Aux_rellichFromCoord (F := F) q)) =
      ψ (ptX F q) * T (f (ptX F q)) := by
  have hp := rellichH1Aux_rellichFromCoord_mem_posSet (F := F) q hq
  rw [rellichLocalized, if_pos hp, rellichH1Aux_rellichToCoord_fromCoord (F := F) q hq]
  calc
    T ((ψ (ptX F q) : ℂ) * f (ptX F q)) =
        T ((ψ (ptX F q) : ℝ) • f (ptX F q)) := by
      congr 1
    _ = (ψ (ptX F q) : ℝ) • T (f (ptX F q)) := map_smul T _ _
    _ = ψ (ptX F q) * T (f (ptX F q)) := rfl

theorem rellichH1Aux_rellichLocalized_component_on_pos
    (ψ : X F → ℝ) (f : X F → ℂ) (T : ℂ →L[ℝ] ℝ)
    (p : RellichCoord F) (hp : p ∈ rellichPosSet F) :
    T (rellichLocalized F ψ f p) =
      ψ (ptX F (rellichToCoord F p)) * T (f (ptX F (rellichToCoord F p))) := by
  rw [rellichLocalized, if_pos hp]
  calc
    T ((ψ (ptX F (rellichToCoord F p) : X F) : ℂ) *
        f (ptX F (rellichToCoord F p))) =
        T ((ψ (ptX F (rellichToCoord F p)) : ℝ) •
          f (ptX F (rellichToCoord F p))) := by
      congr 1
    _ = (ψ (ptX F (rellichToCoord F p)) : ℝ) •
        T (f (ptX F (rellichToCoord F p))) := map_smul T _ _
    _ = ψ (ptX F (rellichToCoord F p)) * T (f (ptX F (rellichToCoord F p))) := rfl

theorem rellichH1Aux_rellichLocalized_component_support_subset
    (ψ : X F → ℝ) (f : X F → ℂ) (T : ℂ →L[ℝ] ℝ)
    (K : Set (X F)) (hψK : ∀ z, ψ z ≠ 0 → z ∈ K)
    (hcoordPt : ∀ q, q ∈ posSet F → coordsX F (ptX F q) = q) :
    Function.support (fun p => T (rellichLocalized F ψ f p)) ⊆
      rellichH1Aux_rellichFromCoord (F := F) '' (coordsX F '' K) := by
  intro p hp
  change T (rellichLocalized F ψ f p) ≠ 0 at hp
  by_cases hpos : p ∈ rellichPosSet F
  · let z := ptX F (rellichToCoord F p)
    have hψnz : ψ z ≠ 0 := by
      by_contra hz
      apply hp
      simp [z, rellichLocalized, hpos, hz]
    have hzK : z ∈ K := hψK z hψnz
    have hqpos : rellichToCoord F p ∈ posSet F := by
      change ∀ w, 0 < (rellichToCoord F p w).2
      intro w
      simpa [rellichToCoord] using hpos w
    have hcoords : coordsX F z = rellichToCoord F p := hcoordPt _ hqpos
    refine ⟨coordsX F z, ⟨z, hzK, rfl⟩, ?_⟩
    rw [hcoords]
    exact rellichH1Aux_rellichFromCoord_toCoord (F := F) p
  · have hz : rellichLocalized F ψ f p = 0 := by
      simp [rellichLocalized, hpos]
    simp [hz] at hp

theorem rellichH1Aux_rellichLp_norm_eq_sqrt_integral
    {α G : Type*} [MeasureSpace α] [NormedAddCommGroup G]
    (u : Lp G 2 (volume : Measure α)) :
    ‖u‖ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂(volume : Measure α)) := by
  calc
    ‖u‖ = lpNorm (u : α → G) 2 (volume : Measure α) := by
      rw [Lp.norm_def, toReal_eLpNorm]
    _ = (∫ x, ‖u x‖ ^ (2 : ℝ) ∂(volume : Measure α)) ^ (2 : ℝ)⁻¹ :=
      lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) (Lp.aestronglyMeasurable u)
    _ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂(volume : Measure α)) := by
      norm_num [Real.sqrt_eq_rpow]

theorem rellichH1Aux_rellichComplexEuclidean_norm_apply_le
    {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) (i : ι) :
    ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j hj => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem rellichH1Aux_rellichEuclidean_grad_apply
    (u : RellichCoord F → ℝ) (p : RellichCoord F) (i : InfinitePlace F × Fin 3) :
    RellichEuclidean.grad u p i =
      fderiv ℝ u p (EuclideanSpace.single i (1 : ℝ)) := by
  change ((InnerProductSpace.toDual ℝ (RellichCoord F)).symm (fderiv ℝ u p)) i = _
  have h := InnerProductSpace.toDual_symm_apply
      (x := EuclideanSpace.single i (1 : ℝ))
      (y := fderiv ℝ u p)
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

theorem rellichH1Aux_rellichNormHeight_ptX
    (hcoordPt : ∀ q, q ∈ posSet F → coordsX F (ptX F q) = q)
    (q : Coord F) (hq : q ∈ posSet F) :
    normHeight F (ptX F q) = ∏ w, (q w).2 := by
  change ∏ w, (coordsX F (ptX F q) w).2 = _
  rw [hcoordPt q hq]

theorem rellichH1Aux_rellichDensity_cancel (q : Coord F) (hq : q ∈ posSet F) :
    (∏ w, (q w).2) ^ 3 * ∏ w, (((q w).2 ^ 3)⁻¹) = 1 := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp [ne_of_gt (hq _)]

theorem rellichH1Aux_rellichEuclidean_grad_support_subset
    (u : RellichCoord F → ℝ) (K : Set (RellichCoord F)) (hK : IsCompact K)
    (hu : Function.support u ⊆ K) :
    Function.support (fun p => RellichEuclidean.grad u p) ⊆ K := by
  intro p hp
  by_contra hpK
  have hts : tsupport u ⊆ K := closure_minimal hu hK.isClosed
  have hpt : p ∉ tsupport u := fun h => hpK (hts h)
  have hzero : u =ᶠ[𝓝 p] 0 :=
    (notMem_tsupport_iff_eventuallyEq (f := u) (x := p)).1 hpt
  have hfd : fderiv ℝ u p = 0 := by
    rw [hzero.fderiv_eq]
    simp
  have hgrad : RellichEuclidean.grad u p = 0 := by
    ext i
    rw [rellichH1Aux_rellichEuclidean_grad_apply, hfd]
    simp
  exact hpK (by simpa [hgrad] using hp)


end ArtinPrimitiveRoots.A1.Spec
