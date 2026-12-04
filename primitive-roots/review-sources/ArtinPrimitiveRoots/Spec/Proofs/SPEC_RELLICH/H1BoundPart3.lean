import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart2

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem rellichH1Aux_rellich_chart_integral_eq
    (hvol : ∀ g : X F → ℝ, Integrable g (volX F) →
      ∫ z, g z ∂(volX F) =
        ∫ q, g (ptX F q) * (∏ w, (((q w).2 ^ 3)⁻¹))
          ∂(volume.restrict (posSet F)))
    (gX : X F → ℝ) (gP : RellichCoord F → ℝ)
    (hpoint : ∀ q, q ∈ posSet F →
      gX (ptX F q) * (∏ w, (((q w).2 ^ 3)⁻¹)) =
        gP (rellichH1Aux_rellichFromCoord (F := F) q))
    (hsupp : Function.support gP ⊆ rellichPosSet F)
    (hintX : Integrable gX (volX F))
    (hintP : Integrable gP (volume : Measure (RellichCoord F))) :
    ∫ p, gP p ∂(volume : Measure (RellichCoord F)) = ∫ z, gX z ∂(volX F) := by
  have hInd : (rellichPosSet F).indicator gP = gP := by
    funext p
    by_cases hp : p ∈ rellichPosSet F
    · simp [hp]
    · have hp0 : gP p = 0 := by
        by_contra hne
        exact hp (hsupp hne)
      simp [hp, hp0]
  have hCoord :
      (fun q => (posSet F).indicator
        (fun q => gX (ptX F q) * (∏ w, (((q w).2 ^ 3)⁻¹))) q) =
      (fun q => (rellichPosSet F).indicator gP (rellichH1Aux_rellichCoordEquiv (F := F) q)) := by
    funext q
    by_cases hq : q ∈ posSet F
    · have hp : rellichH1Aux_rellichCoordEquiv (F := F) q ∈ rellichPosSet F :=
        (rellichH1Aux_rellichCoordEquiv_pos_iff (F := F) q).2 hq
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hp,
        rellichH1Aux_rellichCoordEquiv_apply]
      exact hpoint q hq
    · have hp : rellichH1Aux_rellichCoordEquiv (F := F) q ∉ rellichPosSet F := by
        intro hp
        exact hq ((rellichH1Aux_rellichCoordEquiv_pos_iff (F := F) q).1 hp)
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hp]
  have hG3 := hvol gX hintX
  have hPosOpen : IsOpen (posSet F) := by
    rw [show posSet F = ⋂ w : InfinitePlace F,
        {q : Coord F | 0 < (q w).2} by
      ext q
      simp [posSet]]
    exact isOpen_iInter_of_finite fun w => by
      have hcoord : Continuous (fun q : Coord F => (q w).2) := by fun_prop
      exact isOpen_Ioi.preimage hcoord
  calc
    ∫ p, gP p ∂(volume : Measure (RellichCoord F)) =
        ∫ p, (rellichPosSet F).indicator gP p ∂(volume : Measure (RellichCoord F)) := by
      rw [hInd]
    _ = ∫ q, (rellichPosSet F).indicator gP (rellichH1Aux_rellichCoordEquiv (F := F) q)
          ∂(volume : Measure (Coord F)) :=
      (rellichH1Aux_rellichCoord_measurePreserving (F := F)).integral_comp' _ |>.symm
    _ = ∫ q, (posSet F).indicator
          (fun q => gX (ptX F q) * (∏ w, (((q w).2 ^ 3)⁻¹))) q
          ∂(volume : Measure (Coord F)) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => (congrFun hCoord q).symm)
    _ = ∫ q, gX (ptX F q) * (∏ w, (((q w).2 ^ 3)⁻¹))
          ∂(volume.restrict (posSet F)) := by
      rw [← integral_indicator hPosOpen.measurableSet]
    _ = ∫ z, gX z ∂(volX F) := hG3.symm


end ArtinPrimitiveRoots.A1.Spec
