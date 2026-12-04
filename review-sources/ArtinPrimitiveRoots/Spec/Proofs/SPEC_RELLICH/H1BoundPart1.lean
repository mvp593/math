import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

noncomputable def rellichH1Aux_rellichFiberEquiv :
    (ℂ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm))

theorem rellichH1Aux_rellichFiberEquiv_zero (q : ℂ × ℝ) :
    rellichH1Aux_rellichFiberEquiv q 0 = q.1.re := by
  simp [rellichH1Aux_rellichFiberEquiv, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv, Fin.insertNth_apply_below]

theorem rellichH1Aux_rellichFiberEquiv_one (q : ℂ × ℝ) :
    rellichH1Aux_rellichFiberEquiv q 1 = q.1.im := by
  simp [rellichH1Aux_rellichFiberEquiv, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv, Fin.insertNth_apply_below]

theorem rellichH1Aux_rellichFiberEquiv_two (q : ℂ × ℝ) :
    rellichH1Aux_rellichFiberEquiv q 2 = q.2 := by
  simp [rellichH1Aux_rellichFiberEquiv, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv, Fin.insertNth_apply_same]

theorem rellichH1Aux_rellichFiber_measurePreserving :
    MeasurePreserving rellichH1Aux_rellichFiberEquiv volume volume := by
  have h₁ : MeasurePreserving
      (Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod ℂ ℝ, Measure.volume_eq_prod (ℝ × ℝ) ℝ]
    exact Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id _)
  have h₂ : MeasurePreserving (MeasurableEquiv.prodComm :
      ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × (ℝ × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact MeasureTheory.Measure.measurePreserving_swap
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm)
      volume volume := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    exact (MeasurePreserving.id volume).prod
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have h₄ : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
      volume volume := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def rellichH1Aux_rellichCoordToNestedEquiv :
    Coord F ≃ᵐ (InfinitePlace F → Fin 3 → ℝ) where
  toEquiv :=
    { toFun := fun q w => rellichH1Aux_rellichFiberEquiv (q w)
      invFun := fun p w => rellichH1Aux_rellichFiberEquiv.symm (p w)
      left_inv := by intro q; funext w; exact rellichH1Aux_rellichFiberEquiv.left_inv (q w)
      right_inv := by intro p; funext w; exact rellichH1Aux_rellichFiberEquiv.right_inv (p w) }
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro w
    exact rellichH1Aux_rellichFiberEquiv.measurable.comp (measurable_pi_apply w)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro w
    exact rellichH1Aux_rellichFiberEquiv.symm.measurable.comp (measurable_pi_apply w)

theorem rellichH1Aux_rellichCoordToNested_measurePreserving :
    MeasurePreserving (rellichH1Aux_rellichCoordToNestedEquiv (F := F)) volume volume := by
  have h : MeasurePreserving
      (fun q : Coord F => fun w : InfinitePlace F => rellichH1Aux_rellichFiberEquiv (q w)) volume volume :=
    MeasureTheory.volume_preserving_pi (fun _ : InfinitePlace F => rellichH1Aux_rellichFiber_measurePreserving)
  change MeasurePreserving (fun q : Coord F => fun w : InfinitePlace F =>
    rellichH1Aux_rellichFiberEquiv (q w)) volume volume
  exact h

def rellichH1Aux_rellichProductCurry :
    (InfinitePlace F × Fin 3 → ℝ) ≃ᵐ (InfinitePlace F → Fin 3 → ℝ) where
  toEquiv :=
    { toFun := fun f w j => f (w, j)
      invFun := fun f ij => f ij.1 ij.2
      left_inv := by intro f; funext ij; cases ij; rfl
      right_inv := by intro f; funext w j; rfl }
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro w
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply (w, j)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro ij
    exact (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)

theorem rellichH1Aux_rellichMeasurableSpace_eq :
    RellichChart.rellichMeasurableSpace (ι := InfinitePlace F × Fin 3) =
      WithLp.measurableSpace 2 (InfinitePlace F × Fin 3 → ℝ) := by
  have h₁ : RellichChart.rellichMeasurableSpace
      (ι := InfinitePlace F × Fin 3) =
      borel (EuclideanSpace ℝ (InfinitePlace F × Fin 3)) := rfl
  letI : MeasurableSpace (WithLp 2 (InfinitePlace F × Fin 3 → ℝ)) :=
    WithLp.measurableSpace 2 (InfinitePlace F × Fin 3 → ℝ)
  have h₂ : WithLp.measurableSpace 2 (InfinitePlace F × Fin 3 → ℝ) =
      borel (WithLp 2 (InfinitePlace F × Fin 3 → ℝ)) := by
    letI : BorelSpace (WithLp 2 (InfinitePlace F × Fin 3 → ℝ)) :=
      PiLp.borelSpace (p := 2) (X := fun _ : InfinitePlace F × Fin 3 => ℝ)
    exact BorelSpace.measurable_eq
  exact h₁.trans h₂.symm

noncomputable def rellichH1Aux_rellichToLpMeasurableEquiv :
    (InfinitePlace F × Fin 3 → ℝ) ≃ᵐ RellichCoord F := by
  refine ⟨(WithLp.equiv 2 (InfinitePlace F × Fin 3 → ℝ)).symm, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : InfinitePlace F × Fin 3 => ℝ)).measurable
  · exact (PiLp.continuous_ofLp 2 (fun _ : InfinitePlace F × Fin 3 => ℝ)).measurable

theorem rellichH1Aux_rellichPiCurry_symm_measurePreserving :
    MeasurePreserving (rellichH1Aux_rellichProductCurry (F := F)).symm volume volume := by
  have hpi : Measure.pi (fun _ : (InfinitePlace F × Fin 3) => (volume : Measure ℝ)) =
      Measure.map (rellichH1Aux_rellichProductCurry (F := F)).symm
        (Measure.pi (fun _ : InfinitePlace F => (volume : Measure (Fin 3 → ℝ)))) := by
    apply Measure.pi_eq
    intro s hs
    rw [MeasurableEquiv.map_apply]
    have hpre : (rellichH1Aux_rellichProductCurry (F := F)).symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun w : InfinitePlace F =>
          Set.pi Set.univ (fun j : Fin 3 => s (w, j))) := by
      ext x
      simp [rellichH1Aux_rellichProductCurry, Set.mem_pi]
    rw [hpre]
    simp_rw [volume_pi, Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  constructor
  · exact (rellichH1Aux_rellichProductCurry (F := F)).symm.measurable
  · simpa only [volume_pi] using hpi.symm


end ArtinPrimitiveRoots.A1.Spec
