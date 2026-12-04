import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart6

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem rellichH1Aux_rellichLocalized_component_fderiv
    (ψ : X F → ℝ) (f : X F → ℂ) (T : ℂ →L[ℝ] ℝ)
    (hPosOpen : IsOpen (posSet F)) (hRellichPosOpen : IsOpen (rellichPosSet F))
    (hψsmooth : IsSmoothRealX F ψ)
    (hfsmooth : IsSmoothX F f)
    (p : RellichCoord F) (hp : p ∈ rellichPosSet F)
    (w : InfinitePlace F) (j : Fin 3) :
    fderiv ℝ (fun x => T (rellichLocalized F ψ f x)) p
        (EuclideanSpace.single (w, j) (1 : ℝ)) =
      fderiv ℝ (fun q => ψ (ptX F q)) (rellichToCoord F p)
          (placeDirection F w j) * T (f (ptX F (rellichToCoord F p))) +
      ψ (ptX F (rellichToCoord F p)) *
        T (fderiv ℝ (fun q => f (ptX F q)) (rellichToCoord F p)
          (placeDirection F w j)) := by
  let L := rellichH1Aux_rellichCoordToCoordLinear (F := F)
  let ψc : Coord F → ℝ := fun q => ψ (ptX F q)
  let fc : Coord F → ℂ := fun q => f (ptX F q)
  let A : RellichCoord F → ℝ := ψc ∘ L
  let B : RellichCoord F → ℝ := fun x => T (fc (L x))
  let U : RellichCoord F → ℝ := fun x => T (rellichLocalized F ψ f x)
  have hq : rellichToCoord F p ∈ posSet F := by
    change ∀ v, 0 < (rellichToCoord F p v).2
    intro v
    simpa [rellichToCoord] using hp v
  have hψD : DifferentiableAt ℝ ψc (rellichToCoord F p) :=
    (hψsmooth.contDiffAt (hPosOpen.mem_nhds hq)).differentiableAt (by simp)
  have hfD : DifferentiableAt ℝ fc (rellichToCoord F p) :=
    (hfsmooth.contDiffAt (hPosOpen.mem_nhds hq)).differentiableAt (by simp)
  have hLD : DifferentiableAt ℝ L p := L.differentiableAt
  have hTD : DifferentiableAt ℝ (fun q => T (fc q)) (rellichToCoord F p) :=
    T.differentiableAt.comp _ hfD
  have hAD : DifferentiableAt ℝ A p := hψD.comp _ hLD
  have hBD : DifferentiableAt ℝ B p := hTD.comp _ hLD
  have hEqOn : Set.EqOn U (A * B) (rellichPosSet F) := by
    intro x hx
    change T (rellichLocalized F ψ f x) =
      ψ (ptX F (rellichToCoord F x)) * T (f (ptX F (rellichToCoord F x)))
    simp only [rellichLocalized, if_pos hx]
    change T ((ψ (ptX F (rellichToCoord F x)) : ℂ) *
        f (ptX F (rellichToCoord F x))) =
      ψ (ptX F (rellichToCoord F x)) *
        T (f (ptX F (rellichToCoord F x)))
    let a := ψ (ptX F (rellichToCoord F x))
    let z := f (ptX F (rellichToCoord F x))
    calc
      T ((a : ℂ) * z) = T ((a : ℝ) • z) := by
        congr 1
      _ = (a : ℝ) • T z := map_smul T a z
      _ = a * T z := rfl
  have hEq : U =ᶠ[𝓝 p] A * B := by
    filter_upwards [hRellichPosOpen.mem_nhds hp] with x hx
    exact hEqOn hx
  have hLvalue : L p = rellichToCoord F p := rfl
  have hLderiv : fderiv ℝ (⇑L) p = L := L.hasFDerivAt.fderiv
  have hAderiv (v : RellichCoord F) :
      fderiv ℝ A p v = fderiv ℝ ψc (rellichToCoord F p) (L v) := by
    rw [show A = ψc ∘ L by rfl,
      fderiv_comp (f := L) (g := ψc) p hψD hLD]
    rw [ContinuousLinearMap.comp_apply, hLderiv, hLvalue]
  have hTfcDeriv : ∀ v : Coord F,
      fderiv ℝ (fun q => T (fc q)) (rellichToCoord F p) v =
        T (fderiv ℝ fc (rellichToCoord F p) v) := by
    intro v
    rw [show (fun q => T (fc q)) = T ∘ fc by rfl,
      fderiv_comp (f := fc) (g := T) (rellichToCoord F p) T.differentiableAt hfD]
    rw [ContinuousLinearMap.comp_apply,
      T.hasFDerivAt.fderiv]
  have hBderiv (v : RellichCoord F) :
      fderiv ℝ B p v = T (fderiv ℝ fc (rellichToCoord F p) (L v)) := by
    rw [show B = (fun q => T (fc q)) ∘ L by rfl,
      fderiv_comp (f := L) (g := fun q => T (fc q)) p hTD hLD]
    rw [ContinuousLinearMap.comp_apply, hLderiv, hLvalue, hTfcDeriv]
  have hprod := fderiv_mul hAD hBD
  rw [hEq.fderiv_eq, hprod]
  have hdir := rellichH1Aux_rellichCoordToCoordLinear_single (F := F) w j
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [hAderiv, hBderiv, hdir]
  simp [A, B, ψc, fc, L, rellichH1Aux_rellichCoordToCoordLinear, hLvalue]
  ring


end ArtinPrimitiveRoots.A1.Spec
