import ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.H1BoundPart5

set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField Matrix MeasureTheory Module Filter Topology
open scoped MatrixGroups ContDiff Classical ENNReal ArtinPrimitiveRoots.A1.Spec.RellichChart
noncomputable section
namespace ArtinPrimitiveRoots.A1.Spec
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

noncomputable def rellichH1Aux_rellichCoordToCoordLinear :
    RellichCoord F →L[ℝ] Coord F where
  toFun := rellichToCoord F
  map_add' := by
    intro p q
    funext w
    apply Prod.ext
    · apply Complex.ext <;> simp [rellichToCoord]
    · simp [rellichToCoord]
  map_smul' := by
    intro a p
    funext w
    apply Prod.ext
    · apply Complex.ext <;> simp [rellichToCoord, smul_eq_mul]
    · simp [rellichToCoord, smul_eq_mul]
  cont := by
    apply continuous_pi
    intro w
    let e0 : RellichCoord F →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : InfinitePlace F × Fin 3 => ℝ) (w, 0)
    let e1 : RellichCoord F →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : InfinitePlace F × Fin 3 => ℝ) (w, 1)
    let e2 : RellichCoord F →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : InfinitePlace F × Fin 3 => ℝ) (w, 2)
    have h0 : Continuous (fun p : RellichCoord F => (p (w, 0) : ℂ)) := by
      change Continuous (fun p => Complex.ofRealCLM (e0 p))
      exact Complex.continuous_ofReal.comp e0.continuous
    have h1 : Continuous (fun p : RellichCoord F => (p (w, 1) : ℂ)) := by
      change Continuous (fun p => Complex.ofRealCLM (e1 p))
      exact Complex.continuous_ofReal.comp e1.continuous
    have h2 : Continuous (fun p : RellichCoord F => p (w, 2)) := by
      change Continuous e2
      exact e2.continuous
    exact (h0.add (continuous_const.mul h1)).prodMk h2

theorem rellichH1Aux_rellichLocalized_component_contDiffOn
    (ψ : X F → ℝ) (f : X F → ℂ) (T : ℂ →L[ℝ] ℝ)
    (hψsmooth : IsSmoothRealX F ψ) (hfsmooth : IsSmoothX F f) :
    ContDiffOn ℝ ∞ (fun p => T (rellichLocalized F ψ f p)) (rellichPosSet F) := by
  let L := rellichH1Aux_rellichCoordToCoordLinear (F := F)
  let ψc : Coord F → ℂ := fun q => (ψ (ptX F q) : ℂ)
  let fc : Coord F → ℂ := fun q => f (ptX F q)
  let ψp : RellichCoord F → ℂ := ψc ∘ L
  let fp : RellichCoord F → ℂ := fc ∘ L
  have hMaps : Set.MapsTo (rellichToCoord F) (rellichPosSet F) (posSet F) := by
    intro p hp
    change ∀ w, 0 < (rellichToCoord F p w).2
    intro w
    simpa [rellichToCoord] using hp w
  have hLcd : ContDiff ℝ ∞ (rellichToCoord F) := by
    change ContDiff ℝ ∞ (fun p => (L p : Coord F))
    exact L.contDiff
  have hψc : ContDiffOn ℝ ∞ ψc (posSet F) := by
    change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ fun q => ψ (ptX F q)) (posSet F)
    exact Complex.ofRealCLM.contDiff.contDiffOn.comp hψsmooth (fun _ _ => Set.mem_univ _)
  have hfcoord : ContDiffOn ℝ ∞ fc (posSet F) := hfsmooth
  have hψp' : ContDiffOn ℝ ∞ ψp (rellichPosSet F) := by
    exact hψc.comp hLcd.contDiffOn hMaps
  have hfp' : ContDiffOn ℝ ∞ fp (rellichPosSet F) := by
    exact hfcoord.comp hLcd.contDiffOn hMaps
  have hprod : ContDiffOn ℝ ∞ (fun p => T (ψp p * fp p)) (rellichPosSet F) :=
    T.contDiff.contDiffOn.comp (hψp'.mul hfp') (fun _ _ => Set.mem_univ _)
  have hEqOn : Set.EqOn (fun p => T (rellichLocalized F ψ f p))
      (fun p => T (ψp p * fp p)) (rellichPosSet F) := by
    intro p hp
    change T (rellichLocalized F ψ f p) = T (ψp p * fp p)
    rw [rellichH1Aux_rellichLocalized_component_on_pos ψ f T p hp]
    symm
    calc
      T ((ψ (ptX F (rellichToCoord F p)) : ℂ) *
          f (ptX F (rellichToCoord F p))) =
          T ((ψ (ptX F (rellichToCoord F p)) : ℝ) •
            f (ptX F (rellichToCoord F p))) := by congr 1 <;> simp
      _ = (ψ (ptX F (rellichToCoord F p)) : ℝ) •
          T (f (ptX F (rellichToCoord F p))) := map_smul T _ _
      _ = ψ (ptX F (rellichToCoord F p)) *
          T (f (ptX F (rellichToCoord F p))) := rfl
  exact hprod.congr hEqOn

theorem rellichH1Aux_rellichCoordToCoordLinear_single (w : InfinitePlace F) (j : Fin 3) :
    rellichH1Aux_rellichCoordToCoordLinear (F := F) (EuclideanSpace.single (w, j) (1 : ℝ)) =
      placeDirection F w j := by
  fin_cases j
  · funext v
    apply Prod.ext
    · apply Complex.ext
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
    · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
        placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
  · funext v
    apply Prod.ext
    · apply Complex.ext
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
    · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
        placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
  · funext v
    apply Prod.ext
    · apply Complex.ext
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
      · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
          placeDirection, EuclideanSpace.single, Pi.single] <;> aesop
    · by_cases hv : v = w <;> simp [hv, eq_comm, rellichH1Aux_rellichCoordToCoordLinear, rellichToCoord,
        placeDirection, EuclideanSpace.single, Pi.single] <;> aesop


end ArtinPrimitiveRoots.A1.Spec
