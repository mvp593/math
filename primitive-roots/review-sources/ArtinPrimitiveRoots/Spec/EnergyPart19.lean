import ArtinPrimitiveRoots.Spec.EnergyPart18

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_placeGradInner_continuous (w : InfinitePlace F)
    (f g : X F → ℂ) (hf : IsSmoothX F f) (hg : IsSmoothX F g) :
    Continuous (placeGradInner F w f g) := by
  have h1 (j : Fin 3) : Continuous (fun z => placeGradient F w f z j) :=
    energyAux_t3_placeGradient_continuous w f hf j
  have h2 (j : Fin 3) : Continuous (fun z => placeGradient F w g z j) :=
    energyAux_t3_placeGradient_continuous w g hg j
  unfold placeGradInner
  exact continuous_finset_sum _ fun j hj =>
    (continuous_star.comp (h1 j)).mul (h2 j)

theorem energyAux_t3_placeGradBilinear_continuous (w : InfinitePlace F)
    (f g : X F → ℂ) (hf : IsSmoothX F f) (hg : IsSmoothX F g) :
    Continuous (placeGradBilinear F w f g) := by
  have h1 (j : Fin 3) : Continuous (fun z => placeGradient F w f z j) :=
    energyAux_t3_placeGradient_continuous w f hf j
  have h2 (j : Fin 3) : Continuous (fun z => placeGradient F w g z j) :=
    energyAux_t3_placeGradient_continuous w g hg j
  unfold placeGradBilinear
  exact continuous_finset_sum _ fun j hj => (h1 j).mul (h2 j)

theorem energyAux_t3_partialLap_continuous (w : InfinitePlace F) (f : X F → ℂ)
    (hf : IsSmoothX F f) : Continuous (partialLap F w f) := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, hcoordPt, _, _, _, _, _⟩
  have hposOpen := energyAux_t2_posSet_open (F := F)
  let q : Coord F → ℂ := fun p => f (ptX F p)
  have hfcoord : ContDiffOn ℝ ∞ q (posSet F) := hf
  have hfd : ContinuousOn (fderiv ℝ q) (posSet F) :=
    hfcoord.continuousOn_fderiv_of_isOpen hposOpen (by norm_num)
  have hderivCD : ContDiffOn ℝ ∞ (fderiv ℝ q) (posSet F) :=
    hfcoord.fderiv_of_isOpen hposOpen (by norm_num)
  have hsecond : ContinuousOn (fderiv ℝ (fderiv ℝ q)) (posSet F) :=
    hderivCD.continuousOn_fderiv_of_isOpen hposOpen (by norm_num)
  let e1 : Coord F := Pi.single w ((1 : ℂ), (0 : ℝ))
  let e2 : Coord F := Pi.single w (Complex.I, (0 : ℝ))
  let e3 : Coord F := Pi.single w ((0 : ℂ), (1 : ℝ))
  have hfirstEval (v : Coord F) :
      ContinuousOn (fun p => fderiv ℝ q p v) (posSet F) := by
    exact hfd.clm_apply continuousOn_const
  have hsecondEval (v u : Coord F) :
      ContinuousOn (fun p => iteratedFDeriv ℝ 2 q p ![v, u]) (posSet F) := by
    have hEvalV : ContinuousOn
        (fun p => fderiv ℝ (fderiv ℝ q) p v) (posSet F) :=
      hsecond.clm_apply continuousOn_const
    have hEvalVU : ContinuousOn
        (fun p => fderiv ℝ (fderiv ℝ q) p v u) (posSet F) :=
      hEvalV.clm_apply continuousOn_const
    apply hEvalVU.congr
    intro p hp
    change iteratedFDeriv ℝ 2 q p ![v, u] = fderiv ℝ (fderiv ℝ q) p v u
    simp [iteratedFDeriv_two_apply]
  have hy : ContinuousOn (fun p : Coord F => ((p w).2 : ℂ)) (posSet F) := by
    fun_prop
  have hformula : ∀ p : Coord F, p ∈ posSet F →
      partialLap F w f (ptX F p) =
      ((p w).2 : ℂ) * fderiv ℝ q p e3 - ((p w).2 : ℂ) ^ 2 *
        (iteratedFDeriv ℝ 2 q p ![e1, e1] + iteratedFDeriv ℝ 2 q p ![e2, e2] +
          iteratedFDeriv ℝ 2 q p ![e3, e3]) := by
    intro p hp
    have hcoords := hcoordPt p hp
    simp [partialLap, q, hcoords, e1, e2, e3, Function.comp_def]
  have hcoord : ContinuousOn
      (fun p : Coord F => partialLap F w f (ptX F p)) (posSet F) := by
    have hsum : ContinuousOn
        (fun p => iteratedFDeriv ℝ 2 q p ![e1, e1] +
          iteratedFDeriv ℝ 2 q p ![e2, e2] + iteratedFDeriv ℝ 2 q p ![e3, e3])
        (posSet F) := by
      exact ((hsecondEval e1 e1).add (hsecondEval e2 e2)).add (hsecondEval e3 e3)
    have hp : ContinuousOn
        (fun p => ((p w).2 : ℂ) * fderiv ℝ q p e3) (posSet F) :=
      hy.mul (hfirstEval e3)
    have hq : ContinuousOn
        (fun p => ((p w).2 : ℂ) ^ 2 *
          (iteratedFDeriv ℝ 2 q p ![e1, e1] + iteratedFDeriv ℝ 2 q p ![e2, e2] +
            iteratedFDeriv ℝ 2 q p ![e3, e3])) (posSet F) :=
      (hy.pow 2).mul hsum
    apply (hp.sub hq).congr
    intro p hp
    exact hformula p hp
  let Pos := {p : Coord F // p ∈ posSet F}
  have hcoordPos : Continuous
      (fun p : Pos => partialLap F w f (ptX F p.1)) := by
    apply continuousOn_univ.mp
    exact hcoord.comp continuous_subtype_val.continuousOn
      (by intro p hp; exact p.property)
  have hchart : Continuous (fun p : Pos => partialLap F w f (e p)) := by
    convert hcoordPos using 1
    funext p
    rw [hept]
  have hfactor : partialLap F w f =
      (fun p : Pos => partialLap F w f (e p)) ∘ e.symm := by
    funext z
    simp
  rw [hfactor]
  exact hchart.comp e.symm.continuous

theorem energyAux_t3_placeGradient_zero_of_not_compact (w : InfinitePlace F)
    (ψ : X F → ℝ) (K : Set (X F)) (hK : IsCompact K)
    (hψsupport : {z | (ψ z : ℂ) ≠ 0} ⊆ K) {z : X F} (hz : z ∉ K) :
    placeGradient F w (fun x => (ψ x : ℂ)) z = 0 := by
  classical
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  have hKclosed := energyAux_t2_compact_isClosed hK
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' Kᶜ
  have hVopen : IsOpen V := hKclosed.isOpen_compl.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hWopen : IsOpen W := (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hVopen
  let p : Pos := e.symm z
  have hpV : p ∈ V := by
    change e p ∉ K
    simpa [p] using hz
  have hpW : p.1 ∈ W := ⟨p, hpV, rfl⟩
  have hcoordEventually : (fun q : Coord F => (ψ (ptX F q) : ℂ)) =ᶠ[𝓝 p.1] 0 := by
    filter_upwards [hWopen.mem_nhds hpW] with q hq
    rcases hq with ⟨q', hq', hqq'⟩
    have hzero : (ψ (e q') : ℂ) = 0 := by
      by_contra hne
      exact hq' (hψsupport hne)
    rw [← hqq', ← hept q']
    exact hzero
  have hpcoord : p.1 = coordsX F z := hecoords z
  have hcoordEventually' :
      (fun q : Coord F => (ψ (ptX F q) : ℂ)) =ᶠ[𝓝 (coordsX F z)] 0 := by
    rw [← hpcoord]
    exact hcoordEventually
  have hderiv : fderiv ℝ (fun q : Coord F => (ψ (ptX F q) : ℂ)) (coordsX F z) = 0 := by
    rw [hcoordEventually'.fderiv_eq]
    simp
  have hderiv' : fderiv ℝ ((fun x => (ψ x : ℂ)) ∘ ptX F) (coordsX F z) = 0 := by
    simpa [Function.comp_def] using hderiv
  ext j
  simp [placeGradient, hderiv']


end ArtinPrimitiveRoots.A1.Spec
