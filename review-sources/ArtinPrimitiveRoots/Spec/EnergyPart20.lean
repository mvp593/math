import ArtinPrimitiveRoots.Spec.EnergyPart19

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_placeGradient_congr_open (w : InfinitePlace F)
    (f g : X F → ℂ) (U : Set (X F)) (hU : IsOpen U) {z : X F}
    (hz : z ∈ U) (hfg : ∀ x ∈ U, f x = g x) :
    placeGradient F w f z = placeGradient F w g z := by
  classical
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' U
  have hVopen : IsOpen V := hU.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hWopen : IsOpen W := (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hVopen
  let p : Pos := e.symm z
  have hpV : p ∈ V := by
    change e p ∈ U
    simpa [p] using hz
  have hpW : p.1 ∈ W := by
    exact ⟨p, hpV, rfl⟩
  have hcoordEventually : (fun q : Coord F => f (ptX F q)) =ᶠ[𝓝 p.1]
      (fun q => g (ptX F q)) := by
    filter_upwards [hWopen.mem_nhds hpW] with q hq
    rcases hq with ⟨q', hq', hqq'⟩
    have hEq : f (e q') = g (e q') := hfg (e q') hq'
    rw [← hqq', ← hept q']
    exact hEq
  have hpcoord : p.1 = coordsX F z := hecoords z
  have hcoordEventually' : (fun q : Coord F => f (ptX F q)) =ᶠ[𝓝 (coordsX F z)]
      (fun q => g (ptX F q)) := by
    rw [← hpcoord]
    exact hcoordEventually
  have hderiv : fderiv ℝ (fun q : Coord F => f (ptX F q)) (coordsX F z) =
      fderiv ℝ (fun q : Coord F => g (ptX F q)) (coordsX F z) :=
    hcoordEventually'.fderiv_eq
  have hderiv' : fderiv ℝ (f ∘ ptX F) (coordsX F z) =
      fderiv ℝ (g ∘ ptX F) (coordsX F z) := by
    simpa [Function.comp_def] using hderiv
  ext j
  simp only [placeGradient]
  rw [hderiv']

theorem energyAux_t3_ofReal_smooth (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ) :
    IsSmoothX F (fun z => (ψ z : ℂ)) := by
  unfold IsSmoothX IsSmoothRealX at *
  exact ContDiffOn.continuousLinearMap_comp Complex.ofRealCLM hψ

theorem energyAux_t3_periodize_gradInner (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (w : InfinitePlace F) (u : X F → ℂ) (hu : IsSmoothX F u)
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ))) (z : X F) :
    (∑' γ : Γ, placeGradInner F w u
      (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z) =
      placeGradInner F w u (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z := by
  classical
  rcases energyAux_t2_translate_locally_finite Γ ψ hψcompact z with
    ⟨U, hU, hzU, hfinite⟩
  let T := hfinite.toFinset
  have hzero (x : X F) (hx : x ∈ U) (γ : Γ) (hγ : γ ∉ T) :
      ψ ((γ : SL(2,𝓞 F)) • x) = 0 := by
    by_contra hne
    have hmem : γ ∈ {δ : Γ | ∃ y ∈ U,
        ψ ((δ : SL(2,𝓞 F)) • y) ≠ 0} := ⟨x, hx, hne⟩
    exact hγ (by simpa [T] using hmem)
  have hPsum (x : X F) (hx : x ∈ U) :
      energyAux_t2_periodize Γ ψ x = ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • x) := by
    rw [energyAux_t2_periodize]
    exact tsum_eq_sum (s := T) (fun γ hγ => hzero x hx γ hγ)
  have hPsumC (x : X F) (hx : x ∈ U) :
      (energyAux_t2_periodize Γ ψ x : ℂ) = ∑ γ ∈ T,
        (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ) := by
    exact_mod_cast hPsum x hx
  have hsumGradient (j : Fin 3) :
      placeGradient F w (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z j =
        ∑ γ ∈ T, placeGradient F w
          (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z j := by
    obtain ⟨chart, heptChart, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
    let Pos := {p : Coord F // p ∈ posSet F}
    let p : Coord F := coordsX F z
    have hpPos : p ∈ posSet F := by
      dsimp [p]
      rw [← hecoords z]
      exact (chart.symm z).property
    have hpcoord : (chart.symm z).1 = p := hecoords z
    let V : Set Pos := {q | chart q ∈ U}
    have hV : IsOpen V := hU.preimage chart.continuous
    let W : Set (Coord F) := Subtype.val '' V
    have hW : IsOpen W := (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hV
    have hpW : p ∈ W := by
      refine ⟨chart.symm z, ?_, hpcoord⟩
      change chart (chart.symm z) ∈ U
      simpa using hzU
    have hptU : ∀ q ∈ W, ptX F q ∈ U := by
      intro q hq
      rcases hq with ⟨q', hqV, hqq'⟩
      change chart q' ∈ U at hqV
      rw [← hqq', ← heptChart q']
      exact hqV
    have hfunAt : (fun q : Coord F =>
        (energyAux_t2_periodize Γ ψ (ptX F q) : ℂ)) =ᶠ[𝓝 p]
        (fun q => ∑ γ ∈ T,
          (ψ ((γ : SL(2,𝓞 F)) • ptX F q) : ℂ)) := by
      filter_upwards [hW.mem_nhds hpW] with q hq
      exact hPsumC (ptX F q) (hptU q hq)
    have htermsmooth (γ : Γ) : IsSmoothX F
        (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) :=
      energyAux_t3_ofReal_smooth _ (energyAux_t2_translate_smooth Γ γ ψ hψ)
    have hdiff (γ : Γ) (hγ : γ ∈ T) :
        DifferentiableAt ℝ
          (fun q : Coord F => (ψ ((γ : SL(2,𝓞 F)) • ptX F q) : ℂ)) p :=
      energyAux_t3_coord_differentiable _ (htermsmooth γ) hpPos
    have hderiv := fderiv_fun_sum (u := T) hdiff
    have hderivEq : fderiv ℝ (fun q : Coord F =>
        (energyAux_t2_periodize Γ ψ (ptX F q) : ℂ)) p =
        ∑ γ ∈ T, fderiv ℝ
          (fun q : Coord F => (ψ ((γ : SL(2,𝓞 F)) • ptX F q) : ℂ)) p := by
      rw [hfunAt.fderiv_eq, hderiv]
    change ((coordsX F z w).2 : ℂ) *
        fderiv ℝ (fun q : Coord F =>
          (energyAux_t2_periodize Γ ψ (ptX F q) : ℂ)) (coordsX F z)
          (placeDirection F w j) = _
    rw [hderivEq]
    have hEval : (∑ γ ∈ T, fderiv ℝ
        (fun q : Coord F => (ψ ((γ : SL(2,𝓞 F)) • ptX F q) : ℂ)) p)
          (placeDirection F w j) =
        ∑ γ ∈ T, fderiv ℝ
          (fun q : Coord F => (ψ ((γ : SL(2,𝓞 F)) • ptX F q) : ℂ)) p
            (placeDirection F w j) := by simp
    rw [hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    rw [show p = coordsX F z from rfl]
    simp only [placeGradient]
    rfl

  have hinnerFinite :
      placeGradInner F w u (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z =
        ∑ γ ∈ T, placeGradInner F w u
          (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z := by
    unfold placeGradInner
    calc
      _ = ∑ j : Fin 3, ∑ γ ∈ T,
            star (placeGradient F w u z j) *
              placeGradient F w (fun x =>
                (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hsumGradient j]
          simp only [Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
  have hzeroInner (γ : Γ) (hγ : γ ∉ T) :
      placeGradInner F w u
        (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z = 0 := by
    have hcongr := energyAux_t3_placeGradient_congr_open w
      (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) (fun _ => (0 : ℂ))
      U hU hzU (by
        intro x hx
        simp [hzero x hx γ hγ])
    have hgrad : placeGradient F w
        (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z = 0 := by
      have hzeroGrad : placeGradient F w (fun _ => (0 : ℂ)) z = 0 := by
        ext j
        simp [placeGradient, Function.comp_def]
      exact hcongr.trans hzeroGrad
    simp [placeGradInner, hgrad]
  calc
    _ = ∑ γ ∈ T, placeGradInner F w u
          (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z := by
      rw [tsum_eq_sum (s := T) hzeroInner]
    _ = placeGradInner F w u (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z :=
      hinnerFinite.symm


end ArtinPrimitiveRoots.A1.Spec
