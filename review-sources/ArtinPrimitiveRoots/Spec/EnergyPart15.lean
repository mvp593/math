import ArtinPrimitiveRoots.Spec.EnergyPart14

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_fullGradient_zero_of_not_saturated
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (K : Set (X F))
    (f : X F → ℂ) (hf : IsSmoothX F f)
    (hfsupport : {z | f z ≠ 0} ⊆ orbitSaturation F Γ K)
    (hclosed : IsClosed (orbitSaturation F Γ K)) {z : X F}
    (hz : z ∉ orbitSaturation F Γ K) : fullGradient F f z = 0 := by
  classical
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' (orbitSaturation F Γ K)ᶜ
  have hVopen : IsOpen V := hclosed.isOpen_compl.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hWopen : IsOpen W := by
    change IsOpen (Subtype.val '' V)
    exact (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hVopen
  let p : Pos := e.symm z
  have hpV : p ∈ V := by
    change e p ∉ orbitSaturation F Γ K
    simpa [p] using hz
  have hpW : p.1 ∈ W := ⟨p, hpV, rfl⟩
  have hcoordEventually : (fun q : Coord F => f (ptX F q)) =ᶠ[𝓝 p.1] 0 := by
    filter_upwards [hWopen.mem_nhds hpW] with q hq
    rcases hq with ⟨q', hq', hqeq⟩
    have hnot : e q' ∉ orbitSaturation F Γ K := by
      change q' ∈ V at hq'
      simpa [V] using hq'
    have hzero : f (e q') = 0 := by
      by_contra hne
      exact hnot (hfsupport hne)
    rw [← hqeq, ← hept q']
    exact hzero
  have hpcoord : p.1 = coordsX F z := hecoords z
  have hcoordEventually' : (fun q : Coord F => f (ptX F q)) =ᶠ[𝓝 (coordsX F z)] 0 := by
    rw [← hpcoord]
    exact hcoordEventually
  have hderiv : fderiv ℝ (fun q : Coord F => f (ptX F q)) (coordsX F z) = 0 := by
    rw [hcoordEventually'.fderiv_eq]
    simp
  have hderiv' : fderiv ℝ (f ∘ ptX F) (coordsX F z) = 0 := by
    simpa only [Function.comp_def] using hderiv
  ext wj
  simp [fullGradient, placeGradient, hderiv']

theorem energyAux_t2_test_gradient_memLp (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (f : X F → ℂ) (hf : IsGammaTest F Γ f) :
    MemLp (fullGradient F f) 2 ((volX F).restrict D) := by
  classical
  obtain ⟨K, hK, hfsupport⟩ := hf.2.2
  let E : X F → ℝ := fun z => totalGradNormSq F f z
  have hgradcont : Continuous (fullGradient F f) := energyAux_t2_fullGradient_continuous f hf.2.1
  have hEcont : Continuous E := by
    convert hgradcont.norm.pow 2 using 1
    funext z
    exact (energyAux_t2_fullGradient_norm_sq f z).symm
  have hEnonneg : ∀ z, 0 ≤ E z := by
    intro z
    change 0 ≤ totalGradNormSq F f z
    rw [← energyAux_t2_fullGradient_norm_sq]
    exact sq_nonneg _
  have hEinv : ∀ γ ∈ Γ, ∀ z, E ((γ : SL(2,𝓞 F)) • z) = E z := by
    intro γ hγ z
    let g : InfinitePlace F → SL(2,ℂ) :=
      toInf F (toSLF F (γ : SL(2,𝓞 F)))
    have hact (x : X F) : actAtPlaces F g x =
        (γ : SL(2,𝓞 F)) • x := rfl
    have hcomp : (fun x => f (actAtPlaces F g x)) = f := by
      funext x
      rw [hact]
      exact hf.1 γ hγ x
    have hG4 := (G4_energy g f f hf.2.1 hf.2.1).2.1 z
    have hG : E z = E (actAtPlaces F g z) := by
      simpa only [E, hcomp] using hG4
    rw [← hact z]
    exact hG.symm
  have hclosed := energyAux_t2_orbitSaturation_closed Γ K hK
  have hEsupport : {z | E z ≠ 0} ⊆ orbitSaturation F Γ K := by
    intro z hz
    by_contra hnot
    have hgradzero := energyAux_t2_fullGradient_zero_of_not_saturated Γ K f hf.2.1
      hfsupport hclosed hnot
    have hEzero : E z = 0 := by
      change totalGradNormSq F f z = 0
      rw [← energyAux_t2_fullGradient_norm_sq]
      simp [hgradzero]
    exact hz hEzero
  have hEint : Integrable E ((volX F).restrict D) :=
    energyAux_t2_invariant_energy_integrable Γ D hD K hK E hEcont hEnonneg hEinv hEsupport
  have hgradAesm : AEStronglyMeasurable (fullGradient F f) ((volX F).restrict D) :=
    energyAux_t2_continuous_aestronglyMeasurable (fullGradient F f) hgradcont ((volX F).restrict D)
  apply (memLp_two_iff_integrable_sq_norm hgradAesm).2
  simpa only [E, energyAux_t2_fullGradient_norm_sq] using hEint

theorem energyAux_t2_fullGradient_add (f g : X F → ℂ)
    (hf : IsSmoothX F f) (hg : IsSmoothX F g) (z : X F) :
    fullGradient F (f + g) z = fullGradient F f z + fullGradient F g z := by
  classical
  obtain ⟨e, _, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  have hp : coordsX F z ∈ posSet F := by
    rw [← hecoords z]
    exact (e.symm z).property
  have hposOpen := energyAux_t2_posSet_open (F := F)
  have hfdiff : DifferentiableAt ℝ (fun p : Coord F => f (ptX F p)) (coordsX F z) :=
    hf.differentiableOn (by norm_num) |>.differentiableAt (hposOpen.mem_nhds hp)
  have hgdiff : DifferentiableAt ℝ (fun p : Coord F => g (ptX F p)) (coordsX F z) :=
    hg.differentiableOn (by norm_num) |>.differentiableAt (hposOpen.mem_nhds hp)
  have hfun : (f + g) ∘ ptX F =
      (fun p : Coord F => f (ptX F p)) + (fun p => g (ptX F p)) := by
    funext p
    rfl
  have hderiv := fderiv_add hfdiff hgdiff
  ext wj
  change ((coordsX F z wj.1).2 : ℂ) *
      (fderiv ℝ ((fun p : Coord F => f (ptX F p)) +
        (fun p => g (ptX F p))) (coordsX F z)) (placeDirection F wj.1 wj.2) = _
  rw [hderiv]
  simp [fullGradient, placeGradient, PiLp.coe_symm_continuousLinearEquiv,
    Function.comp_def]
  ring


end ArtinPrimitiveRoots.A1.Spec
