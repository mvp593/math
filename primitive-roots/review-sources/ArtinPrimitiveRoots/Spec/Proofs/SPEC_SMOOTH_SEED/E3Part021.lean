import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part020

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_analyticOnNhd_closedSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (f : ℂ → E) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hvals : ∀ z, f z ∈ S) :
    AnalyticOnNhd ℂ (fun z => (⟨f z, hvals z⟩ : S)) Set.univ := by
  letI : CompleteSpace S := hS.completeSpace_coe
  have hdifferentiable : Differentiable ℂ (fun z => (⟨f z, hvals z⟩ : S)) := by
    intro z
    have hfderiv : HasDerivAt f (deriv f z) z :=
      ((hf z (Set.mem_univ z)).differentiableAt).hasDerivAt
    have hderiv_mem : deriv f z ∈ S := by
      apply hS.mem_of_tendsto hfderiv.tendsto_slope
      filter_upwards [] with w
      rw [slope_def_module]
      exact S.smul_mem _ (S.sub_mem (hvals w) (hvals z))
    let g : ℂ → S := fun w => ⟨f w, hvals w⟩
    let d : S := ⟨deriv f z, hderiv_mem⟩
    have hsmallS :
        (fun w => g w - g z - (w - z) • d) =o[𝓝 z] fun w => w - z := by
      have hsmall := hfderiv.isLittleO
      rw [Asymptotics.isLittleO_iff_nat_mul_le] at hsmall ⊢
      intro n
      filter_upwards [hsmall n] with w hw
      simpa [g, d] using hw
    exact (HasDerivAt.of_isLittleO hsmallS).differentiableAt
  exact hdifferentiable.differentiableOn.analyticOnNhd isOpen_univ

def seedAux_supportedTestSubmodule
    (Γ : Subgroup SL(2,𝓞 F)) (K : Set (X F)) :
    Submodule ℂ (testSubmodule F Γ) where
  carrier := {f | {z | (f : X F → ℂ) z ≠ 0} ⊆ orbitSaturation F Γ K}
  zero_mem' := by
    intro z hz
    simp at hz
  add_mem' := by
    intro f g hf hg z hz
    have hfg : (f : X F → ℂ) z ≠ 0 ∨ (g : X F → ℂ) z ≠ 0 := by
      by_contra h
      push_neg at h
      apply hz
      simp [h.1, h.2]
    exact hfg.elim (fun h => hf (by simpa using h)) (fun h => hg (by simpa using h))
  smul_mem' := by
    intro c f hf z hz
    have hne : (f : X F → ℂ) z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hf (by simpa using hne)

theorem seedAux_seedPtX_continuousOn : ContinuousOn (ptX F) (posSet F) := by
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, he, _⟩⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : {p : Coord F // p ∈ posSet F} => ptX F p.1)
  have heq : (fun p : {p : Coord F // p ∈ posSet F} => ptX F p.1) = e :=
    funext fun p => (he p).symm
  rw [heq]
  exact e.continuous

theorem seedAux_seedPtX_coordsX (z : X F) : ptX F (coordsX F z) = z := by
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, _⟩
  exact hptCoord z

set_option maxHeartbeats 1000000 in
theorem seedAux_gammaTest_l2_factor_compact_restriction
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (Kx : Set (X F)) (hKx : IsCompact Kx)
    (Kc : Set (Coord F)) (hKc : IsCompact Kc)
    (hKcpos : Kc ⊆ posSet F)
    (hKxSub : Kx ⊆ ptX F '' Kc)
    (L : testSubmodule F Γ →ₗ[ℂ] L2Space F D) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : testSubmodule F Γ,
      {z | (f : X F → ℂ) z ≠ 0} ⊆ orbitSaturation F Γ Kx →
      ∀ B : ℝ, 0 ≤ B → (∀ z ∈ Kx, ‖(f : X F → ℂ) z‖ ≤ B) →
        ‖L f‖ ≤ C * B)
    (hmem : ∀ f : X F → ℂ,
      f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f) :
    ∃ R : seedAux_supportedTestSubmodule Γ Kx →ₗ[ℂ] (Kc →ᵇ ℂ),
      ∃ Q : (LinearMap.range R).topologicalClosure →L[ℂ] L2Space F D,
        (∀ f p, R f p = (f.1 : X F → ℂ) (ptX F p.1)) ∧
        ∀ f : seedAux_supportedTestSubmodule Γ Kx,
          Q ⟨R f, (LinearMap.range R).le_topologicalClosure ⟨f, rfl⟩⟩ = L f.1 := by
  classical
  letI : CompactSpace Kc := isCompact_iff_compactSpace.mp hKc
  let V : Submodule ℂ (testSubmodule F Γ) := seedAux_supportedTestSubmodule Γ Kx
  letI : AddCommGroup (↥V) := inferInstance
  letI : Module ℂ (↥V) := inferInstance
  have hptXpos : Continuous (fun p : {p : Coord F // p ∈ posSet F} => ptX F p.1) := by
    change Continuous ((posSet F).domRestrict (ptX F))
    exact (continuousOn_iff_continuous_domRestrict).mp
      (seedAux_seedPtX_continuousOn (F := F))
  let incl : Kc → {p : Coord F // p ∈ posSet F} :=
    fun p => ⟨p.1, hKcpos p.2⟩
  have hincl : Continuous incl :=
    Continuous.subtype_mk continuous_subtype_val (fun p => hKcpos p.2)
  have hptX : Continuous (fun p : Kc => ptX F p.1) := by
    change Continuous (fun p => ptX F (incl p).1)
    exact hptXpos.comp hincl
  let R : V →ₗ[ℂ] (Kc →ᵇ ℂ) := {
    toFun := fun f => BoundedContinuousFunction.mkOfCompact
      ⟨fun p => (f.1 : X F → ℂ) (ptX F p.1),
        (RellichChartMeasure.continuous_of_isSmoothX
          ((hmem (f.1 : X F → ℂ)).mp f.1.property).2.1).comp hptX⟩
    map_add' := by
      intro f g
      ext p
      rfl
    map_smul' := by
      intro c f
      ext p
      rfl
  }
  let L' : V →ₗ[ℂ] L2Space F D := L.comp V.subtype
  have hker : R.ker ≤ L'.ker := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    have hfb : ∀ z ∈ Kx, ‖(f.1 : X F → ℂ) z‖ ≤ 0 := by
      intro z hz
      obtain ⟨p, hp, hzp⟩ := hKxSub hz
      have heval := congrArg (fun g : Kc →ᵇ ℂ => g ⟨p, hp⟩)
        (LinearMap.mem_ker.mp hf)
      have hzero : (f.1 : X F → ℂ) z = 0 := by
        have hpoint : R f ⟨p, hp⟩ = 0 := by simpa using heval
        simpa [R, hzp] using hpoint
      simp [hzero]
    have hnorm := hbound f.1 f.2 0 (by norm_num) hfb
    have hzero : ‖L' f‖ = 0 := le_antisymm (by simpa [L'] using hnorm) (norm_nonneg _)
    exact norm_eq_zero.mp hzero
  let Qquot : (↥V ⧸ R.ker) →ₗ[ℂ] L2Space F D := R.ker.liftQ L' hker
  let Qrange : LinearMap.range R →ₗ[ℂ] L2Space F D :=
    Qquot.comp R.quotKerEquivRange.symm.toLinearMap
  let S : Submodule ℂ (Kc →ᵇ ℂ) := (LinearMap.range R).topologicalClosure
  have hRS : LinearMap.range R ≤ S := (LinearMap.range R).le_topologicalClosure
  let inclRange : LinearMap.range R →ₗ[ℂ] S := Submodule.inclusion hRS
  have hRange : Set.range (fun x : LinearMap.range R => (inclRange x : Kc →ᵇ ℂ)) =
      Set.range (R : V → (Kc →ᵇ ℂ)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨f, hf⟩ := x.2
      exact ⟨f, hf⟩
    · rintro ⟨f, rfl⟩
      exact ⟨⟨R f, LinearMap.mem_range_self R f⟩, rfl⟩
  have hRangeComp : Set.range (Subtype.val ∘ inclRange) =
      Set.range (R : V → (Kc →ᵇ ℂ)) := by
    simpa only [Function.comp_def] using hRange
  have hDense : DenseRange inclRange := by
    rw [DenseRange, Subtype.dense_iff]
    change (S : Set (Kc →ᵇ ℂ)) ⊆ closure (Subtype.val '' Set.range inclRange)
    rw [← Set.range_comp]
    rw [hRangeComp]
    exact Set.Subset.rfl
  have hQbound : ∀ x : LinearMap.range R, ‖Qrange x‖ ≤ C * ‖inclRange x‖ := by
    intro x
    obtain ⟨f, hRf⟩ := x.2
    have hfb : ∀ z ∈ Kx, ‖(f.1 : X F → ℂ) z‖ ≤ ‖x‖ := by
      intro z hz
      obtain ⟨p, hp, hzp⟩ := hKxSub hz
      calc
        ‖(f.1 : X F → ℂ) z‖ = ‖(f.1 : X F → ℂ) (ptX F p)‖ := by rw [hzp]
        _ = ‖R f ⟨p, hp⟩‖ := rfl
        _ ≤ ‖R f‖ := (R f).norm_coe_le_norm ⟨p, hp⟩
        _ = ‖x‖ := by rw [hRf]; rfl
    have hboundf := hbound f.1 f.2 ‖x‖ (norm_nonneg _) hfb
    have hQx : Qrange x = L' f := by
      have hx : x = ⟨R f, LinearMap.mem_range_self R f⟩ := Subtype.ext hRf.symm
      rw [hx]
      change Qquot (R.quotKerEquivRange.symm ⟨R f, LinearMap.mem_range_self R f⟩) = L' f
      rw [R.quotKerEquivRange_symm_apply_image f (LinearMap.mem_range_self R f)]
      exact R.ker.liftQ_apply L' (h := hker) f
    calc
      ‖Qrange x‖ = ‖L' f‖ := by rw [hQx]
      _ = ‖L f.1‖ := rfl
      _ ≤ C * ‖x‖ := hboundf
      _ = C * ‖inclRange x‖ := by rfl
  let Q : S →L[ℂ] L2Space F D := Qrange.extendOfNorm inclRange
  refine ⟨R, Q, ?_, ?_⟩
  · intro f p
    rfl
  intro f
  have hQrepr : Qrange ⟨R f, LinearMap.mem_range_self R f⟩ = L' f := by
    change Qquot (R.quotKerEquivRange.symm ⟨R f, LinearMap.mem_range_self R f⟩) = L' f
    rw [R.quotKerEquivRange_symm_apply_image f (LinearMap.mem_range_self R f)]
    exact R.ker.liftQ_apply L' (h := hker) f
  change Qrange.extendOfNorm inclRange (inclRange ⟨R f, LinearMap.mem_range_self R f⟩) = L f.1
  rw [LinearMap.extendOfNorm_eq hDense ⟨C, hQbound⟩
    ⟨R f, LinearMap.mem_range_self R f⟩]
  simpa [L'] using hQrepr



end ArtinPrimitiveRoots.Proofs.spec_seed_p
