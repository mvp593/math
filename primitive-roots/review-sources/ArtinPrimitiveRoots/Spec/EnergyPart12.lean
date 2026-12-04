import ArtinPrimitiveRoots.Spec.EnergyPart11

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_partition_reconstruct (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (K : Set (X F)) (ψ : X F → ℝ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (hpartition : ∀ z ∈ orbitSaturation F Γ K,
      ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1)
    (f : X F → ℂ) (hfinv : IsGammaInvariant F Γ f)
    (hfsupport : {z | f z ≠ 0} ⊆ orbitSaturation F Γ K) :
    ∀ z, f z = ∑' γ : Γ,
      (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * f ((γ : SL(2,𝓞 F)) • z) := by
  classical
  intro z
  by_cases hz : z ∈ orbitSaturation F Γ K
  · rcases energyAux_t2_translate_locally_finite Γ ψ hψcompact z with ⟨U, hU, hzU, hfinite⟩
    let T := hfinite.toFinset
    have hzero (γ : Γ) (hγ : γ ∉ T) :
        ψ ((γ : SL(2,𝓞 F)) • z) = 0 := by
      by_contra hne
      have hmem : γ ∈ {γ : Γ | ∃ x ∈ U, ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0} :=
        ⟨z, hzU, hne⟩
      apply hγ
      simpa [T] using hmem
    have hsumψ : (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z)) = 1 := by
      calc
        (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z)) = energyAux_t2_periodize Γ ψ z := by
          symm
          rw [energyAux_t2_periodize]
          exact tsum_eq_sum (s := T) hzero
        _ = ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) := rfl
        _ = 1 := hpartition z hz
    have hsumψC : (∑ γ ∈ T, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) = 1 := by
      exact_mod_cast hsumψ
    have hweightedZero (γ : Γ) (hγ : γ ∉ T) :
        (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
          f ((γ : SL(2,𝓞 F)) • z) = 0 := by
      rw [hzero γ hγ]
      simp
    have hweightedSum :
        (∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
          f ((γ : SL(2,𝓞 F)) • z)) =
        ∑ γ ∈ T, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
          f ((γ : SL(2,𝓞 F)) • z) := by
      rw [tsum_eq_sum (s := T) hweightedZero]
    have hfiniteSum :
        (∑ γ ∈ T, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
          f ((γ : SL(2,𝓞 F)) • z)) = f z := by
      calc
        _ = ∑ γ ∈ T, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * f z := by
          apply Finset.sum_congr rfl
          intro γ hγ
          rw [hfinv γ γ.property z]
        _ = (∑ γ ∈ T, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) * f z :=
          (Finset.sum_mul _ _ _).symm
        _ = f z := by rw [hsumψC]; simp
    exact hfiniteSum.symm.trans hweightedSum.symm
  · have hfz : f z = 0 := by
      by_contra hne
      exact hz (hfsupport hne)
    have hzero (γ : Γ) :
        (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
          f ((γ : SL(2,𝓞 F)) • z) = 0 := by
      rw [hfinv γ γ.property z, hfz]
      simp
    rw [hfz]
    simp [hzero]

theorem energyAux_t2_fullGradient_continuous (f : X F → ℂ) (hf : IsSmoothX F f) :
    Continuous (fullGradient F f) := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  rcases G1_h3_basics (F := F) with ⟨_, _, _, _, _, _, hcoordsPt, _, _, _, _, _⟩
  have hposOpen := energyAux_t2_posSet_open (F := F)
  have hfcoord : ContDiffOn ℝ ∞ (fun p : Coord F => f (ptX F p)) (posSet F) := hf
  have hderiv : ContinuousOn
      (fun p : Coord F => fderiv ℝ (fun q => f (ptX F q)) p) (posSet F) :=
    hfcoord.continuousOn_fderiv_of_isOpen hposOpen (by norm_num)
  have hPi : ContinuousOn
      (fun p : Coord F => fun wj : InfinitePlace F × Fin 3 =>
        ((p wj.1).2 : ℂ) *
          (fderiv ℝ (fun q => f (ptX F q)) p (placeDirection F wj.1 wj.2)))
      (posSet F) := by
    rw [continuousOn_pi]
    intro wj
    have hy : Continuous (fun p : Coord F => ((p wj.1).2 : ℂ)) := by fun_prop
    have hderivEval : ContinuousOn
        (fun p : Coord F =>
          (fderiv ℝ (fun q => f (ptX F q)) p (placeDirection F wj.1 wj.2)))
        (posSet F) := hderiv.clm_apply continuousOn_const
    exact hy.continuousOn.mul hderivEval
  let E : InfinitePlace F × Fin 3 → Type := fun _ => ℂ
  let e' := PiLp.continuousLinearEquiv 2 ℂ E
  have hLp : ContinuousOn (fun p : Coord F => e'.symm
      (fun wj : InfinitePlace F × Fin 3 =>
        ((p wj.1).2 : ℂ) *
          (fderiv ℝ (fun q => f (ptX F q)) p (placeDirection F wj.1 wj.2))))
      (posSet F) := by
    exact e'.symm.continuous.continuousOn.comp hPi (by intro p hp; exact Set.mem_univ _)
  have hgradCoord : ContinuousOn (fun p : Coord F => fullGradient F f (ptX F p))
      (posSet F) := by
    apply hLp.congr
    intro p hp
    have hcoords := hcoordsPt p hp
    simp [fullGradient, placeGradient, hcoords, Function.comp_def, e', E,
      PiLp.coe_symm_continuousLinearEquiv]
  let Pos := {p : Coord F // p ∈ posSet F}
  have hchart₀ : ContinuousOn (fun p : Pos => fullGradient F f (ptX F p.1)) Set.univ :=
    hgradCoord.comp continuous_subtype_val.continuousOn (by intro p hp; exact p.2)
  have hchart₀ : Continuous (fun p : Pos => fullGradient F f (ptX F p.1)) :=
    continuousOn_univ.mp hchart₀
  have hchart : Continuous (fun p : Pos => fullGradient F f (e p)) := by
    convert hchart₀ using 1
    funext p
    rw [hept]
  have hdecomp : fullGradient F f =
      (fun p : Pos => fullGradient F f (e p)) ∘ e.symm := by
    funext z
    simp
  rw [hdecomp]
  exact hchart.comp e.symm.continuous


end ArtinPrimitiveRoots.A1.Spec
