import ArtinPrimitiveRoots.Spec.EnergyPart09

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_periodize_smooth (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ))) :
    IsSmoothRealX F (energyAux_t2_periodize Γ ψ) := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  unfold IsSmoothRealX
  intro p hp
  let Pos := {q : Coord F // q ∈ posSet F}
  let p' : Pos := ⟨p, hp⟩
  rcases energyAux_t2_translate_locally_finite Γ ψ hψcompact (ptX F p) with
    ⟨U, hU, hpU, hfinite⟩
  let V : Set Pos := {q | e q ∈ U}
  have hV : IsOpen V := hU.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hW : IsOpen W := by
    change IsOpen (Subtype.val '' V)
    exact (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hV
  have hpW : p ∈ W := by
    refine ⟨p', ?_, rfl⟩
    change e p' ∈ U
    rw [hept]
    exact hpU
  have hptU : ∀ q ∈ W, ptX F q ∈ U := by
    intro q hq
    rcases hq with ⟨q', hqV, hqeq⟩
    change e q' ∈ U at hqV
    have hqcoord : q'.1 = q := hqeq
    rw [← hqcoord, ← hept q']
    exact hqV
  let T := hfinite.toFinset
  have hzero (q : Coord F) (hq : q ∈ W) (γ : Γ) (hγ : γ ∉ T) :
      ψ ((γ : SL(2,𝓞 F)) • ptX F q) = 0 := by
    have hγnot : γ ∉ {γ : Γ | ∃ x ∈ U,
        ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0} := by
      intro hmem
      apply hγ
      simpa [T] using hmem
    by_contra hne
    exact hγnot ⟨ptX F q, hptU q hq, hne⟩
  have heq (q : Coord F) (hq : q ∈ W) :
      energyAux_t2_periodize Γ ψ (ptX F q) =
        ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • ptX F q) := by
    rw [energyAux_t2_periodize]
    exact tsum_eq_sum (s := T) (fun γ hγ => hzero q hq γ hγ)
  have hsum : ContDiffOn ℝ ∞
      (fun q : Coord F => ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • ptX F q)) (posSet F) := by
    apply ContDiffOn.sum
    intro γ hγ
    exact energyAux_t2_translate_smooth Γ γ ψ hψ
  have hWevent : ∀ᶠ q in nhdsWithin p (posSet F), q ∈ W :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hW.mem_nhds hpW)
  have hEq : (fun q : Coord F => energyAux_t2_periodize Γ ψ (ptX F q)) =ᶠ[
      nhdsWithin p (posSet F)]
      (fun q => ∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • ptX F q)) := by
    filter_upwards [hWevent] with q hq
    exact heq q hq
  exact (hsum p hp).congr_of_eventuallyEq hEq (heq p hpW)

theorem energyAux_t2_periodize_continuous (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ))) :
    Continuous (energyAux_t2_periodize Γ ψ) := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  have hcoord := energyAux_t2_periodize_smooth Γ ψ hψ hψcompact
  have hcoordCont : ContinuousOn (fun p : Coord F => energyAux_t2_periodize Γ ψ (ptX F p))
      (posSet F) := hcoord.continuousOn
  let Pos := {p : Coord F // p ∈ posSet F}
  have hchart₀ : ContinuousOn (fun p : Pos => energyAux_t2_periodize Γ ψ (ptX F p.1)) Set.univ :=
    hcoordCont.comp continuous_subtype_val.continuousOn (by intro p hp; exact p.2)
  have hchart₀ : Continuous (fun p : Pos => energyAux_t2_periodize Γ ψ (ptX F p.1)) :=
    continuousOn_univ.mp hchart₀
  have hchart : Continuous (fun p : Pos => energyAux_t2_periodize Γ ψ (e p)) := by
    convert hchart₀ using 1
    funext p
    rw [hept]
  have hdecomp : energyAux_t2_periodize Γ ψ = (fun p : Pos => energyAux_t2_periodize Γ ψ (e p)) ∘ e.symm := by
    funext z
    simp
  rw [hdecomp]
  exact hchart.comp e.symm.continuous

theorem energyAux_t2_periodize_nonneg (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (hψnonneg : ∀ z, 0 ≤ ψ z) (z : X F) : 0 ≤ energyAux_t2_periodize Γ ψ z := by
  rcases energyAux_t2_periodize_eq_sum Γ ψ hψcompact z with ⟨T, hsum, _⟩
  rw [hsum]
  exact Finset.sum_nonneg fun γ hγ => hψnonneg ((γ : SL(2,𝓞 F)) • z)

theorem energyAux_t2_periodize_pos (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (hψnonneg : ∀ z, 0 ≤ ψ z) {z : X F} (hψpos : 0 < ψ z) :
    0 < energyAux_t2_periodize Γ ψ z := by
  rcases energyAux_t2_periodize_eq_sum Γ ψ hψcompact z with ⟨T, hsum, hzero⟩
  have hone : (1 : Γ) ∈ T := by
    by_contra hnot
    have hzero' := hzero 1 hnot
    have hzero'' : ψ z = 0 := by simpa using hzero'
    exact (ne_of_gt hψpos) hzero''
  rw [hsum]
  exact Finset.sum_pos' (s := T)
    (fun γ hγ => hψnonneg ((γ : SL(2,𝓞 F)) • z))
    ⟨1, hone, by simpa using hψpos⟩

def energyAux_t2_cutoffBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 3, δ / 2, by positivity, by linarith⟩

def energyAux_t2_cutoffEta (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  fun t => 1 - energyAux_t2_cutoffBump δ hδ t

theorem energyAux_t2_cutoffEta_smooth (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (energyAux_t2_cutoffEta δ hδ) := by
  exact contDiff_const.sub (energyAux_t2_cutoffBump δ hδ).contDiff


end ArtinPrimitiveRoots.A1.Spec
