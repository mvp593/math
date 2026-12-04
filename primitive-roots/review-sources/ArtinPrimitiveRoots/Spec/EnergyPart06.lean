import ArtinPrimitiveRoots.Spec.EnergyPart05

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_compact_bump (K : Set (X F)) (hK : IsCompact K) :
    ∃ ψ : X F → ℝ,
      IsSmoothRealX F ψ ∧ HasCompactSupportX F (fun z => (ψ z : ℂ)) ∧
      (∀ z, 0 ≤ ψ z) ∧
      ∃ U : Set (X F), IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U, 0 < ψ z := by
  classical
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let C : Set (Coord F) := (fun z => (e.symm z).1) '' K
  have hC : IsCompact C := by
    exact hK.image (continuous_subtype_val.comp e.symm.continuous)
  have hCpos : C ⊆ posSet F := by
    rintro p ⟨z, hz, rfl⟩
    exact (e.symm z).2
  rcases energyAux_t2_coordinate_bump (F := F) C hC hCpos with
    ⟨θ, hθsmooth, hθcompact, hθsupport, hθnonneg, hθopen, hθpositive⟩
  let ψ : X F → ℝ := fun z => θ (coordsX F z)
  have hcoordCont : Continuous (coordsX F) := by
    rw [← funext hecoords]
    exact continuous_subtype_val.comp e.symm.continuous
  have hψcont : Continuous ψ := by
    dsimp [ψ]
    exact hθsmooth.continuous.comp hcoordCont
  have hcoordsPt (p : Coord F) (hp : p ∈ posSet F) :
      coordsX F (ptX F p) = p := by
    let q : {p : Coord F // p ∈ posSet F} := ⟨p, hp⟩
    calc
      coordsX F (ptX F p) = (e.symm (ptX F p)).1 := (hecoords _).symm
      _ = (e.symm (e q)).1 := by rw [← hept q]
      _ = p := by simp [q]
  have hψsmooth : IsSmoothRealX F ψ := by
    unfold IsSmoothRealX
    apply hθsmooth.contDiffOn.congr
    intro p hp
    simp [ψ, hcoordsPt p hp]
  have hψnonneg : ∀ z, 0 ≤ ψ z := by
    intro z
    exact hθnonneg (coordsX F z)
  let S : Set (X F) := Set.range (fun p : {q : Coord F // q ∈ tsupport θ} =>
    e ⟨p.1, hθsupport p.2⟩)
  have hScompact : IsCompact S := by
    have hsub : IsCompact (Set.univ : Set {q : Coord F // q ∈ tsupport θ}) :=
      (isCompact_iff_isCompact_univ).mp hθcompact
    have hcont : Continuous (fun p : {q : Coord F // q ∈ tsupport θ} =>
        e ⟨p.1, hθsupport p.2⟩) := by
      apply e.continuous.comp
      exact Continuous.subtype_mk continuous_subtype_val (fun p => hθsupport p.2)
    simpa [S, Set.image_univ] using hsub.image hcont
  have hψsupport : {z | (ψ z : ℂ) ≠ 0} ⊆ S := by
    intro z hz
    have hzθ : θ (coordsX F z) ≠ 0 := by
      intro hz0
      apply hz
      simp [ψ, hz0]
    have hcoords : coordsX F z ∈ tsupport θ := subset_tsupport _ hzθ
    let p : {q : Coord F // q ∈ tsupport θ} := ⟨coordsX F z, hcoords⟩
    have heq : e ⟨p.1, hθsupport p.2⟩ = z := by
      have hz' := congrArg e (show e.symm z = ⟨p.1, hθsupport p.2⟩ from by
        apply Subtype.ext
        exact hecoords z)
      simpa using hz'.symm
    exact ⟨p, heq⟩
  have hUopen : IsOpen {z | 0 < ψ z} := isOpen_lt continuous_const hψcont
  have hKU : K ⊆ {z | 0 < ψ z} := by
    intro z hz
    have hpC : (e.symm z).1 ∈ C := ⟨z, hz, rfl⟩
    have hcoord : coordsX F z = (e.symm z).1 := hecoords z |>.symm
    change 0 < θ (coordsX F z)
    rw [hcoord]
    exact hθpositive hpC
  refine ⟨ψ, hψsmooth, ⟨S, hScompact, hψsupport⟩, hψnonneg,
    {z | 0 < ψ z}, hUopen, hKU, ?_⟩
  intro z hz
  exact hz

theorem energyAux_t2_posSet_open : IsOpen (posSet F) := by
  letI : Finite (InfinitePlace F) := inferInstance
  rw [show posSet F = ⋂ w : InfinitePlace F, {p : Coord F | 0 < (p w).2} by
    ext p
    simp [posSet]]
  exact isOpen_iInter_of_finite fun w => by
    have hcont : Continuous (fun p : Coord F => (p w).2) := by fun_prop
    exact isOpen_lt continuous_const hcont

theorem energyAux_t2_compact_neighborhood (z : X F) :
    ∃ U K : Set (X F), IsOpen U ∧ z ∈ U ∧ IsCompact K ∧ U ⊆ K := by
  classical
  obtain ⟨e, _, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let p : Coord F := (e.symm z).1
  have hp : p ∈ posSet F := (e.symm z).2
  have hpn : posSet F ∈ nhds p := (energyAux_t2_posSet_open (F := F)).mem_nhds hp
  obtain ⟨r, hr, hball⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp hpn
  let B : Set (Coord F) := Euclidean.closedBall p r
  have hBcompact : IsCompact B := Euclidean.isCompact_closedBall
  let Pos := {q : Coord F // q ∈ posSet F}
  let Bsub := {q : Coord F // q ∈ B}
  let f : Bsub → Pos := fun q => ⟨q.1, hball q.2⟩
  have hf : Continuous f := by
    exact Continuous.subtype_mk continuous_subtype_val (fun q => hball q.2)
  let j : Bsub → X F := fun q => e (f q)
  have hj : Continuous j := e.continuous.comp hf
  have hKcompact : IsCompact (Set.range j) := by
    have hsub : IsCompact (Set.univ : Set Bsub) :=
      (isCompact_iff_isCompact_univ).mp hBcompact
    simpa [j, Set.image_univ] using hsub.image hj
  let U : Set (X F) := {x | coordsX F x ∈ Euclidean.ball p r}
  have hcoordCont : Continuous (coordsX F) := by
    rw [← funext hecoords]
    exact continuous_subtype_val.comp e.symm.continuous
  have hUopen : IsOpen U := hcoordCont.isOpen_preimage _ Euclidean.isOpen_ball
  have hzU : z ∈ U := by
    have hzcoord : coordsX F z = p := (hecoords z).symm
    change coordsX F z ∈ Euclidean.ball p r
    rw [hzcoord]
    exact Metric.mem_ball_self hr
  refine ⟨U, Set.range j, hUopen, hzU, hKcompact, ?_⟩
  intro x hx
  have hxball : coordsX F x ∈ Euclidean.closedBall p r :=
    (Euclidean.ball_subset_closedBall hx)
  let q : Pos := e.symm x
  have hqcoord : q.1 = coordsX F x := hecoords x
  let qB : Bsub := ⟨q.1, by simpa [B, hqcoord] using hxball⟩
  have hfq : f qB = q := by
    apply Subtype.ext
    rfl
  refine ⟨qB, ?_⟩
  change e (f qB) = x
  rw [hfq]
  exact e.apply_symm_apply x


end ArtinPrimitiveRoots.A1.Spec
