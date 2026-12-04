import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart001

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem specResidueAux_c3_partialLap_zero_of_open_zero
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (w : InfinitePlace F) (f : X F → ℂ) (U : Set (X F)) (hU : IsOpen U)
    {z : X F} (hz : z ∈ U) (hzero : ∀ x ∈ U, f x = 0) :
    partialLap F w f z = 0 := by
  classical
  obtain ⟨e, hept, hecoords⟩ := specResidueAux_c3_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' U
  have hV : IsOpen V := hU.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hW : IsOpen W := (specResidueAux_c3_posSet_open (F := F)).isOpenMap_subtype_val V hV
  let p : Coord F := coordsX F z
  have hpPos : p ∈ posSet F := by
    dsimp [p]
    rw [← hecoords z]
    exact (e.symm z).property
  have hpcoord : (e.symm z).1 = p := hecoords z
  have hpW : p ∈ W := ⟨e.symm z, by simpa [V] using hz, hpcoord⟩
  have hptU : ∀ q ∈ W, ptX F q ∈ U := by
    intro q hq
    rcases hq with ⟨q', hq', hqq'⟩
    change e q' ∈ U at hq'
    rw [← hqq', ← hept q']
    exact hq'
  have hcoordZero (q : Coord F) (hq : q ∈ W) : f (ptX F q) = 0 :=
    hzero (ptX F q) (hptU q hq)
  have hcoordLocal (q : Coord F) (hq : q ∈ W) :
      (fun r : Coord F => f (ptX F r)) =ᶠ[𝓝 q] 0 := by
    filter_upwards [hW.mem_nhds hq] with r hr
    exact hcoordZero r hr
  have hderivLocal (q : Coord F) (hq : q ∈ W) :
      fderiv ℝ (fun r : Coord F => f (ptX F r)) q = 0 := by
    rw [(hcoordLocal q hq).fderiv_eq]
    simp
  have hfirst : fderiv ℝ (f ∘ ptX F) p = 0 := by
    simpa [Function.comp_def, p] using hderivLocal p hpW
  have hderivEventually : (fun q : Coord F =>
      fderiv ℝ (fun r : Coord F => f (ptX F r)) q) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hW.mem_nhds hpW] with q hq
    exact hderivLocal q hq
  have hsecond : fderiv ℝ (fderiv ℝ (fun q : Coord F => f (ptX F q))) p = 0 := by
    rw [hderivEventually.fderiv_eq]
    simp
  let e1 : Coord F := Pi.single w ((1 : ℂ), (0 : ℝ))
  let e2 : Coord F := Pi.single w (Complex.I, (0 : ℝ))
  let e3 : Coord F := Pi.single w ((0 : ℂ), (1 : ℝ))
  have hsecondEval (a b : Coord F) :
      iteratedFDeriv ℝ 2 (fun q : Coord F => f (ptX F q)) p ![a, b] = 0 := by
    rw [iteratedFDeriv_two_apply, hsecond]
    simp
  change ((coordsX F z w).2 : ℂ) *
      fderiv ℝ (f ∘ ptX F) (coordsX F z) e3 -
        ((coordsX F z w).2 : ℂ) ^ 2 *
          (iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e1, e1] +
            iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e2, e2] +
            iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e3, e3]) = 0
  rw [hfirst]
  have hs1 : iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e1, e1] = 0 := by
    simpa [Function.comp_def, p] using hsecondEval e1 e1
  have hs2 : iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e2, e2] = 0 := by
    simpa [Function.comp_def, p] using hsecondEval e2 e2
  have hs3 : iteratedFDeriv ℝ 2 (f ∘ ptX F) (coordsX F z) ![e3, e3] = 0 := by
    simpa [Function.comp_def, p] using hsecondEval e3 e3
  rw [hs1, hs2, hs3]
  simp

theorem specResidueAux_c3_partialLap_congr_open
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (w : InfinitePlace F) (f g : X F → ℂ) (U : Set (X F)) (hU : IsOpen U)
    {z : X F} (hz : z ∈ U) (heq : ∀ x ∈ U, f x = g x) :
    partialLap F w f z = partialLap F w g z := by
  classical
  obtain ⟨e, hept, hecoords⟩ := specResidueAux_c3_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' U
  have hV : IsOpen V := hU.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hW : IsOpen W := (specResidueAux_c3_posSet_open (F := F)).isOpenMap_subtype_val V hV
  let p : Coord F := coordsX F z
  have hpPos : p ∈ posSet F := by
    dsimp [p]
    rw [← hecoords z]
    exact (e.symm z).property
  have hpW : p ∈ W := ⟨e.symm z, by simpa [V] using hz, hecoords z⟩
  have hpt : ptX F p = z := by
    have hpcoord : (e.symm z).1 = p := hecoords z
    calc
      ptX F p = ptX F (e.symm z).1 := by rw [hpcoord]
      _ = e (e.symm z) := (hept (e.symm z)).symm
      _ = z := e.apply_symm_apply z
  have hcoordsPt : coordsX F (ptX F p) = p := by
    rcases G1_h3_basics (F := F) with ⟨_, _, _, _, _, _, hcoords, _, _, _, _, _⟩
    exact hcoords p hpPos
  have hptU : ∀ q ∈ W, ptX F q ∈ U := by
    intro q hq
    rcases hq with ⟨q', hq', hqq'⟩
    change e q' ∈ U at hq'
    rw [← hqq', ← hept q']
    exact hq'
  have hEq : (fun q : Coord F => f (ptX F q)) =ᶠ[𝓝 p]
      (fun q => g (ptX F q)) := by
    filter_upwards [hW.mem_nhds hpW] with q hq
    exact heq (ptX F q) (hptU q hq)
  have hfirst := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq
  have hsecond := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq 2).self_of_nhds
  rw [← hpt]
  dsimp [partialLap]
  simp only [Function.comp_def]
  rw [hcoordsPt]
  rw [hfirst, hsecond]

theorem specResidueAux_c3_eisSeedDefect_zero_of_notTail
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA₀A : A₀ < A)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) (s : ℂ) (z : X F)
    (hz : z ∉ cuspTail F Γ σ A₀) :
    eisSeedDefect F Γ σ τ s z = 0 := by
  classical
  letI : LocallyCompactSpace (X F) := specResidueAux_c3_locallyCompactX (F := F)
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds z
  obtain ⟨U, hUK, hU, hzU⟩ := mem_nhds_iff.mp hKmem
  have hlarge := specResidueAux_c3_largeHeightCosets_finite Γ σ K hK A₀ hA₀
  let S : Set (CuspCosets F Γ σ) :=
    {q | ∃ z' ∈ K, A₀ < specResidueAux_c3_cosetHeight q z'}
  have hS : S.Finite := by simpa [S] using hlarge
  letI : Fintype S := hS.fintype
  let V : Set (X F) := ⋂ q : S, {z' | specResidueAux_c3_cosetHeight q.1 z' < A}
  have hVopen : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro q
    exact isOpen_lt (specResidueAux_c3_cosetHeight_continuous q.1) continuous_const
  have hzK : z ∈ K := hUK hzU
  have hlowAtZ (q : CuspCosets F Γ σ) : specResidueAux_c3_cosetHeight q z ≤ A₀ := by
    by_contra h
    have hlt : A₀ < specResidueAux_c3_cosetHeight q z := lt_of_not_ge h
    exact hz ⟨q.out, hlt⟩
  have hzV : z ∈ V := by
    simp only [V, Set.mem_iInter]
    intro q
    exact (hlowAtZ q.1).trans_lt hA₀A
  let W : Set (X F) := U ∩ V
  have hW : IsOpen W := hU.inter hVopen
  have hzW : z ∈ W := ⟨hzU, hzV⟩
  have hheight_lt (z' : X F) (hz' : z' ∈ W) (q : CuspCosets F Γ σ) :
      specResidueAux_c3_cosetHeight q z' < A := by
    by_cases hq : q ∈ S
    · have hqV : z' ∈ V := hz'.2
      exact (Set.mem_iInter.mp hqV) ⟨q, hq⟩
    · have hqK : z' ∈ K := hUK hz'.1
      have hle : specResidueAux_c3_cosetHeight q z' ≤ A₀ := by
        by_contra h
        have hlt : A₀ < specResidueAux_c3_cosetHeight q z' := lt_of_not_ge h
        exact hq ⟨z', hqK, hlt⟩
      exact hle.trans_lt hA₀A
  have hseedZero (z' : X F) (hz' : z' ∈ W) : eisSeed F Γ σ τ s z' = 0 := by
    have hterm (q : CuspCosets F Γ σ) : seedTerm F Γ σ τ s z' q = 0 := by
      have htau : τ (specResidueAux_c3_cosetHeight q z') = 0 :=
        hτ.2.2.1 _ (le_of_lt (hheight_lt z' hz' q))
      have htau' : τ
          (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z'))) = 0 := by
        simpa [specResidueAux_c3_cosetHeight] using htau
      simp [seedTerm, htau']
    simp [eisSeed, hterm]
  have hlapZero (z' : X F) (hz' : z' ∈ W) : totalLap F (eisSeed F Γ σ τ s) z' = 0 := by
    rw [totalLap]
    apply Finset.sum_eq_zero
    intro w hw
    exact specResidueAux_c3_partialLap_zero_of_open_zero w (eisSeed F Γ σ τ s) W hW hz' hseedZero
  rw [eisSeedDefect, hlapZero z hzW, hseedZero z hzW]
  simp

theorem specResidueAux_c3_partialLap_invariant
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (f : X F → ℂ)
    (hfInv : IsGammaInvariant F Γ f) (hf : IsSmoothX F f)
    (γ : Γ) (w : InfinitePlace F) (z : X F) :
    partialLap F w f ((γ : SL(2,𝓞 F)) • z) = partialLap F w f z := by
  let gAct : InfinitePlace F → SL(2,ℂ) := toInf F (toSLF F (γ : SL(2,𝓞 F)))
  have hact (x : X F) : actAtPlaces F gAct x = (γ : SL(2,𝓞 F)) • x := rfl
  have hcomp : (fun x => f (actAtPlaces F gAct x)) = f := by
    funext x
    rw [hact]
    exact hfInv γ γ.property x
  have hzeroSmooth : IsSmoothX F (fun _ : X F => (0 : ℂ)) := by
    change ContDiffOn ℝ ∞ (fun _ : Coord F => (0 : ℂ)) (posSet F)
    fun_prop
  have hzeroCompact : HasCompactSupportX F (fun _ : X F => (0 : ℂ)) := by
    refine ⟨∅, isCompact_empty, ?_⟩
    simp
  have hcomm := (G5_green_x f (fun _ : X F => (0 : ℂ)) hf hzeroSmooth hzeroCompact).2.2
    gAct f hf w z
  calc
    partialLap F w f ((γ : SL(2,𝓞 F)) • z) =
        partialLap F w f (actAtPlaces F gAct z) := by rw [hact]
    _ = partialLap F w (fun x => f (actAtPlaces F gAct x)) z := hcomm.symm
    _ = partialLap F w f z := by rw [hcomp]



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
