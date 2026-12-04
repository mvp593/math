import ArtinPrimitiveRoots.Spec.EnergyPart21

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_partialLap_zero_of_open_zero (w : InfinitePlace F)
    (f : X F → ℂ) (U : Set (X F)) (hU : IsOpen U) {z : X F}
    (hz : z ∈ U) (hzero : ∀ x ∈ U, f x = 0) :
    partialLap F w f z = 0 := by
  classical
  obtain ⟨e, hept, hecoords⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  let V : Set Pos := e ⁻¹' U
  have hV : IsOpen V := hU.preimage e.continuous
  let W : Set (Coord F) := Subtype.val '' V
  have hW : IsOpen W := (energyAux_t2_posSet_open (F := F)).isOpenMap_subtype_val V hV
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

theorem energyAux_t3_partialLap_invariant (Γ : Subgroup SL(2,𝓞 F))
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (f : X F → ℂ) (hfInv : IsGammaInvariant F Γ f) (hf : IsSmoothX F f)
    (γ : Γ) (w : InfinitePlace F) (z : X F) :
    partialLap F w f ((γ : SL(2,𝓞 F)) • z) = partialLap F w f z := by
  let gAct : InfinitePlace F → SL(2,ℂ) := toInf F (toSLF F (γ : SL(2,𝓞 F)))
  have hact (x : X F) : actAtPlaces F gAct x =
      (γ : SL(2,𝓞 F)) • x := rfl
  have hcomp : (fun x => f (actAtPlaces F gAct x)) = f := by
    funext x
    rw [hact]
    exact hfInv γ γ.property x
  have hψC : IsSmoothX F (fun x => (ψ x : ℂ)) := energyAux_t3_ofReal_smooth ψ hψ
  have hcomm := (G5_green_x f (fun x => (ψ x : ℂ)) hf hψC hψcompact).2.2
    gAct f hf w z
  calc
    partialLap F w f ((γ : SL(2,𝓞 F)) • z) = partialLap F w f (actAtPlaces F gAct z) := by
      rw [hact]
    _ = partialLap F w (fun x => f (actAtPlaces F gAct x)) z := hcomm.symm
    _ = partialLap F w f z := by rw [hcomp]

theorem energyAux_t3_continuous_compact_integrable (q : X F → ℂ)
    (hq : Continuous q) (hcompact : HasCompactSupport q) :
    Integrable q (volX F) := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : TopologicalSpace (X F) := Pi.topologicalSpace
  letI : TopologicalSpace SL(2,ℂ) := Matrix.SpecialLinearGroup.instTopologicalSpace
  letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
  letI : SecondCountableTopology (Fin 2 → ℝ) := inferInstance
  letI : SecondCountableTopology ℂ :=
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology SL(2,ℂ) :=
    TopologicalSpace.secondCountableTopology_induced
      (SL(2,ℂ)) (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have hsecH3 : SecondCountableTopology H3 :=
    TopologicalSpace.Quotient.secondCountableTopology
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  letI : SecondCountableTopology H3 := hsecH3
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : OpensMeasurableSpace H3 := BorelSpace.opensMeasurable
  letI : ∀ w : InfinitePlace F,
      SecondCountableTopology ((fun _ : InfinitePlace F => H3) w) := fun _ => hsecH3
  letI : ∀ w : InfinitePlace F,
      BorelSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => ⟨rfl⟩
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) :=
    fun _ => BorelSpace.opensMeasurable
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hsecH3) (fun _ => BorelSpace.opensMeasurable)
  letI : IsFiniteMeasureOnCompacts (volX F) :=
    ⟨fun hK => (G3_volume (F := F)).2.2.1 hK⟩
  exact hq.integrable_of_hasCompactSupport hcompact


end ArtinPrimitiveRoots.A1.Spec
