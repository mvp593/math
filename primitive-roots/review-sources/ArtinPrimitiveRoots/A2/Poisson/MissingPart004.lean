import ArtinPrimitiveRoots.A2.Poisson.MissingPart003

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
/-- po:weights-exist, 05:37–75. The existence and universal analytic conclusions are separate. -/
theorem po_weights_exist :
  (∃ W : PoissonWeights (S := S), WeightSpec R sd W) ∧
    ∀ W : PoissonWeights (S := S), WeightDecay R sd W :=
  ⟨poissonAux_po_weights_witness R sd, poissonAux_po_weights_decay R sd⟩
/-- ext:tate-local-FE, finite-place version at the actual completion and frozen additive sign.
A scalar c_v(s) is independent of the test function; the strip is open. -/
theorem ext_tate_local_FE_fin (v : FinPlace F) :
  ∃ c : ℂ → ℂ, c (1 / 6) ≠ 0 ∧ ∀ f : v.adicCompletion F → ℂ,
    Continuous f → HasCompactSupport f → IsLocallyConstant f → ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (∫ y, (∫ x, f x * A.ψ v (-(x * y)) ∂(μ v).μ) * (absFin v y : ℂ) ^ s
        ∂Theta.mulHaarFin (μ v)) =
      c s * ∫ y, f y * (absFin v y : ℂ) ^ (1 - s) ∂Theta.mulHaarFin (μ v) := by
  obtain ⟨c, hc, hFE⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_weights.finiteLocalFunctionalEquation_all v A (μ v)
  refine ⟨c, hc, ?_⟩
  intro f hf hfc hflc s hs h1s
  simpa [ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier] using
    hFE f hf hfc hflc s hs h1s
/-- ext:tate-local-FE, complex-place version. Haar scalings are absorbed in c_v. -/
theorem ext_tate_local_FE_complex :
  ∃ c : ℂ → ℂ, c (1 / 6) ≠ 0 ∧ ∀ f : SchwartzMap ℂ ℂ, ∀ s : ℂ, 0 < s.re → s.re < 1 →
    (∫ y : ℂ, (∫ x : ℂ, f x * psiC (-(x * y))) * (Complex.normSq y : ℂ) ^ s ∂Theta.mulHaarC) =
      c s * ∫ y : ℂ, f y * (Complex.normSq y : ℂ) ^ (1 - s) ∂Theta.mulHaarC := by
  refine ⟨ArtinPrimitiveRoots.Proofs.a2_weights.complexTateFactor,
    ArtinPrimitiveRoots.Proofs.a2_weights.complexTateFactor_sixth_ne_zero, ?_⟩
  intro f s hs hs1
  exact ArtinPrimitiveRoots.Proofs.a2_weights.complexLocalTateEquation f s hs hs1
def probe (X Y Z : ℝ) : ℂ := omegaInt R 1 (probeIntegrand R W X Y Z)

theorem poissonAux_po_probe_weight_zero : W.W0 0 = 0 := by
  by_contra h
  have hmem : 0 ∈ Function.support W.W0 := Function.mem_support.mpr h
  have hts : 0 ∈ tsupport W.W0 := subset_closure hmem
  exact (W.W0_units 0 hts).ne_zero rfl

theorem poissonAux_po_probe_weight_continuous (W : PoissonWeights (S := S)) :
    Continuous W.W0 := by
  have hEq : W.W0 = fun y : S.FS =>
      (∏ v : S.Sf, (W.finite v).1 (y.1 v)) *
        ∏ w : InfinitePlace F, W.arch w (y.2 w) := funext W.W0_tensor
  rw [hEq]
  apply Continuous.mul
  · apply continuous_finsetProd Finset.univ
    intro v hv
    exact (W.finite v).2.1.comp ((continuous_apply v).comp continuous_fst)
  · apply continuous_finsetProd Finset.univ
    intro w hw
    exact (W.arch w).continuous.comp ((continuous_apply w).comp continuous_snd)

theorem poissonAux_po_absS_continuous (S : SData F CE condη) : Continuous S.absS := by
  unfold SData.absS
  apply Continuous.mul
  · apply continuous_finsetProd Finset.univ
    intro v hv
    have habs : Continuous (absFin v.1) := by
      convert (continuous_norm : Continuous fun x : v.1.adicCompletion F => ‖x‖) using 1
      ext x
      exact A1.Theta.absFin_eq_norm v.1 x
    exact habs.comp ((continuous_apply v).comp continuous_fst)
  · apply continuous_finsetProd Finset.univ
    intro w hw
    exact Complex.continuous_normSq.comp ((continuous_apply w).comp continuous_snd)

theorem poissonAux_po_addChar_continuous (v : FinPlace F) : Continuous (A.ψ v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Filter.Tendsto (A.ψ v) (𝓝 x) (𝓝 (A.ψ v x))
  let O : Set (v.adicCompletion F) := v.adicCompletionIntegers F
  have hO : IsOpen O := Valued.isOpen_valuationSubring (v.adicCompletion F)
  let U : Set (v.adicCompletion F) := {y | y - x ∈ O}
  have hU : IsOpen U := by
    exact hO.preimage (continuous_id.sub continuous_const)
  have hxU : x ∈ U := by simp [U, O]
  have hloc : ∀ y ∈ U, A.ψ v y = A.ψ v x := by
    intro y hy
    calc
      A.ψ v y = A.ψ v (x + (y - x)) := by congr 1 <;> abel
      _ = A.ψ v x * A.ψ v (y - x) := AddChar.map_add_eq_mul _ _ _
      _ = A.ψ v x := by rw [A.integral v (y - x) hy, mul_one]
  have hEq : (A.ψ v) =ᶠ[𝓝 x] fun _ => A.ψ v x := by
    filter_upwards [IsOpen.mem_nhds hU hxU] with y hy
    exact hloc y hy
  exact (Filter.tendsto_congr' hEq).mpr tendsto_const_nhds

theorem poissonAux_po_e_continuous : Continuous (S.e A) := by
  unfold SData.e
  apply Continuous.mul
  · apply continuous_finsetProd Finset.univ
    intro v hv
    exact (poissonAux_po_addChar_continuous (A := A) v.1).comp
      ((continuous_apply v).comp continuous_fst)
  · apply continuous_finsetProd Finset.univ
    intro w hw
    fun_prop [psiC]

theorem poissonAux_po_weightFourier_continuous : Continuous (weightFourier sd W) := by
  letI : MeasurableSpace S.FS := borel S.FS
  letI : BorelSpace S.FS := ⟨rfl⟩
  letI := sd.isHaar
  letI : SigmaFinite sd.measure := by infer_instance
  letI : SFinite sd.measure := by infer_instance
  let kernel : S.FS → S.FS → ℂ := fun x y => W.W0 x * S.e A (-(x * y))
  have hWcont : Continuous W.W0 := poissonAux_po_probe_weight_continuous (W := W)
  have hWint : Integrable W.W0 sd.measure :=
    hWcont.integrable_of_hasCompactSupport W.W0_compact
  have hecont : Continuous (fun p : S.FS × S.FS => S.e A (-(p.1 * p.2))) :=
    (poissonAux_po_e_continuous (A := A)).comp
      (continuous_neg.comp (continuous_fst.mul continuous_snd))
  have hkernel : Continuous (fun p : S.FS × S.FS => kernel p.1 p.2) :=
    hWcont.comp continuous_fst |>.mul hecont
  have hparam (y : S.FS) : Continuous (fun x : S.FS => kernel x y) := by
    convert hkernel.comp (continuous_id.prodMk continuous_const) using 1
    rfl
  apply continuous_iff_continuousAt.mpr
  intro y0
  obtain ⟨L, hLcompact, hLnhds⟩ := exists_compact_mem_nhds y0
  let K : Set S.FS := tsupport W.W0
  have hKcompact : IsCompact K := W.W0_compact
  have hKLcompact : IsCompact (K ×ˢ L) := hKcompact.prod hLcompact
  obtain ⟨C, hC⟩ := hKLcompact.exists_bound_of_continuousOn hecont.continuousOn
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  let bound : S.FS → ℝ := fun x => B * ‖W.W0 x‖
  have hbound_each (y : S.FS) (hy : y ∈ L) (x : S.FS) :
      ‖kernel x y‖ ≤ bound x := by
    by_cases hx : x ∈ K
    · change ‖W.W0 x * S.e A (-(x * y))‖ ≤ B * ‖W.W0 x‖
      rw [norm_mul]
      calc
        ‖W.W0 x‖ * ‖S.e A (-(x * y))‖ ≤ ‖W.W0 x‖ * B :=
          mul_le_mul_of_nonneg_left (hC (x, y) ⟨hx, hy⟩ |>.trans (le_max_left _ _))
            (norm_nonneg _)
        _ = bound x := by simp [bound, B, mul_comm]
    · have hxzero : W.W0 x = 0 := by
        by_contra hne
        have hmem : x ∈ Function.support W.W0 := Function.mem_support.mpr hne
        exact hx (subset_closure hmem)
      simp [kernel, hxzero, bound]
  have hbound_integrable : Integrable bound sd.measure := by
    simpa [bound, mul_comm] using hWint.norm.const_mul B
  have hmeas : ∀ᶠ y in 𝓝 y0, AEStronglyMeasurable (fun x => kernel x y) sd.measure := by
    filter_upwards with y
    exact (hparam y).stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ᶠ y in 𝓝 y0, ∀ᵐ x ∂sd.measure, ‖kernel x y‖ ≤ bound x := by
    filter_upwards [hLnhds] with y hy
    exact Filter.Eventually.of_forall (hbound_each y hy)
  have hlim : ∀ᵐ x ∂sd.measure,
      Filter.Tendsto (fun y => kernel x y) (𝓝 y0) (𝓝 (kernel x y0)) := by
    filter_upwards with x
    exact (hkernel.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := sd.measure) (l := 𝓝 y0) (F := fun y x => kernel x y)
    (f := fun x => kernel x y0) bound hmeas hbound hbound_integrable hlim
  change Filter.Tendsto
    (fun y : S.FS => ∫ x, W.W0 x * S.e A (-(x * y)) ∂sd.measure) (𝓝 y0)
    (𝓝 (∫ x, W.W0 x * S.e A (-(x * y0)) ∂sd.measure))
  exact hDCT

theorem poissonAux_po_weightFourier_aestronglyMeasurable :
    AEStronglyMeasurable (weightFourier sd W) R.sheets.mul :=
  poissonAux_po_weightFourier_continuous (sd := sd) (W := W) |>.aestronglyMeasurable

theorem poissonAux_po_absS_one_isUnit (S : SData F CE condη) (y : S.FS)
    (hy : S.absS y = 1) : IsUnit y := by
  have hfin (v : S.Sf) : absFin v.1 (y.1 v) ≠ 0 := by
    intro hz
    have hprod : (∏ v' : S.Sf, absFin v'.1 (y.1 v')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) hz
    have hzero : S.absS y = 0 := by
      unfold SData.absS
      rw [hprod]
      simp
    rw [hy] at hzero
    norm_num at hzero
  have harch (w : InfinitePlace F) : Complex.normSq (y.2 w) ≠ 0 := by
    intro hz
    have hprod : (∏ w' : InfinitePlace F, Complex.normSq (y.2 w')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) hz
    have hzero : S.absS y = 0 := by
      unfold SData.absS
      rw [hprod]
      simp
    rw [hy] at hzero
    norm_num at hzero
  have hfin' (v : S.Sf) : y.1 v ≠ 0 := by
    intro h
    apply hfin v
    simp [h, absFin]
  have harch' (w : InfinitePlace F) : y.2 w ≠ 0 := by
    intro h
    exact harch w (by simp [h])
  simpa [Prod.isUnit_iff, Pi.isUnit_iff] using And.intro hfin' harch'


end Poisson

end ArtinPrimitiveRoots.A2
