import ArtinPrimitiveRoots.A2.Poisson.MissingPart039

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

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
variable (HC : EulerCorrection R η U)
variable (HA : HeckeAnalysis F)
theorem poissonAux_po_gaussian_shear_majorant_integrable (C : ℝ) :
    Integrable (fun t : ℝ × ℝ × ℝ => C * Real.exp (-(t.1 + t.2.2) ^ 2) *
      (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ)) volume := by
  let tail : ℝ → ℝ := fun x => (1 + |x|) ^ (-2 : ℝ)
  let gauss : ℝ → ℝ := fun x => Real.exp (-x ^ 2)
  have htail : Integrable tail volume := by
    simpa [tail, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume)
        (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2))
  have hgauss : Integrable gauss volume := by
    simpa [gauss] using
      (integrable_exp_neg_mul_sq (b := 1) (by norm_num : (0 : ℝ) < 1))
  let E := ℝ × ℝ × ℝ
  let μ : Measure E := volume
  let f : Module.Dual ℝ E :=
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let v : E := (1, (0, 0))
  have hfv : f v = 0 := by rfl
  let L : E ≃ₗ[ℝ] E := LinearEquiv.transvection hfv
  letI : BorelSpace E := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure ℝ) := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hdetUnit : LinearEquiv.det L = 1 := by
    simp [L, LinearEquiv.transvection.det_eq_one]
  have hdet : LinearMap.det L.toLinearMap = 1 := by
    rw [← LinearEquiv.coe_det]
    exact congrArg (fun u : ℝˣ => (u : ℝ)) hdetUnit
  have hdet0 : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [hdet]
    norm_num
  letI : Measure.IsAddHaarMeasure μ := by
    dsimp [μ, E]
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    infer_instance
  have hmap : Measure.map L.toLinearMap μ = μ := by
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := μ) (f := L.toLinearMap) hdet0]
    simp [hdet]
  have hL_apply (t : E) : L t = (t.1 + t.2.2, t.2) := by
    rw [LinearEquiv.transvection.apply hfv t]
    change t + t.2.2 • (1, (0, 0)) = (t.1 + t.2.2, t.2)
    apply Prod.ext
    · change t.1 + t.2.2 • (1 : ℝ) = _
      simp
    · apply Prod.ext
      · change t.2.1 + t.2.2 • (0 : ℝ) = _
        simp
      · change t.2.2 + t.2.2 • (0 : ℝ) = _
        simp
  have hLfun : (fun t : E => L t) = fun t => (t.1 + t.2.2, t.2) :=
    funext hL_apply
  have hLmeas : Measurable L.toLinearMap := by
    change Measurable (fun t : E => L t)
    rw [hLfun]
    fun_prop
  have hMP : MeasurePreserving L.toLinearMap μ μ := ⟨hLmeas, hmap⟩
  have hbaseProd : Integrable (fun t : E => gauss t.1 * (tail t.2.1 * tail t.2.2))
      (volume.prod (volume.prod volume)) :=
    hgauss.mul_prod (htail.mul_prod htail)
  have hbase : Integrable (fun t : E => gauss t.1 * (tail t.2.1 * tail t.2.2)) μ := by
    dsimp [μ, E]
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    exact hbaseProd
  have hshear : Integrable (fun t : E =>
      gauss (t.1 + t.2.2) * (tail t.2.1 * tail t.2.2)) μ := by
    have hcomp := hMP.integrable_comp_of_integrable hbase
    convert hcomp using 1
    ext t
    simp [Function.comp_apply, hL_apply, gauss, tail]
  simpa [gauss, tail, mul_assoc, mul_left_comm, mul_comm] using hshear.const_mul C

theorem poissonAux_po_ideal_countable : Countable (Ideal (𝓞 F)) := by
  have hcover : (Set.univ : Set (Ideal (𝓞 F))) =
      ⋃ n : ℕ, {I | Ideal.absNorm I ≤ n} := by
    ext I
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨Ideal.absNorm I, le_rfl⟩
  have hcount : (Set.univ : Set (Ideal (𝓞 F))).Countable := by
    rw [hcover]
    exact Set.countable_iUnion (fun n => (Ideal.finite_setOfPred_absNorm_le n).countable)
  exact Set.countable_univ_iff.mp hcount

end PoissonSupplementary

end ArtinPrimitiveRoots.A2
