import ArtinPrimitiveRoots.A2.Poisson.MissingPart010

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
/-- `prop:probe-low`, 05:194–246, with the corrected split-character input from `sol-gate-a2b`. -/
theorem prop_probe_low (η : HeckeChar F)
    (hSplit : GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η) :
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
    ‖probe R W (Z ^ a) (Z ^ b) Z‖ ≤ C * Z ^ (933 / 2000 + ε) := by
  intro ε hε
  obtain ⟨Cp, hCp, hpoint⟩ := poissonAux_po_probe_low_pointwise R W ε hε
  have hMass : R.sheets.sheet 1 (omegaAt R 1) < ⊤ := by
    simpa only [omegaAt, bridgeOmegaAt] using (a2_bridge_SHEET R.sheets 1 one_pos).2.1
  let V : ℝ := (R.sheets.sheet 1).real (omegaAt R 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨Cp * (V + 1), mul_pos hCp (by linarith), ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := by linarith
  have hOnUnits : ∀ y ∈ omegaAt R 1,
      ‖onUnits (probeIntegrand R W (Z ^ a) (Z ^ b) Z) y‖ ≤
        Cp * Z ^ (933 / 2000 + ε) := by
    intro y hy
    by_cases hu : IsUnit y
    · have hmem : (hu.unit : S.FS) ∈ omegaAt R 1 := by
        rw [hu.unit_spec]
        exact hy
      simpa only [onUnits, dite_eq_left hu] using hpoint Z hZ hu.unit hmem
    · simp only [onUnits, dite_eq_right hu, norm_zero]
      exact mul_nonneg hCp.le (Real.rpow_nonneg hZpos.le _)
  have hIntegral :
      ‖∫ y in omegaAt R 1, onUnits (probeIntegrand R W (Z ^ a) (Z ^ b) Z) y
          ∂(R.sheets.sheet 1)‖ ≤ (Cp * Z ^ (933 / 2000 + ε)) * V :=
    norm_setIntegral_le_of_norm_le_const hMass hOnUnits
  calc
    ‖probe R W (Z ^ a) (Z ^ b) Z‖ =
        ‖∫ y in omegaAt R 1, onUnits (probeIntegrand R W (Z ^ a) (Z ^ b) Z) y
          ∂(R.sheets.sheet 1)‖ := rfl
    _ ≤ (Cp * Z ^ (933 / 2000 + ε)) * V := hIntegral
    _ = (Cp * V) * Z ^ (933 / 2000 + ε) := by ring
    _ ≤ (Cp * (V + 1)) * Z ^ (933 / 2000 + ε) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hCp.le) (Real.rpow_nonneg hZpos.le _)


end Poisson

end ArtinPrimitiveRoots.A2
