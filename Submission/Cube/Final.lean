/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.PlanStageCodes
import Submission.Cube.PlanStageKeys
import Submission.Cube.PlanStageLocalCodes
import Submission.Cube.PlanStageRanks
import Submission.Cube.PlanStageVTapes
import Submission.Cube.PlanStageEnds
import Submission.Cube.PlanStageRoutes
import Submission.Cube.PlanStageSpectra
import Submission.Cube.PlanStageLabels
import Submission.Cube.BankInst
import Submission.Cube.CountingBank
import Submission.Cube.PlanAssemble

/-!
# The 2.2076 cube: final wiring

The proved (ported) planner stages fill `Cube.PlannerSpec.Stages`. The planner
fields of `Cube.TopLevel.Inputs` are rebuilt from a proved `Stages` (`toInputs`), the bank part is
`Cube.BankInst.mkBankFields`. The bank counting bounds are `Cube.Counting.bb_*`; the assembly stage is
passed as a hypothesis until it is proved.
-/

open Filter OAI.PowerSaving OAI.PowerSaving.RAM

namespace Cube.Final

open Cube.PlannerSpec

/-- All planner stages, from the ported proofs plus the assembly stage. -/
theorem stages_of (hA : b13.Dry small Prep target) : Stages :=
  ⟨Cube.PlanStageParams.stage_params, Cube.PlanStageCodes.stage_codes,
    Cube.PlanStageKeys.stage_keys, Cube.PlanStageTrees.stage_trees,
    Cube.PlanStageRanks.stage_ranks, Cube.PlanStageVTapes.stage_vtapes,
    Cube.PlanStageEnds.stage_ends', Cube.PlanStageRoutes.stage_routes',
    Cube.PlanStageSpectra.stage_spectra, Cube.PlanStageCharged.stage_charged',
    Cube.PlanStageLabels.stage_labels', stage_events, stage_grades, hA⟩

/-- The cube inputs from a proved `Stages` and the bank fields. -/
noncomputable def toInputs (H : Stages) (B : BankFields) : TopLevel.Inputs where
  plan := CPlan
  Q := Q
  prepare := (planner_of H).choose
  prepareWork := fun k => (planner_of H).choose_spec.choose * (planSize k + 1)
  prepareDegree := (planner_of H).choose_spec.choose_spec.choose
  prepare_ok := (planner_of H).choose_spec.choose_spec.choose_spec
  bank := B.bank
  bankOrd := B.bankOrd
  bankCalls := B.bankCalls
  bankDegree := B.bankDegree
  bank_ok := B.bank_ok
  widthConst := B.widthConst
  width_le := B.width_le
  weightConst := B.weightConst
  weight_le := B.weight_le
  prepareK := 2 * (planner_of H).choose_spec.choose
  prepareC := 0
  prepare_work_le := prepare_le_form _
  bankK := B.bankK
  bankC := B.bankC
  bank_work_le := B.bank_work_le

end Cube.Final

namespace Cube.Final

open Cube.PlannerSpec

/-- The bank fields: the concrete bank (`BankInst`) with the counting bounds (`Counting*`). -/
noncomputable def bankFields : BankFields :=
  Cube.BankInst.mkBankFields 2 Cube.Counting.bb_width_le 10 Cube.Counting.bb_weight_le
    (132 * 3000 + 124000000) 10 Cube.Counting.bb_bank_work_le

/-- The race statement at `cubeUpper`, given the assembly stage. -/
theorem race_bound_of (hA : b13.Dry small Prep target) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  Cube.TopLevel.race_bound_cube (toInputs (stages_of hA) bankFields)

end Cube.Final

namespace Cube.Final

/-- **The 2.2076 race statement**, unconditional. -/
theorem race_bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  race_bound_of Cube.PlanAssemble.stage_assemble'

end Cube.Final
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
