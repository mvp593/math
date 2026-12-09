/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.PlanStageParams

set_option autoImplicit false

/-! # Small cube facts for the ports of the multiscale planner stages

Read-back lemmas of the cube parameter tuple `Cube.PlannerSpec.params` (same slot layout as
`Multiscale.PlanCanParams.params`, so the multiscale names `params_r`, `params_blk`, … are
restated here for the cube tuple), used by the cube ports of the stages A1 (codes),
A2 (keys), C1 (ranks) and D1 (volume tapes). -/

namespace Cube.PlanPortFacts
open OAI.PowerSaving OAI.PowerSaving.RAM
open Cube.Policy (beta L d)
open Cube.PlannerSpec (params blkN rN)

theorem params_blk (k : ℕ) : (params k).2.1.2.2.2.1 = Tape.tab (L k) (blkN k) := rfl
theorem params_r (k : ℕ) : (params k).2.1.2.2.2.2 = Tape.tab (L k) (rN k) := rfl

end Cube.PlanPortFacts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
