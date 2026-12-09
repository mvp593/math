/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Multiscale.PlanStageLocalCodes
import Submission.Cube.PlanStageTrees
import Submission.Cube.PlanStageLocalCodesDry

set_option autoImplicit false

/-! # Work item D2, closed: the local-label numerics and the trees stage

`localCodes` is the `LocalCodes` interface of `PlanStageTreesDry` (red source codes `srcCN`,
destination test `dstWN`, packed local index `pkWN` of `PlanStageLocalCodesMath`, with the
`Dry` derivations of `PlanStageLocalCodesDry`), and `stage_trees` is
`PlannerSpec.stage_trees` without hypotheses.

Cube port of `Multiscale/PlanStageLocalCodes.lean` (credit to its authors). Only the declarations
that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees

/-- The local-label numerics of the free rectangles. -/
noncomputable def localCodes : LocalCodes where
  srcC := srcCN
  dstW := dstWN
  pkW := pkWN
  src_spec := fun k e l he hl => src_spec' k e l he hl
  dst_spec := fun k j v hj => dst_spec' k j v hj
  pk_spec := fun k j v hj _ => pk_spec' k j v hj
  src_dry := by intro κ c π hc e l he hl _ _; exact src_dryL hc he hl
  dst_dry := by intro κ c π hc j u hj hu _ _; exact dst_dryL hc hj hu
  pk_dry := by intro κ c π hc j u hj hu _ _; exact pk_dryL hc hj hu

/-- **D2** (`PlannerSpec.stage_trees`). -/
theorem stage_trees : b3.Dry small TTrees trees := stage_trees' localCodes

end Cube.PlanStageTrees
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
