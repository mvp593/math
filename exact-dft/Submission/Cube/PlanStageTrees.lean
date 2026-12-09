/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Multiscale.PlanStageTrees
import Submission.Cube.PlanStageTreesDry

set_option autoImplicit false

/-! # Work item D2: the trees stage

`stage_trees'` is `PlannerSpec.stage_trees` for any numeric interface `LocalCodes` of the
free-rectangle local labels (`PlanStageTreesDry`). Everything else of the stage (block states,
both trees, flags, folds, the leaf search and the directory filter) is derived without
hypotheses.

Open: an instance `localCodes : LocalCodes`. Its fields are, for key `e < nK k`:
* `srcC k e l = labelCode (srcLoc k e l)`: per position `p`, off `D` the common letter
  (`labelCode` of `σ.common`, stored in the key encoding), on `D` the letter
  `Coset.ins form_p flip_p (part x p)` with `x = unpackLocal (ell k e) l`, i.e. bits
  `dOff p ..< dOff p + r_p - 1` of `l` with the parity bit inserted at the pivot of `form_p`
  (form, flip and `dOff` are stored in the key encoding); summed with the shifts `off p`;
* `dstW k j u ≠ 0 ↔ Dst (key k j) (labelOf u)`: letters off `D` equal the common ones and
  `dot(form_p, y_p) + flip_p = 1` on `D` (`colN`-style word, a count over `L` positions);
* `pkW k j u = pack (ell) (localOf ...)`: per `p ∈ D` drop the pivot bit of the letter
  (`Coset.drop`) and place the `r_p - 1` remaining bits at `dOff p`;
each with a `Dry` derivation on any bench reaching `b3` (bit loops over `L` positions and
`labelBits`, as in `PlanStageTreesKit`).

Cube port of `Multiscale/PlanStageTrees.lean` (credit to its authors). Only the declarations that
read the width plan are copied, with `Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}`
replaced by the cube modules (cube read-backs of the parameter tuple in
`Cube/PlanPortFacts3.lean`); cube names in `Cube.PlanStageTrees` shadow the multiscale ones. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees

/-- **D2** (`PlannerSpec.stage_trees`), given the local-label numerics. -/
theorem stage_trees' (Lc : LocalCodes) : b3.Dry small TTrees trees := stage_trees_of Lc

end Cube.PlanStageTrees
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
