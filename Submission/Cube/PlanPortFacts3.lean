/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.PlanStageParams

set_option autoImplicit false

/-! # Cube read-backs of the parameter tuple for the ported tree stage (helper)

Cube analogues of the read-back lemmas `params_L`, `params_d`, `params_blk`, `params_r`,
`params_m`, `params_a`, `params_W`, `blk_look`, `r_look` of `Multiscale/PlanCanParams.lean`
(credit to its authors), for the cube tuple `Cube.PlannerSpec.params` (same slots). They are
read by the cube port of the D2 trees stage (`Cube/PlanStageTrees*.lean`,
`Cube/PlanStageLocalCodes*.lean`); proofs copied from there, with the cube
`Cube.PlanStageParams.blkN_eq`/`rN_eq`. -/

namespace Cube.PlanPortFacts3
open OAI.PowerSaving OAI.PowerSaving.RAM
open Cube.PlannerSpec
open Cube.Policy (beta L d)
noncomputable section

theorem params_L (k : ℕ) : (params k).1.2.1 = L k := rfl
theorem params_d (k : ℕ) : (params k).1.2.2 = d k := rfl
theorem params_blk (k : ℕ) : (params k).2.1.2.2.2.1 = Tape.tab (L k) (blkN k) := rfl
theorem params_r (k : ℕ) : (params k).2.1.2.2.2.2 = Tape.tab (L k) (rN k) := rfl
theorem params_m (k : ℕ) : (params k).2.2.2.2.1 = Cube.WidthPlan.m k := rfl
theorem params_a (k : ℕ) : (params k).2.2.2.2.2.2.2.1 = Cube.WidthPlan.a k := rfl
theorem params_W (k : ℕ) : (params k).2.2.2.2.2.2.2.2.1 = Cube.WidthPlan.W k := rfl

theorem blk_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.1.look p 0 = Cube.WidthPlan.blk k p := by
  simp only [params_blk, Tape.look_tab, p.2, ↓reduceIte, Cube.PlanStageParams.blkN_eq]

theorem r_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.2.look p 0 = (Cube.WidthPlan.shape k).r p := by
  simp only [params_r, Tape.look_tab, p.2, ↓reduceIte, Cube.PlanStageParams.rN_eq]

end
end Cube.PlanPortFacts3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
