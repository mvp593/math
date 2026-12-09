/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Multiscale.PlanRects
import Submission.Multiscale.BoundaryRAM

set_option autoImplicit false

/-! # The complete multiscale boundary plan of one grade pair -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.Transport
noncomputable section

variable (S : Shape) (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L)

/-- The aux chirp of one column. -/
def auxChirpCol (p : Pair m S.auxDim) : F := ∑ i : Fin S.auxDim, p.1 (.inr i) * p.2 (.inr i)

def chirpChart : S.PChart m f := ColumnChart.chart (Equiv.refl _) (S.auxChirpCol m ∘ colSplit)

/-- A chirp phase on `W` labels with `R` rows: a signed diagonal, no bundle axes. -/
def chirpPhase (R : ℕ) : Multiscale.BoundaryRAM.Phase.T :=
  ((AdaptiveDFT.FreeRectangleEndpointsRAM.config (m + S.auxDim) m 0 f 1, R),
    Tape.tab (2 ^ S.labelBits) fun l => (l, (S.chirpChart m f).tape))

def boundaryPlan : Multiscale.BoundaryRAM.Plan.T :=
  let Rs := (2 * t).choose src
  let Rd := (2 * t).choose dst
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  (((S.chirpPhase m f Rs, Tape.tab S.d fun i => ((f, Rs), S.ingressLevel B m i)),
    (S.freePrepared B m f t src dst,
      (Tape.tab S.d fun i =>
        (((f, Rd), S.egressLevel B m (S.d - 1 - i)), ((Rd, V), S.egressFold B (S.d - 1 - i))),
       S.chirpPhase m f Rd))),
    S.chargedPrepared m f t src dst hL)

/-- All boundary plans, indexed by source and destination grade. -/
def boundaryPlans : Tape (Tape Multiscale.BoundaryRAM.Plan.T) :=
  Tape.tab (t + 1) fun s => Tape.tab (t + 1) fun d => S.boundaryPlan B m f t s d hL

end
end Multiscale.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
