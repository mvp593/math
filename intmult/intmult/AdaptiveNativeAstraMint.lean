/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintCompact
import AdaptiveNativeDenseMint

/-! Complete formula/control mint. The only control input is
`((binary P,binary S),(tally p,tally m),(tally s,tally q),tally i)`.
The binary shift table, selected shift, signed Pascal coefficients, numbered
tiles, clock phase table, active paths and long control tallies are all
computed by the command itself. -/
namespace AdaptiveTape.NativeSite.AstraMint.Job
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 900000

theorem built : Built := NativePoly.phaseAtlas_live (fun j => j.c.a.prime) prime degree

/-- Materialize the exact `Slice.family` program wire, preserving the live
source. A single command and exponent work for all admissible shifts,
stages, queries, prime sizes and positive spectator dimensions. -/
theorem compact_wire : ∃ e, BoundedTask (due e) (due e)
    (fun j => send (j.compact,j.c.x)) (fun j => send j.c.family.toProgram.wire) := by
  obtain ⟨e,h⟩ := wire
  exact liftTask built h

/-- Produce and execute the same control tape. -/
theorem compact_execute : ∃ e, BoundedTask (due e) (due e)
    (fun j => send (j.compact,j.c.x)) (fun j => send j.c.family.toProgram.out) := by
  obtain ⟨e,h⟩ := execute
  exact liftTask built h

#print axioms compact_wire
#print axioms compact_execute
end
end AdaptiveTape.NativeSite.AstraMint.Job
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
