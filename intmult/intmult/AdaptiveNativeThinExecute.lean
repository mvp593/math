/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInput
import AdaptiveNativeThinCutMarks
import AdaptiveNativeAstraFourierEdge

namespace AdaptiveTape.NativeFourier.ThinRun.Event
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

/-- All controls are generated on the reached input. In particular the
comparison bits depend only on the physical exchange ordinal and header. -/
theorem controls (b : Bool) : Controls b := by
  have hi := input_fits (b := b) Mask.ctx_fits
  have read := Fast.easy hi (Easy.snd.compose Easy.fst)
  have stamped := (Fast.easy hi Easy.fst).pair read
  have depth := read.thenDo (Mask.depth_task.on c)
  exact ⟨readParams Mask.ctx_fits Mask.thin,
    stamped.thenDo (Mask.coordinates c nextSlot),
    CutHeader.header hi depth,
    read.thenDo (Mask.doubled.on c),
    CutMarks.marks_fast hi (read.thenDo (Mask.rows_task.on c)),
    stamped.thenDo (Mask.event b)⟩

theorem execute (b : Bool) : Nonempty (Script b) := run (controls b)

#print axioms controls
#print axioms execute
end
end AdaptiveTape.NativeFourier.ThinRun.Event
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
