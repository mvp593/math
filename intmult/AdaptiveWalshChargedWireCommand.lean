/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedWire
import ChartBatch

/-! # Runtime command for charged Walsh wire rows

The runtime descriptor has the explicit unary `(L,b,t)` header, followed by
the support bit row and the ordered assignment-letter rows. The tape command
retains the header and concatenates the payload into one bit stream. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev WalshChargedWireHeader := Tally × (Tally × Tally)
abbrev WalshChargedWireRuntimeDescriptor :=
  WalshChargedWireHeader × (Word × Word)

/-- Runtime tape command: append the flattened assignments after the mask. -/
def walshChargedWireEmit (p : WalshChargedWireRuntimeDescriptor) :
    WalshChargedWireHeader × List Bool :=
  (p.1, p.2.1 ++ p.2.2)

@[fun_prop] theorem walshChargedWireEmit_easy : Easy walshChargedWireEmit := by
  unfold walshChargedWireEmit
  fun_prop

/-- A runtime descriptor for a typed support/assignment row. -/
def walshChargedWireRuntimePacket {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    WalshChargedWireRuntimeDescriptor :=
  ((tally L, (tally b, tally t)),
    (phrase L (walshChargedWireMaskCode r).val,
      phrase (b * r.supportMask.card) r.assignmentCode.val))

/-- Executing the runtime command emits exactly the checked physical wire
bits of the typed charged descriptor. -/
theorem walshChargedWireEmit_runtimePacket {L b t : ℕ}
    (r : WalshChargedWireRow L b t) :
    walshChargedWireEmit (walshChargedWireRuntimePacket r) =
      ((tally L, (tally b, tally t)), walshChargedWireBits r) := rfl

/-- The runtime flatten-and-append command has polynomial tape cost for
arbitrary descriptor packets. -/
theorem walshChargedWireEmit_bounded :
    ∃ C d : ℕ,
      let budget (p : WalshChargedWireRuntimeDescriptor) := C * (size p + 1)^d
      BoundedTask budget (fun p => size p + budget p)
        (fun p => send p) (fun p => send (walshChargedWireEmit p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := walshChargedWireEmit_easy.poly
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

/-- Emit a table of runtime descriptors while retaining row boundaries. -/
def walshChargedWireEmitBatch (rows : List WalshChargedWireRuntimeDescriptor) :
    List (WalshChargedWireHeader × List Bool) := rows.map walshChargedWireEmit

@[fun_prop] theorem walshChargedWireEmitBatch_easy :
    Easy walshChargedWireEmitBatch :=
  Easy.mapping walshChargedWireEmit_easy

/-- Batch emission has polynomial time in the runtime descriptor table size. -/
theorem walshChargedWireEmitBatch_bounded :
    ∃ C d : ℕ,
      let budget (rows : List WalshChargedWireRuntimeDescriptor) := C * (size rows + 1)^d
      BoundedTask budget (fun rows => size rows + budget rows)
        (fun rows => send rows) (fun rows => send (walshChargedWireEmitBatch rows)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := walshChargedWireEmitBatch_easy.poly
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

/-- Running the runtime command over the charged row table and decoding each
typed row recovers the exact charged rectangle enumeration. -/
theorem walshChargedWireEmit_table_decode (L b t : ℕ) :
    (walshChargedWireRows L b t).map walshChargedWireDecode =
      walshChargedRectangles L b t := walshChargedWireRows_decode L b t

/-- The bounded batch command emits exactly the wire payloads whose typed
descriptors decode to the pinned charged rectangle list. -/
theorem walshChargedWireEmitBatch_correct (L b t : ℕ) :
    walshChargedWireEmitBatch
        ((walshChargedWireRows L b t).map walshChargedWireRuntimePacket) =
      ((walshChargedWireRows L b t).map fun r =>
        ((tally L, (tally b, tally t)), walshChargedWireBits r)) ∧
      (walshChargedWireRows L b t).map walshChargedWireDecode =
        walshChargedRectangles L b t := by
  constructor
  · simp [walshChargedWireEmitBatch, walshChargedWireEmit_runtimePacket]
  · exact walshChargedWireRows_decode L b t

#print axioms walshChargedWireEmit_easy
#print axioms walshChargedWireEmit_runtimePacket
#print axioms walshChargedWireEmit_bounded
#print axioms walshChargedWireEmitBatch_bounded
#print axioms walshChargedWireEmit_table_decode
#print axioms walshChargedWireEmitBatch_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
