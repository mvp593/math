/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveArityCore
import AdaptivePacketSliceCore

namespace AdaptiveTape.MultiplierWorkDraft
open OAI.Computability.NearSquareRoot InterchangeROMBinary

def reserveSlotWidth (n fragment reserve main : ℕ) : ℕ :=
  (n-fragment) / (reserve+main+reserve)

theorem reserveSlotWidth_fits {n fragment reserve main : ℕ} (fit : fragment ≤ n) :
    fragment + (reserve+main+reserve)*reserveSlotWidth n fragment reserve main ≤ n := by
  have covers := Nat.div_mul_le_self (n-fragment) (reserve+main+reserve)
  unfold reserveSlotWidth
  rw [Nat.mul_comm (reserve+main+reserve)]
  exact (Nat.add_le_add_left covers _).trans_eq (Nat.add_sub_of_le fit)

open AdaptivePacketSlice in
/-- Move the fragment and tail into spectator dimensions. The active bank
still contains both reserve strips and every main slot. -/
def interchangeSlotView (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) : Slice :=
  let main := interchangeArity parameter p.n
  let width := reserveSlotWidth p.n fragment reserve main
  ⟨p,fragment,fragment,(reserve+main+reserve)*width,
    reserveSlotWidth_fits fits,reserveSlotWidth_fits fits⟩

end AdaptiveTape.MultiplierWorkDraft

namespace AdaptiveTape.InterchangeFrameExec
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptiveTape.MultiplierWorkDraft

/-- The main-slot slice view of a wide packet (fragment and tail moved to spectators). -/
def slotSlice (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) : AdaptivePacketSlice.Slice :=
  interchangeSlotView parameter p fragment reserve fits

end AdaptiveTape.InterchangeFrameExec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
