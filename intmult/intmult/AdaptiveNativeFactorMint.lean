/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveLabelRun
import AdaptiveNativeDyadicGeometry

/-!
# Uniform linear packet-volume mint for the compact label factors

Given `Staff.Realizes (descRegime cutoff)` certificates for the batch,
shift and clock counts (`batches`, `shifts`, `clocks`), and the
already-realized label count `stageLabelCount parameter i.1.n`
(`stageLabelCount_realizes` in `AdaptiveInterchangePivotHeader`),
mint the four unary tallies into one `BoundedTask` from the packet
description `i.1.description` to

  `send ((tally (batches i), tally (stageLabelCount parameter i.1.n)),
         (tally (shifts i), tally (clocks i)))`

with both clocks exactly the packet volume
`AdaptivePacketDirect.volume i.1`.

**Exact order check.** `AdaptiveNativeCompactLabelGeometry.compactLabelFactors`
is *definitionally*

```
((tally i.geometry.batches, tally i.geometry.labels),
 (tally i.geometry.shifts, tally i.geometry.clocks))
```

i.e. `(B, N)` first and `(R, C)` second, labels second *within* the
first pair and shifts before clocks within the second pair. The
output tuple below is in exactly this order (verified by
`compactLabelFactors_order`, `rfl`).

**Construction.** Each count is realized, so `Carry.Figure.of_spoken`
makes a `Figure` and `PhysicalWalsh.Mint.tally` mints its unary
tally under `descRegime cutoff`; `PhysicalWalsh.Mint.pair` assembles
the nested pair. `PhysicalWalsh.Mint.bounded` then gives a
`BoundedTask` at cost `C * (description.count + 1)^d + size (output)`
from `(descRegime cutoff).header = fun i => i.1.description`.
The cost is a `Dom` over `description.count` (polynomial part plus
`Has.extent` for the output size), so `dom_description_le_volume`
bounds it by a uniform multiple `K` of the packet volume — no
arbitrary width factor is introduced — and `BoundedTask.bound`
reclocks both clocks to the volume itself.
-/

namespace AdaptiveTape.NativeFactorMint

set_option maxHeartbeats 1000000

open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}
variable {batches shifts clocks : WidePacket cutoff → ℕ}

/-- **Exact `compactLabelFactors` order** (definitionally `rfl`):
`((tally batches, tally labels), (tally shifts, tally clocks))`. -/
theorem compactLabelFactors_order (j : RectStageInput cutoff parameter) :
    compactLabelFactors j =
      ((tally j.geometry.batches, tally j.geometry.labels),
        (tally j.geometry.shifts, tally j.geometry.clocks)) := rfl

/-- The output value minted below, in compact-label-factor order. -/
def factorTuple (batches shifts clocks : WidePacket cutoff → ℕ)
    (parameter : ℕ) (i : WidePacket cutoff) :
    (Tally × Tally) × (Tally × Tally) :=
  ((tally (batches i), tally (stageLabelCount parameter i.1.n)),
    (tally (shifts i), tally (clocks i)))

/-- **Uniform linear packet-volume factor mint.** From the three
given `descRegime`-realizations of batches, shifts and clocks (labels
are `stageLabelCount`, realized by `stageLabelCount_realizes`), a
single `BoundedTask` at time `= space = packet volume` sends the
packet description to `send (factorTuple i)`, i.e. to
`send ((tally batches, tally labels), (tally shifts, tally clocks))`
in the exact `compactLabelFactors` order. -/
theorem factorMint_bounded
    (hBatches : Staff.Realizes (descRegime cutoff) batches)
    (hShifts : Staff.Realizes (descRegime cutoff) shifts)
    (hClocks : Staff.Realizes (descRegime cutoff) clocks) :
    BoundedTask (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i => i.1.description)
      (fun i => send (factorTuple batches shifts clocks parameter i)) := by
  -- Labels: `stageLabelCount` is realized in the description regime.
  have hLabels : Staff.Realizes (descRegime cutoff)
      (fun i => stageLabelCount parameter i.1.n) :=
    stageLabelCount_realizes cutoff parameter
  -- Mint each unary tally under `descRegime cutoff`.
  have mintB : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ batches) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hBatches)
  have mintL : PhysicalWalsh.Mint (descRegime cutoff)
      (tally ∘ (fun i => stageLabelCount parameter i.1.n)) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hLabels)
  have mintR : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ shifts) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hShifts)
  have mintC : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ clocks) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hClocks)
  -- Pair in the exact `compactLabelFactors` order: ((B, N), (R, C)).
  have mint : PhysicalWalsh.Mint (descRegime cutoff)
      (fun i => factorTuple batches shifts clocks parameter i) :=
    (mintB.pair mintL).pair (mintR.pair mintC)
  -- The tuple is `Has`-small, so its size is description-dominated.
  have hHas : (descRegime cutoff).Has
      (fun i => factorTuple batches shifts clocks parameter i) :=
    (Strip.Regime.Has.pair hBatches hLabels).pair
      (Strip.Regime.Has.pair hShifts hClocks)
  obtain ⟨d, C, hTask⟩ := PhysicalWalsh.Mint.bounded mint
  -- The minted cost is description-dominated: polynomial + output size.
  have hDomSize : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => size (factorTuple batches shifts clocks parameter i)) :=
    hHas.extent
  have hpoly : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => C * (i.1.description.count + 1) ^ d) :=
    ⟨d, C, fun _ => le_rfl⟩
  have hDomCost : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => C * (i.1.description.count + 1) ^ d +
        size (factorTuple batches shifts clocks parameter i)) :=
    hpoly.add hDomSize
  obtain ⟨K, hK⟩ :=
    dom_description_le_volume (p := fun i : WidePacket cutoff => i.1) hDomCost
  -- Reclock the minted task at the packet volume itself.
  have hclock : ∀ i : WidePacket cutoff,
      C * (i.1.description.count + 1) ^ d +
          size (factorTuple batches shifts clocks parameter i) + 1 ≤
        (K + 1) * (AdaptivePacketDirect.volume i.1 + 1) := by
    intro i
    have h := hK i
    have hexp : (K + 1) * (AdaptivePacketDirect.volume i.1 + 1) =
        K * AdaptivePacketDirect.volume i.1 +
          (K + AdaptivePacketDirect.volume i.1 + 1) := by ring
    rw [hexp]
    omega
  refine (hTask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)).bound (K + 1) (K + 1) hclock hclock

#print axioms compactLabelFactors_order
#print axioms factorMint_bounded

end AdaptiveTape.NativeFactorMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
