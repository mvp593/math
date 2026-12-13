/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeSlotCore

namespace AdaptiveTape.InterchangeFrameExec
open OAI.Computability.NearSquareRoot InterchangeROMBinary

/-- Wide-width binary packets above a fixed cutoff. -/
abbrev WidePacket (cutoff : ℕ) := { p : Packet // cutoff < p.n }

end AdaptiveTape.InterchangeFrameExec

namespace AdaptiveTape.InterchangePivotHeader
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec

/-- The raw packet-description header tuple for a wide packet. -/
def packetHeader {cutoff : ℕ} (i : WidePacket cutoff) : InterchangeROMBinary.Header :=
  (tally i.1.n, Strip.Dims.shape i.1.P, Strip.Dims.shape i.1.G, Strip.Dims.shape i.1.B)

/-- The 9 unary stage parameters generated from `p.description`:
`(m, p, k, q, a, N, ord, half, slotWidth)`. -/
abbrev StageParams :=
  Tally × Tally × Tally × Tally × Tally × Tally × Tally × Tally × Tally

/-- Full stage header carried by `stageRegime`:
1. The exact geometry pair `(header, (tally fragment, tally reserve))` needed by
   `WideStageData.geometry`, `prepareInterchangeSlotView`, and `prepareInterchangePostMain`.
2. The 9 unary stage parameters from `generateStageData` + `slotWidth`. -/
abbrev StageHeader :=
  (InterchangeROMBinary.Header × (Tally × Tally)) × StageParams

/-- Assemble the shared wire from its geometry and generated parameters. -/
def stageWire {cutoff : ℕ} (i : WidePacket cutoff) (fragment reserve : ℕ)
    (parameters : StageParams) : StageHeader :=
  ((packetHeader i, (tally fragment, tally reserve)), parameters)

end AdaptiveTape.InterchangePivotHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
