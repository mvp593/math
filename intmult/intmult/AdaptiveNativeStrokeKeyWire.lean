/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDecodeKey
import AdaptiveNativeStrokeUndoScans

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open NativeSite.AstraMint.StrokeMicro NativeSite.AstraMint.StrokeLocalKeys ScanRaw StrokeUndoScans42
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512

abbrev KeyInput := (Tally × Tally × Tally) × Raw

def keyWire (z : KeyInput) : Header := shape ((z.1.2.1,z.1.2.2),negRawCoeff (z.1.1,z.2))

theorem keyWire_poly : Poly keyWire := by
  have a : Easy (fun z : KeyInput => (z.1.2.1,z.1.2.2)) := by fun_prop
  have b : Easy (fun z : KeyInput => (z.1.1,z.2)) := by fun_prop
  exact (a.poly.pair (b.poly.compose negRawCoeff_poly)).compose shape_poly

variable {p k f m : ℕ} [NeZero (2^f)]

theorem keyWire_encode (s : Scan p k f m) :
    keyWire ((tally (2^f),tally (hammingReserve p k),tally m),rawScan s) = encode (inverseField s) := by
  have e : negRawCoeff (tally (2^f), rawScan s) = rawScan (inverseField s) := by
    cases s with
    | sign b a => exact negRawCoeff_sign b a
    | feed t a c =>
      cases t with
      | inl u => exact negRawCoeff_feed_inl u a c
      | inr j => exact negRawCoeff_feed_inr j a c
    | pull b j a c => exact negRawCoeff_pull b j a c
    | post b j a c => exact negRawCoeff_post b j a c
  exact congrArg (fun r => shape ((tally (hammingReserve p k),tally m),r)) e

#print axioms keyWire_poly
#print axioms keyWire_encode
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
