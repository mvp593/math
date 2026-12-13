/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePaddedRead

/-! # Inverse-merge semantics of the actual stride labels

For every actual stage `j : StrideStage cutoff parameter`, merging
`strideLabels j` (the checked forward gather output
`forwardLabels p b (labelFullControls i)`) with
`mergeFlatFragmentLabelStage` from `P` empty rows and trimming each
merged row to the stock width `w = liveWidthStock p b` returns
exactly `flatRows p`.

Proof route (guide 01 §2): `strideLabels j` is definitionally the
ordered fragment bank of the generated gather over the stock chunks
of `p = j.1.packet.1` at fragment `b = j.1.fragment`, with
`q = (labelFullControls i).1.length` intervals of stride
`u = (labelFullControls i).2.1.length` and the controls' zero record;
conformance (`labelFullControls_conform`) identifies the parked
tallies with `tally P`, `tally w`.  Hence
`generatedFragmentGather_roundTrip` applies verbatim.  Its cover
hypothesis `w ≤ q * u` is the lower cover bound of
`Geometry.Valid` for the stage geometry at word `S0 = tailCount p b`
(`Geometry.valid_of_live` from the stage's own `batchFits`, as in
`labelHeaderControls_conform`), transported along
`liveWidthStock p b = 2^b * S0` and the tally lengths of
`labelFullControls`.  Finally the stock chunks flatten to
`flatRows p` (`stockChunks_flatten`, `parentBank`). -/

namespace AdaptiveNativeMergeSem

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLiveSignedJoin
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePaddedRead
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}

/-- Every tally is the tally of its length (reproved; the stock copy
in `AdaptiveNativeLiveFragment` is local to that file's proof). -/
private theorem tally_length_eq (t : Tally) : tally t.length = t := by
  induction t with
  | nil => rfl
  | cons bb ts ih => cases bb <;> simp [ih]

/-- **Cover** `w ≤ q * u` for the actual stage controls, from
`geometry.cover` via `Geometry.Valid` at word `S0`: the third
component of `Geometry.Valid g S0` is
`g.width * S0 ≤ (g.batches * g.labels) * (g.stride * S0)`, i.e.
`liveWidthStock p b ≤ q * u` after the tally-length identifications
of `labelFullControls_eq`. -/
theorem liveWidth_le_count_mul_stride (j : StrideStage cutoff parameter) :
    liveWidthStock j.1.packet.1 j.1.fragment ≤
      (labelFullControls j.1).1.length * (labelFullControls j.1).2.1.length := by
  have hS0 : 0 < tailCount j.1.packet.1 j.1.fragment :=
    tailCount_pos j.1.packet.1 j.1.fragment
  have hV : Geometry.Valid j.1.geometry
      (tailCount j.1.packet.1 j.1.fragment) := by
    unfold RectStageInput.geometry
    exact Geometry.valid_of_live j.1.batchFits
      (Nat.mul_pos j.1.labelsPositive
        (Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive)) hS0
  obtain ⟨_, _, hcover, _⟩ := hV
  have hw : liveWidthStock j.1.packet.1 j.1.fragment =
      j.1.geometry.width * tailCount j.1.packet.1 j.1.fragment := by
    have hwidth : j.1.geometry.width = 2 ^ j.1.fragment := rfl
    rw [hwidth]
    unfold liveWidthStock middleExtent
    ring
  have hq : (labelFullControls j.1).1.length =
      j.1.geometry.batches * j.1.geometry.labels := by
    rw [labelFullControls_eq j.1]; simp
  have hu : (labelFullControls j.1).2.1.length =
      j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment := by
    rw [labelFullControls_eq j.1]; simp
  rw [hw, hq, hu]
  exact hcover

/-- `strideLabels j` is the ordered generated fragment bank over the
stock chunks: the forward gather state of `forwardLabels` is the
`generatedFragmentGather_roundTrip` state once the conforming
tallies are rewritten by their lengths (`labelFullControls_conform`
gives `ctl.2.2.2.1 = tally P` and `ctl.2.2.2.2 = tally w`; the count
and stride tallies are tallies of their own lengths). -/
theorem strideLabels_eq_generatedBank (j : StrideStage cutoff parameter) :
    strideLabels j =
      orderedFlatFragmentBank
        (tally (stockChunks j.1.packet.1 j.1.fragment).length,
          tally (labelFullControls j.1).2.1.length)
        (runStages gatherFragmentIntervalStage
          (fragmentOffsets (tally (labelFullControls j.1).1.length)
            (tally (labelFullControls j.1).2.1.length))
          (((tally (stockChunks j.1.packet.1 j.1.fragment).length,
              tally (liveWidthStock j.1.packet.1 j.1.fragment)),
            (stockChunks j.1.packet.1 j.1.fragment).flatten),
            (tally (labelFullControls j.1).2.1.length,
              zeroOfControls (labelFullControls j.1)), [])).2.2 := by
  obtain ⟨_hP, _hw, hwT, hPT, _hfit, _hpad⟩ := labelFullControls_conform j.1
  have hctl := tally_length_eq (labelFullControls j.1).2.1
  have hctl1 := tally_length_eq (labelFullControls j.1).1
  unfold strideLabels forwardLabels forwardInput forwardState
  simp only []
  rw [hPT, hwT, hctl, hctl1, stockChunks_length]

set_option maxHeartbeats 1600000 in
/-- **Inverse-merge semantics at an actual stage (pristine bank).**
Merging `strideLabels j` from `P = prefixCount p` empty rows and
trimming each merged row to `w = liveWidthStock p b` returns
`flatRows p` exactly, for every `j : StrideStage cutoff parameter`
(no purity assumption on `j` beyond being a stage: the packet is
`p = j.1.packet.1` throughout). -/
theorem strideLabels_merge_trim_eq_flatRows (j : StrideStage cutoff parameter) :
    (runStages mergeFlatFragmentLabelStage (strideLabels j)
        (List.replicate (prefixCount j.1.packet.1) [])).flatMap
          (fun row => row.take (liveWidthStock j.1.packet.1 j.1.fragment)) =
      flatRows j.1.packet.1 := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hpos : 0 < liveWidthStock j.1.packet.1 j.1.fragment :=
    liveWidthStock_pos j.1.packet.1 j.1.fragment ⟨j.2, hb⟩
  have hround := generatedFragmentGather_roundTrip
    (stockChunks j.1.packet.1 j.1.fragment)
    (liveWidthStock j.1.packet.1 j.1.fragment)
    (labelFullControls j.1).1.length
    (labelFullControls j.1).2.1.length
    (zeroOfControls (labelFullControls j.1))
    (stockChunks_uniform j.1.packet.1 j.1.fragment hb)
    (liveWidth_le_count_mul_stride j)
  have hflat : (stockChunks j.1.packet.1 j.1.fragment).flatten =
      flatRows j.1.packet.1 :=
    stockChunks_flatten j.1.packet.1 j.1.fragment hb hpos
  rw [stockChunks_length] at hround
  rw [strideLabels_eq_generatedBank j, stockChunks_length]
  exact hflat ▸ hround

#print axioms liveWidth_le_count_mul_stride
#print axioms strideLabels_eq_generatedBank
#print axioms strideLabels_merge_trim_eq_flatRows

end AdaptiveNativeMergeSem
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
