/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairFinish
import AdaptiveNativePaddedRead

/-! # Native retarget: replace a stride packet by its `mainRestored` packet

For any `j : StrideStage cutoff parameter`, `retarget j` is the same
stride stage with the packet replaced by
`mainRestored parameter j.1.packet.1 j.1.fragment j.1.reserve
j.1.fragmentFits`, keeping every other `RectStageInput` field
(`fragment`, `reserve`, `params`, `coefficients` and all positivity /
fit fields) unchanged.  Since `mainRestored` keeps `P, G, B, n, w` and
the row series of its parent (all `rfl` through `Slice.restore`), the
rectangular geometry, the header/full controls, `prefixCount`,
`liveWidthStock`, `tailCount` and the packet volume are preserved
definitionally.  Specialising to `j = D.job i` for
`D : Radices cutoff parameter`, whose packet is `pad i.1` and whose
fragment/reserve are those of `D.geometry`, the new packet is exactly
`Entry.target D.geometry i`, of volume at most twice `volume i.1`
(`volume (mainRestored … pad i.1) = volume (pad i.1) ≤ 2 * volume i.1`
by `pad_volume_le`). -/

namespace AdaptiveTape.NativeRetarget

open AdaptiveTape.NativeLiveFrame
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativePositivePacket
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeCompactLabelGeometry
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot

noncomputable section

variable {cutoff parameter : ℕ}

/-- **The retargeted stride stage.**  Same `RectStageInput` as `j`
except the packet is replaced by its `mainRestored` packet (same
`fragment`, `reserve`, `params`, `coefficients`); the wide-packet
proof is carried over since `mainRestored` keeps `n`. -/
def retarget (j : StrideStage cutoff parameter) : StrideStage cutoff parameter :=
  ⟨{ j.1 with
      packet := ⟨mainRestored parameter j.1.packet.1 j.1.fragment j.1.reserve
          j.1.fragmentFits, j.1.packet.2⟩,
      fragmentFits := by
        have h := mainRestored_geometry parameter j.1.packet.1 j.1.fragment
          j.1.reserve j.1.fragmentFits
        rw [h.1]; exact j.1.fragmentFits
      slotFits := by
        have h := mainRestored_geometry parameter j.1.packet.1 j.1.fragment
          j.1.reserve j.1.fragmentFits
        rw [h.1]; exact j.1.slotFits
      wordPositive := by
        have hw : (mainRestored parameter j.1.packet.1 j.1.fragment
            j.1.reserve j.1.fragmentFits).w = j.1.packet.1.w := rfl
        rw [hw]; exact j.1.wordPositive }, j.2⟩

/-! ## The new packet -/

/-- The new packet is by definition the `mainRestored` packet. -/
theorem retarget_packet (j : StrideStage cutoff parameter) :
    (retarget j).1.packet.1 =
      mainRestored parameter j.1.packet.1 j.1.fragment j.1.reserve
        j.1.fragmentFits := rfl

/-- The wide proof of the new packet is the old one (`n` unchanged). -/
theorem retarget_packet_wide (j : StrideStage cutoff parameter) :
    (retarget j).1.packet.2 = j.1.packet.2 := rfl

/-- `mainRestored` keeps `n, P, G, B, w` and the row series, so all are
preserved (`rfl` through `Slice.restore`). -/
theorem retarget_packet_geometry (j : StrideStage cutoff parameter) :
    (retarget j).1.packet.1.n = j.1.packet.1.n ∧
    (retarget j).1.packet.1.P = j.1.packet.1.P ∧
    (retarget j).1.packet.1.G = j.1.packet.1.G ∧
    (retarget j).1.packet.1.B = j.1.packet.1.B ∧
    (retarget j).1.packet.1.w = j.1.packet.1.w ∧
    (retarget j).1.packet.1.rows = j.1.packet.1.rows :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `prefixCount` (from `P` alone) is preserved. -/
theorem retarget_prefixCount (j : StrideStage cutoff parameter) :
    prefixCount (retarget j).1.packet.1 = prefixCount j.1.packet.1 := rfl

/-- `tailCount` (from `n, G, B` and the unchanged fragment) is preserved. -/
theorem retarget_tailCount (j : StrideStage cutoff parameter) :
    tailCount (retarget j).1.packet.1 (retarget j).1.fragment =
      tailCount j.1.packet.1 j.1.fragment := rfl

/-- `liveWidthStock` is preserved. -/
theorem retarget_liveWidthStock (j : StrideStage cutoff parameter) :
    liveWidthStock (retarget j).1.packet.1 (retarget j).1.fragment =
      liveWidthStock j.1.packet.1 j.1.fragment := rfl

/-- Volume (the price) is preserved: same rows, width and description. -/
theorem retarget_volume (j : StrideStage cutoff parameter) :
    AdaptivePacketDirect.volume (retarget j).1.packet.1 =
      AdaptivePacketDirect.volume j.1.packet.1 := rfl

/-! ## The unchanged stage fields, geometry and controls -/

theorem retarget_fragment (j : StrideStage cutoff parameter) :
    (retarget j).1.fragment = j.1.fragment := rfl

theorem retarget_reserve (j : StrideStage cutoff parameter) :
    (retarget j).1.reserve = j.1.reserve := rfl

theorem retarget_params (j : StrideStage cutoff parameter) :
    (retarget j).1.params = j.1.params := rfl

theorem retarget_coefficients (j : StrideStage cutoff parameter) :
    (retarget j).1.coefficients = j.1.coefficients := rfl

/-- The rectangular geometry is unchanged: it depends only on the row
count, `2 ^ fragment`, labels/shifts/clocks lengths and `w`, all
preserved. -/
theorem retarget_geometry (j : StrideStage cutoff parameter) :
    (retarget j).1.geometry = j.1.geometry := rfl

/-- Geometry fields, componentwise: labels, shifts (and the derived
batches/clocks/width/stride/paddedWidth/prefixes/suffix). -/
theorem retarget_geometry_fields (j : StrideStage cutoff parameter) :
    (retarget j).1.geometry.labels = j.1.geometry.labels ∧
    (retarget j).1.geometry.shifts = j.1.geometry.shifts ∧
    (retarget j).1.geometry.clocks = j.1.geometry.clocks ∧
    (retarget j).1.geometry.batches = j.1.geometry.batches ∧
    (retarget j).1.geometry.width = j.1.geometry.width ∧
    (retarget j).1.geometry.stride = j.1.geometry.stride ∧
    (retarget j).1.geometry.paddedWidth = j.1.geometry.paddedWidth ∧
    (retarget j).1.geometry.prefixes = j.1.geometry.prefixes ∧
    (retarget j).1.geometry.suffix = j.1.geometry.suffix := by
  rw [retarget_geometry]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The compact header controls are unchanged. -/
theorem retarget_labelHeaderControls (j : StrideStage cutoff parameter) :
    labelHeaderControls (retarget j).1 = labelHeaderControls j.1 := rfl

/-- The full generated controls are unchanged. -/
theorem retarget_labelFullControls (j : StrideStage cutoff parameter) :
    labelFullControls (retarget j).1 = labelFullControls j.1 := rfl

/-- The compact label factors are unchanged. -/
theorem retarget_compactLabelFactors (j : StrideStage cutoff parameter) :
    compactLabelFactors (retarget j).1 = compactLabelFactors j.1 := rfl

/-- The stride-stage positivity proof is the old one (fragment unchanged). -/
theorem retarget_frag_pos (j : StrideStage cutoff parameter) :
    (retarget j).2 = j.2 := rfl

/-! ## Specialisation to a `Radices` job -/

/-- For `D : Radices cutoff parameter`, the job's packet is `pad i.1`,
its fragment is `D.geometry.fragment i` and its reserve is
`stageReserve parameter i.1.n = D.geometry.reserve i` (all `rfl`). -/
theorem job_packet (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (D.job i).1.packet.1 = pad i.1 ∧
    (D.job i).1.fragment = D.geometry.fragment i ∧
    (D.job i).1.reserve = D.geometry.reserve i :=
  ⟨rfl, rfl, rfl⟩

/-- **The retargeted Radices packet is `Entry.target D.geometry i`.** -/
theorem retarget_job_packet (D : Radices cutoff parameter)
    (i : WidePacket cutoff) :
    (retarget (D.job i)).1.packet.1 = Entry.target D.geometry i := rfl

/-- Its volume is at most twice the original packet volume:
`volume (mainRestored … (pad i.1)) = volume (pad i.1) ≤ 2 * volume i.1`. -/
theorem retarget_job_volume_le (D : Radices cutoff parameter)
    (i : WidePacket cutoff) :
    AdaptivePacketDirect.volume (retarget (D.job i)).1.packet.1 ≤
      2 * AdaptivePacketDirect.volume i.1 := by
  have h1 : AdaptivePacketDirect.volume (retarget (D.job i)).1.packet.1 =
      AdaptivePacketDirect.volume (pad i.1) := rfl
  rw [h1]
  exact pad_volume_le i.1

/-- The retargeted Radices stage keeps the geometry fragment/reserve. -/
theorem retarget_job_fragment_reserve (D : Radices cutoff parameter)
    (i : WidePacket cutoff) :
    (retarget (D.job i)).1.fragment = D.geometry.fragment i ∧
    (retarget (D.job i)).1.reserve = D.geometry.reserve i :=
  ⟨rfl, rfl⟩

#print axioms retarget
#print axioms retarget_packet
#print axioms retarget_packet_geometry
#print axioms retarget_geometry
#print axioms retarget_labelFullControls
#print axioms retarget_volume
#print axioms retarget_job_packet
#print axioms retarget_job_volume_le

end

end AdaptiveTape.NativeRetarget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
