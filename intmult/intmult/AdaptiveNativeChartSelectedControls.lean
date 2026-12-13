/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartAddressedMask
import AdaptiveNativeStarStage
import OAI.Computability.IntegerMultiplication.Carry.Wide

namespace AdaptiveTape.InterchangeNativeChartSelectedControls

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open InterchangeFrameExec InterchangeNativeFrame InterchangeNativeStarStage
open InterchangeNativeChartLayout InterchangeNativeChartAddressedMask
open InterchangeNativeMaskEntryStream InterchangeNativeMaskLiveClearBatch
open InterchangeNativeMaskLiveClearWords InterchangeNativeMaskLiveCatalogSeam

variable {cutoff parameter : ℕ}

noncomputable section

set_option maxHeartbeats 600000

/-- The surviving dimension comes from the generated enumeration, not the row
ordinal or the slot's binary width. -/
def survivingDim (parameter w : ℕ) : ℕ := stageLabelDim parameter w - 1

theorem label_alignment (parameter w : ℕ) :
    stageLabelCount parameter w = survivingDim parameter w + 1 := by
  unfold survivingDim
  rw [stageLabelDim_eq_labelCount]
  suffices 0 < stageLabelCount parameter w by omega
  unfold stageLabelCount stageAlphabet
  positivity

/-- One addressed chart cell and a count of incidence keys that fit in its
live record. The spectator key is an address coordinate, not the incidence
key count. -/
def ChartCell (s : Slice) := SlotKey s × (Wing s × Wing s)

structure SelectionOf {I : Type} (slice : I → Slice) (labels width : I → ℕ) where
  packet : I
  cell : ChartCell (slice packet)
  keys : ℕ
  fits : 2 * keys * labels packet ≤ width packet

abbrev Selection (G : NativeGeometry cutoff parameter) :=
  SelectionOf G.slot (fun i => stageLabelCount parameter i.1.n) (fun i => i.1.w)

def address (G : NativeGeometry cutoff parameter) (q : Selection G) :
    PacketAddress (G.slot q.packet).child :=
  chartAddress (G.slot q.packet) q.cell

private def rowOrdinal (p : Packet) (a : PacketAddress p) : ℕ := (p.rows.index a).val

def ordinal (G : NativeGeometry cutoff parameter) (q : Selection G) : ℕ :=
  rowOrdinal (G.slot q.packet).child (address G q)

theorem selected_mask (G : NativeGeometry cutoff parameter) (q : Selection G)
    (side : Bool) {k v : ℕ} (hk : k < q.keys)
    (hv : v < stageLabelCount parameter q.packet.1.n) :
    FlatAtlas.maskIdx (stageLabelCount parameter q.packet.1.n) q.keys side k v <
      ((G.slot q.packet).parent.bits ((G.slot q.packet).view.cast.symm (address G q))).length := by
  rw [← child_liveMask]
  exact maskIdx_lt_liveMask _ _ _ _ q.fits side hk hv

/-- Encode the supplied binary incidence count and *native* row ordinal into
exactly the bank's control wire. Running this encoder does not select an address. -/
theorem selectedControl_bounded (G : NativeGeometry cutoff parameter) :
    ∃ t u : Selection G → ℕ, BoundedTask t u
      (fun q => send (born q.keys, born (ordinal G q)))
      (fun q => send (tally q.keys, tally (ordinal G q))) := by
  let rice := OAI.Computability.IntegerMultiplication.Carry.rice
  have left := ((BoundedTask.of_time rice).on
    (fun q : Selection G => born q.keys)).left (fun q => send (born (ordinal G q)))
  have right := ((BoundedTask.of_time rice).on
    (fun q : Selection G => born (ordinal G q))).right
      (fun q => send (tally (value (born q.keys))))
  exact ⟨_, _, (left.compose right).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun q => by simp only [birthValue, send_prod])⟩

/-- The bank pass on the selected family, including expansion of the binary
controls. Its output is the selected row-clear schedule only. -/
theorem selectedBinaryBank_bounded (G : NativeGeometry cutoff parameter) :
    ∃ t u : Selection G → ℕ, BoundedTask t u
      (fun q => .fork (G.bankInit q.packet) (send (born q.keys, born (ordinal G q))))
      (fun q => send (scheduleOfChart (tally (G.slot q.packet).width)
        (chartOfBatch (clearRowWords (batchLive (G.slot q.packet).child (address G q)
          (survivingDim parameter q.packet.1.n) q.keys))))) := by
  obtain ⟨_, _, encode⟩ := selectedControl_bounded G
  obtain ⟨_, _, bank⟩ := bankSelectedRowSchedule_bounded G
  let select (q : Selection G) :
      (i : WidePacket cutoff) × (a : PacketAddress (G.slot i).child) ×
        (k : ℕ) × {r : ℕ // stageLabelCount parameter i.1.n = r + 1} :=
    ⟨q.packet, address G q, q.keys, survivingDim parameter q.packet.1.n, label_alignment _ _⟩
  exact ⟨_, _, (encode.right (fun q => G.bankInit q.packet)).compose (bank.on select)⟩

#print axioms label_alignment
#print axioms selected_mask
#print axioms selectedControl_bounded
#print axioms selectedBinaryBank_bounded

end

end AdaptiveTape.InterchangeNativeChartSelectedControls
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
