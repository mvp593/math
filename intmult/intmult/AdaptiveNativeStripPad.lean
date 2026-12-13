/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePositivePacket
import AdaptiveNativeLiveFrame

/-! # Strip the row marker from a padded restored packet

`pad` prepends a zero bit to every row (`AdaptiveNativePositivePacket.pad`).
The slot slice, its child packet geometry and the `mainRead` permutation
depend only on `P, G, B, n` and the offsets -- never on `w` or `bits` -- so
`mainRestored` commutes with `pad` on actual rows: restoring the padded
packet conses `false` onto every restored row of the unpadded packet.
Dropping that marker (one `Easy` tail map per row) is therefore a linear
task from the padded restored payload to the destination-chart send pair
of `AdaptiveNativeLiveFrame.destSpecT`, whose fibers are empty and whose
zero-query bank is exactly the unpadded restored rows. -/

namespace AdaptiveTape.NativeStripPad

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePositivePacket
open AdaptiveTape.NativeLiveFrame
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

noncomputable section

variable {cutoff parameter : ℕ}

/-- `mainRestored` commutes with `pad` on tabulated actual rows. -/
theorem mainRestored_pad_rows (p : Packet) (b a : ℕ) (hb : b ≤ (pad p).n) (h : b ≤ p.n) :
    (mainRestored parameter (pad p) b a hb).rows.tab
        (mainRestored parameter (pad p) b a hb).bits =
      ((mainRestored parameter p b a h).rows.tab
        (mainRestored parameter p b a h).bits).map (false :: ·) := by
  unfold Series.tab
  rw [List.map_map]
  rfl

/-- The native payload is the send of the bit-rows. -/
theorem payload_eq_send_bitRows (q : Packet) :
    AdaptivePacketNative.payload q = send (bitRows q) := rfl

/-- Dropping the first tally of every row. -/
def stripRow (row : List Tally) : List Tally :=
  match row with
  | [] => []
  | _ :: xs => xs

theorem stripRow_eq_tail (row : List Tally) : stripRow row = row.tail := by
  cases row <;> rfl

/-- The strip map is `Easy`: `List.casesOn` against the second projection. -/
theorem stripRow_easy : Easy stripRow := by
  have h : Easy (fun z : Tally × List Tally => z.2) := Easy.snd
  have e := Easy.listCase ([] : List Tally) h
  have eq : stripRow = (fun x : List Tally =>
      List.casesOn x [] (fun a b => (a, b).2)) := by
    funext row
    cases row <;> rfl
  rw [eq]
  exact e

/-- Pair the (empty) destination fibers with the stripped bank. -/
def stripSend (rows : List (List Tally)) :
    List DestChartFiber × List (List Tally) :=
  ([], rows.map stripRow)

theorem stripSend_easy : Easy stripSend := by
  have h1 : Easy (fun rows : List (List Tally) => rows.map stripRow) :=
    stripRow_easy.mapping
  have h2 : Easy (fun rows : List (List Tally) =>
      (([] : List DestChartFiber), rows.map stripRow)) :=
    (Easy.const ([] : List DestChartFiber)).pair h1
  exact h2

/-- The destination-chart zero-query bank of `destSpecT G` is the native
rows of the (unpadded) restored packet. -/
theorem destSpecT_zeroQuery_eq (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    (destSpecT G).zeroQuery i =
      nativeRowsT (((mainRestored parameter i.1 (G.fragment i)
        (G.reserve i) (G.fits i)).rows).tab
        ((mainRestored parameter i.1 (G.fragment i)
          (G.reserve i) (G.fits i)).bits)) := rfl

/-- Fibers of `destSpecT G` are empty. -/
theorem destSpecT_fibers_eq (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    (destSpecT G).fibers i = [] := rfl

/-- Stripping the padded restored bank gives the destination bank. -/
theorem strip_padded_restored (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
      (G.reserve i) (G.fits i))).map stripRow =
        (destSpecT G).zeroQuery i := by
  rw [destSpecT_zeroQuery_eq]
  unfold bitRows
  rw [mainRestored_pad_rows i.1 (G.fragment i) (G.reserve i) (G.fits i) (G.fits i)]
  simp [nativeRowsT, List.map_map, Function.comp_def, stripRow, bitTally, tally]

/-- The stripped send pair of the padded restored payload. -/
theorem stripSend_bitRows_padded (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    stripSend (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
      (G.reserve i) (G.fits i))) =
        ((destSpecT G).fibers i, (destSpecT G).zeroQuery i) := by
  rw [destSpecT_fibers_eq]
  exact Prod.ext rfl (strip_padded_restored G i)

/-- **Strip-pad, as a task.** From the native payload of the restored
padded packet to the destination-chart send pair of the unpadded packet.
One `Easy` tail map per row (the head tally is the zero row marker
inserted by `pad`); the budget is the size of the padded bank. -/
theorem stripPad_task (G : NativeGeometry cutoff parameter) :
    Task (fun i : WidePacket cutoff =>
        size (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
          (G.reserve i) (G.fits i))))
      (fun i : WidePacket cutoff =>
        AdaptivePacketNative.payload (mainRestored parameter (pad i.1)
          (G.fragment i) (G.reserve i) (G.fits i)))
      (fun i : WidePacket cutoff =>
        send ((destSpecT G).fibers i, (destSpecT G).zeroQuery i)) := by
  have h := (stripSend_easy.on (fun i : WidePacket cutoff =>
    bitRows (mainRestored parameter (pad i.1) (G.fragment i)
      (G.reserve i) (G.fits i)))).conform (fun _ => rfl)
    (fun i => payload_eq_send_bitRows _)
    (fun i => by rw [stripSend_bitRows_padded G i])
  exact h

/-- **Linear strip-pad.** The strip task, charged linearly to the
(padded) packet volume, from the restored padded payload to the
destination-chart send pair. -/
theorem stripPad_bounded (G : NativeGeometry cutoff parameter) :
    ∃ C : ℕ, BoundedTask (fun i : WidePacket cutoff => C * (AdaptivePacketDirect.volume
          (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)) + 1))
        (fun i : WidePacket cutoff => C * (AdaptivePacketDirect.volume
          (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)) + 1))
        (fun i : WidePacket cutoff =>
          AdaptivePacketNative.payload (mainRestored parameter (pad i.1)
            (G.fragment i) (G.reserve i) (G.fits i)))
        (fun i : WidePacket cutoff =>
          send ((destSpecT G).fibers i, (destSpecT G).zeroQuery i)) := by
  refine ⟨13, ?_⟩
  have h : BoundedTask (fun i : WidePacket cutoff => 13 * (AdaptivePacketDirect.volume
          (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)) + 1))
        (fun i : WidePacket cutoff => 13 * (AdaptivePacketDirect.volume
          (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)) + 1))
        (fun i : WidePacket cutoff =>
          AdaptivePacketNative.payload (mainRestored parameter (pad i.1)
            (G.fragment i) (G.reserve i) (G.fits i)))
        (fun i : WidePacket cutoff =>
          send ((destSpecT G).fibers i, (destSpecT G).zeroQuery i)) := by
    refine (BoundedTask.of_time (stripPad_task G)).bound 6 13 ?_ ?_
    · intro i
      have hle := encodedPair_size_add_one_le
        (mainRestored parameter (pad i.1) (G.fragment i) (G.reserve i) (G.fits i))
      have hsize : size (encodedPair (mainRestored parameter (pad i.1) (G.fragment i)
          (G.reserve i) (G.fits i))) =
          size (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)).description +
          size (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i))) + 1 := rfl
      omega
    · intro i
      have hcount : (AdaptivePacketNative.payload
          (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i))).count =
          size (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i))) := rfl
      have hle := encodedPair_size_add_one_le
        (mainRestored parameter (pad i.1) (G.fragment i) (G.reserve i) (G.fits i))
      have hsize : size (encodedPair (mainRestored parameter (pad i.1) (G.fragment i)
          (G.reserve i) (G.fits i))) =
          size (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i)).description +
          size (bitRows (mainRestored parameter (pad i.1) (G.fragment i)
            (G.reserve i) (G.fits i))) + 1 := rfl
      omega
  exact h

#print axioms mainRestored_pad_rows
#print axioms strip_padded_restored
#print axioms stripPad_task
#print axioms stripPad_bounded

end
end AdaptiveTape.NativeStripPad
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
