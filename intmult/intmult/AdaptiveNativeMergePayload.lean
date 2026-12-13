/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStripPad
import AdaptiveNativeLiveLabelRun

/-! # Merge payload: flat bit rows to native payload, volume-priced

From `send (flatRows p)` to `AdaptivePacketNative.payload p` for every
packet `p`: the map is row-wise `List.map bitTally`, which is `Easy`
because `bitTally` is (`easy_bitTally`, and `bitTally false = 0`,
`bitTally true = 1` by `Bool.toNat`).  The task clock is `size` of the
flat rows; `flatRows_size_le` prices it by
`AdaptivePacketDirect.volume p`.  Reindexing the same command along
`p ↦ mainRestored parameter p fragment reserve fits` gives the
changed-`mainRestored` form at the *parent* volume, since
`volume (mainRestored …) = volume p` (`mainRestored` keeps the parent
`P, G, B, n, w, rows`; the `rfl`/`mainRestored_geometry` facts are
reproved here to stay in this closure). -/

namespace AdaptiveTape.NativeMergePayload

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.InterchangeFrameExec

noncomputable section

variable {cutoff parameter : ℕ}

/-- Row-wise residue encoding: the whole flat bank through `bitTally`. -/
def encodeFlatRows (rows : List (List Bool)) : List (List Tally) :=
  rows.map (List.map bitTally)

theorem encodeFlatRows_easy : Easy encodeFlatRows :=
  easy_bitTally.mapping.mapping

/-- `bitTally` on the two booleans is the residue `0` / `1`. -/
theorem bitTally_false : bitTally false = tally 0 := rfl

theorem bitTally_true : bitTally true = tally 1 := rfl

/-- The native payload is the send of the encoded flat rows. -/
theorem payload_eq_send_encoded (p : Packet) :
    AdaptivePacketNative.payload p = send (encodeFlatRows (flatRows p)) := rfl

/-- **Flat rows to native payload, all packets.** One `Easy` map per
row (cell map `bitTally`); time clock `size (flatRows p)`, priced by
`flatRows_size_le` against `AdaptivePacketDirect.volume p`. -/
theorem flatRows_to_payload_task :
    Task (fun p : Packet => size (flatRows p))
      (fun p : Packet => send (flatRows p))
      (fun p : Packet => AdaptivePacketNative.payload p) := by
  exact (encodeFlatRows_easy.on flatRows).conform (fun _ => rfl)
    (fun _ => rfl) (fun p => (payload_eq_send_encoded p).symm)

/-- **Bounded: flat rows → payload, both clocks `volume`.** -/
theorem flatRows_to_payload_bounded :
    ∃ C : ℕ, BoundedTask (fun p : Packet => C * (AdaptivePacketDirect.volume p + 1))
        (fun p : Packet => C * (AdaptivePacketDirect.volume p + 1))
        (fun p : Packet => send (flatRows p))
        (fun p : Packet => AdaptivePacketNative.payload p) := by
  refine ⟨13, ?_⟩
  refine (BoundedTask.of_time flatRows_to_payload_task).bound 6 13 ?_ ?_
  · intro p
    have h := flatRows_size_le p
    have hvol : AdaptivePacketDirect.volume p =
        p.rows.count * (p.w + 1) + p.description.count := rfl
    have hmul : p.rows.count * (2 * p.w + 2) ≤ 2 * (p.rows.count * (p.w + 1)) := by
      have hh := Nat.mul_le_mul_left p.rows.count
        (show 2 * p.w + 2 ≤ 2 * (p.w + 1) by omega)
      calc p.rows.count * (2 * p.w + 2)
          ≤ p.rows.count * (2 * (p.w + 1)) := hh
        _ = 2 * (p.rows.count * (p.w + 1)) := by ring
    omega
  · intro p
    have hcount : (send (flatRows p)).count = size (flatRows p) := rfl
    have h := flatRows_size_le p
    have hvol : AdaptivePacketDirect.volume p =
        p.rows.count * (p.w + 1) + p.description.count := rfl
    have hmul : p.rows.count * (2 * p.w + 2) ≤ 2 * (p.rows.count * (p.w + 1)) := by
      have hh := Nat.mul_le_mul_left p.rows.count
        (show 2 * p.w + 2 ≤ 2 * (p.w + 1) by omega)
      calc p.rows.count * (2 * p.w + 2)
          ≤ p.rows.count * (2 * (p.w + 1)) := hh
        _ = 2 * (p.rows.count * (p.w + 1)) := by ring
    omega

/-! ## The changed `mainRestored` packet, at parent volume -/

/-- `mainRestored` keeps the parent width (via `restore`/`child`, `rfl`). -/
theorem mainRestored_w (p : Packet) (fragment reserve : ℕ) (fits : fragment ≤ p.n) :
    (mainRestored parameter p fragment reserve fits).w = p.w := rfl

/-- `mainRestored` keeps the parent row series (`rfl`). -/
theorem mainRestored_rows (p : Packet) (fragment reserve : ℕ) (fits : fragment ≤ p.n) :
    (mainRestored parameter p fragment reserve fits).rows = p.rows := rfl

/-- `mainRestored` keeps the parent description (through
`mainRestored_geometry`'s `P / G / B / n`). -/
theorem mainRestored_description (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    (mainRestored parameter p fragment reserve fits).description =
      p.description := by
  have hgeo := mainRestored_geometry parameter p fragment reserve fits
  simp only [Packet.description, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2, hgeo.1]

/-- **Volume preservation under `mainRestored`:** same rows, width and
description, hence the same `AdaptivePacketDirect.volume`. -/
theorem volume_mainRestored (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    AdaptivePacketDirect.volume (mainRestored parameter p fragment reserve fits) =
      AdaptivePacketDirect.volume p := by
  show AdaptivePacketDirect.volume p = AdaptivePacketDirect.volume p
  rfl

/-- **Flat rows to payload for the changed packet, at parent volume.**
Reindexing the all-packets command along
`p ↦ mainRestored parameter p fragment reserve fits` (uniform in
`fragment, reserve, fits`, in particular for the padded/`pad` packet
and the `NativeGeometry` fragment/reserve of either import); clocks
are the parent volume by `volume_mainRestored`. -/
theorem mainRestored_flatRows_to_payload_bounded (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    ∃ C : ℕ, BoundedTask (fun _ : Packet => C * (AdaptivePacketDirect.volume p + 1))
        (fun _ : Packet => C * (AdaptivePacketDirect.volume p + 1))
        (fun _ : Packet => send (flatRows (mainRestored parameter p fragment reserve fits)))
        (fun _ : Packet =>
          AdaptivePacketNative.payload (mainRestored parameter p fragment reserve fits)) := by
  obtain ⟨C, hC⟩ := flatRows_to_payload_bounded
  have h := hC.on (fun _ : Packet => mainRestored parameter p fragment reserve fits)
  refine ⟨C, h.conform (fun _ => by rw [volume_mainRestored])
    (fun _ => by rw [volume_mainRestored]) (fun _ => rfl) (fun _ => rfl)⟩

/-- **Family form over all packets:** for every `fragment, reserve`
(with `fits`) the command sends the flat rows of
`mainRestored parameter p fragment reserve fits` to its native
payload, both clocks `volume p`, one constant `C` for all. -/
theorem flatRows_to_payload_mainRestored_family :
    ∃ C : ℕ, ∀ (fragment reserve : ℕ) (p : Packet) (fits : fragment ≤ p.n),
      BoundedTask (fun _ : Unit => C * (AdaptivePacketDirect.volume p + 1))
        (fun _ : Unit => C * (AdaptivePacketDirect.volume p + 1))
        (fun _ : Unit => send (flatRows (mainRestored parameter p fragment reserve fits)))
        (fun _ : Unit =>
          AdaptivePacketNative.payload (mainRestored parameter p fragment reserve fits)) := by
  obtain ⟨C, hC⟩ := flatRows_to_payload_bounded
  refine ⟨C, fun fragment reserve p fits => ?_⟩
  have h := hC.on (fun _ : Unit => mainRestored parameter p fragment reserve fits)
  exact h.conform (fun _ => by rw [volume_mainRestored])
    (fun _ => by rw [volume_mainRestored]) (fun _ => rfl) (fun _ => rfl)

/-- **Wide-packet form:** for `i : WidePacket cutoff` and any
`NativeGeometry cutoff parameter` `G`, the flat rows of the restored
(possibly changed, e.g. padded) packet go to its native payload at
the parent packet's volume, both clocks. -/
theorem wide_mainRestored_flatRows_to_payload_bounded
    (G : AdaptiveTape.InterchangeNativeFrame.NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    ∃ C : ℕ, BoundedTask (fun _ : Unit => C * (AdaptivePacketDirect.volume i.1 + 1))
        (fun _ : Unit => C * (AdaptivePacketDirect.volume i.1 + 1))
        (fun _ : Unit => send (flatRows (mainRestored parameter i.1
          (G.fragment i) (G.reserve i) (G.fits i))))
        (fun _ : Unit => AdaptivePacketNative.payload (mainRestored parameter i.1
          (G.fragment i) (G.reserve i) (G.fits i))) := by
  obtain ⟨C, hC⟩ := flatRows_to_payload_mainRestored_family (parameter := parameter)
  exact ⟨C, hC (G.fragment i) (G.reserve i) i.1 (G.fits i)⟩

#print axioms encodeFlatRows_easy
#print axioms payload_eq_send_encoded
#print axioms flatRows_to_payload_task
#print axioms flatRows_to_payload_bounded
#print axioms volume_mainRestored
#print axioms mainRestored_flatRows_to_payload_bounded
#print axioms flatRows_to_payload_mainRestored_family
#print axioms wide_mainRestored_flatRows_to_payload_bounded

end
end AdaptiveTape.NativeMergePayload
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
