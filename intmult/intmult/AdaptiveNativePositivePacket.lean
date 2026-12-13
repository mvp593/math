/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveLabelRun

/-! # Positive-width padding of a binary packet

Prepend a zero bit to every row.  The geometry (`P, G, B, n`) is unchanged,
so the description is unchanged and the width grows from `w` to `w + 1`
(in particular a width-zero packet becomes positive).  The volume at most
doubles, and the padded native input is obtained from the original native
input by one `Easy` map on `encodedPair`, uniformly over all packets. -/

namespace AdaptiveTape.NativePositivePacket

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptiveTape.NativePacketFlatRead

/-- Prepend `false` to every row; width `p.w` becomes `p.w + 1`. -/
def pad (p : Packet) : Packet where
  P := p.P
  G := p.G
  B := p.B
  n := p.n
  w := p.w + 1
  admissible := p.admissible
  bits := fun u => false :: p.bits u
  exactWidth := fun u => by simp [p.exactWidth u]

theorem pad_description (p : Packet) : (pad p).description = p.description := rfl

theorem pad_w (p : Packet) : (pad p).w = p.w + 1 := rfl

theorem pad_volume_le (p : Packet) :
    AdaptivePacketDirect.volume (pad p) ≤ 2 * AdaptivePacketDirect.volume p := by
  have hrows : p.rows.count ≤ p.rows.count * (p.w + 1) := by
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos p.w)
  have hvol : AdaptivePacketDirect.volume p =
      p.rows.count * (p.w + 1) + p.description.count := rfl
  have hpad : AdaptivePacketDirect.volume (pad p) =
      p.rows.count * (p.w + 1 + 1) + p.description.count := rfl
  rw [hvol, hpad]
  have hsplit : p.rows.count * (p.w + 1 + 1) =
      p.rows.count * (p.w + 1) + p.rows.count := by ring
  rw [hsplit]
  omega

/-- Cons a zero tally onto one encoded row. -/
def zeroConsRow (row : List Tally) : List Tally := bitTally false :: row

theorem zeroConsRow_easy : Easy zeroConsRow :=
  ((Easy.const (bitTally false)).pair Easy.identity).compose Easy.cons

/-- The padded encoded pair: keep the description, cons a zero tally onto
every encoded row. -/
def padPair (z : Tree × List (List Tally)) : Tree × List (List Tally) :=
  (z.1, z.2.map zeroConsRow)

theorem padPair_easy : Easy padPair :=
  Easy.fst.pair (Easy.snd.compose zeroConsRow_easy.mapping)

theorem bitRows_pad (p : Packet) :
    bitRows (pad p) = (bitRows p).map zeroConsRow := by
  simp only [bitRows, Series.tab, List.map_map, Function.comp_def, zeroConsRow,
    pad, List.map_cons]

theorem padPair_encodedPair (p : Packet) :
    padPair (encodedPair p) = encodedPair (pad p) := by
  rw [padPair, encodedPair, encodedPair, bitRows_pad]
  rfl

/-- Uniform bounded task from the native input of `p` to the native input
of `pad p`, for all packets, via the `Easy` map `padPair` on `encodedPair`.
Time and space are both charged to `AdaptivePacketDirect.volume`. -/
theorem pad_bounded :
    BoundedTask AdaptivePacketDirect.volume AdaptivePacketDirect.volume
      (fun p : Packet => AdaptivePacketNative.input p)
      (fun p : Packet => AdaptivePacketNative.input (pad p)) := by
  have task : Task (fun p : Packet => size (encodedPair p))
      (fun p : Packet => AdaptivePacketNative.input p)
      (fun p : Packet => AdaptivePacketNative.input (pad p)) := by
    exact (padPair_easy.on encodedPair).conform (fun _ => rfl)
      (fun p => (nativeInput_eq p).symm)
      (fun p => by rw [padPair_encodedPair p]; exact (nativeInput_eq (pad p)).symm)
  refine (BoundedTask.of_time task).bound 6 13 ?_ ?_
  · intro p
    exact encodedPair_size_add_one_le p
  · intro p
    have hcount : (AdaptivePacketNative.input p).count = size (encodedPair p) := by
      rw [nativeInput_eq p]; rfl
    have h := encodedPair_size_add_one_le p
    show (AdaptivePacketNative.input p).count + size (encodedPair p) + 1 ≤
      13 * (AdaptivePacketDirect.volume p + 1)
    omega

#print axioms pad_volume_le
#print axioms pad_description
#print axioms pad_bounded

end AdaptiveTape.NativePositivePacket
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
