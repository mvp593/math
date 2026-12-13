/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPacket

/-! All row-order changes act on the same `tailCount` suffix, not on a
fake restored input. The record bit index remains a final spectator. -/
namespace AdaptiveTape.NativeFourier.Packet
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Loom
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open NativeAstraChart NativeLiveFragment InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1000000
variable (parameter : ℕ) (p : InterchangeROMBinary.Packet) (b a : ℕ) (hb : b ≤ p.n)

abbrev radix := 2 ^ f parameter p b a
abbrev middle (hb : b ≤ p.n) := room (cut parameter p b a hb).gap
abbrev back (hb : b ≤ p.n) := room (cut parameter p b a hb).suffix
abbrev span := 2 ^ front parameter p b a

theorem pow_width : 2 ^ width parameter p b a = (radix parameter p b a)^(m parameter p) := by
  unfold radix width; rw [Nat.mul_comm,pow_mul]

theorem rowCount : count (span parameter p b a) ((radix parameter p b a)^(m parameter p))
    (middle parameter p b a hb) (back parameter p b a hb) = tailCount p b := by
  let r := front parameter p b a
  let w := width parameter p b a
  let k := p.n - (b + r + w)
  have h : b + r + w ≤ p.n := fits parameter p b a hb
  have hl : 2^(p.n-b) = 2^r * 2^w * 2^k := by
    rw [← pow_add,← pow_add]; congr 1; unfold k; omega
  have hr : 2^p.n = 2^(b+r) * 2^w * 2^k := by
    rw [← pow_add,← pow_add]; congr 1; unfold k; omega
  rw [← pow_width]
  change count (2^r) (2^w) (room (Adic.field 2 k ++ (p.G ++ Adic.field 2 (b+r))))
    (room (Adic.field 2 k ++ p.B)) = _
  simp only [count,room_cat,NativeAstraChart.room_field,tailCount]
  rw [hl,hr]; ac_rfl

theorem bitCount : count (span parameter p b a) ((radix parameter p b a)^(m parameter p))
    (middle parameter p b a hb) (back parameter p b a hb * p.w) = tailCount p b * p.w := by
  rw [← rowCount parameter p b a hb]; unfold count; ac_rfl

def row := exchange (rowCount parameter p b a hb)
def swaps := Axis.band (bitCount parameter p b a hb)

/-- Main slot exchange on the physical parent bank, with the *original*
fragment ordinal preserved. -/
theorem row_read (u : Fin (prefixCount p)) (v : Fin (2^b)) (t : Fin (tailCount p b)) :
    (parentBank (mainRestored parameter p b a hb))[
      (u.val*2^b + v.val)*tailCount p b + t.val]? =
    (parentBank p)[(u.val*2^b + v.val)*tailCount p b + (row parameter p b a hb t).val]? := by
  let A := prefixCount p * 2^b
  let h := rowCount parameter p b a hb
  let s := cut parameter p b a hb
  have hP : room s.before = A * span parameter p b a := by
    change room (p.P ++ Adic.field 2 (b + front parameter p b a)) = _
    rw [room_cat,NativeAstraChart.room_field,pow_add]
    unfold A span prefixCount; rw [space,Nat.mul_assoc]
  have k : count (A * span parameter p b a) ((radix parameter p b a)^(m parameter p))
      (middle parameter p b a hb) (back parameter p b a hb) = A * tailCount p b := by
    rw [← h]; unfold count; ac_rfl
  have hmain : count (room s.before) (2^(width parameter p b a))
      (room s.gap) (room s.suffix) = A * tailCount p b := by rw [hP,pow_width]; exact k
  let z := Axis.cat (Axis.cat u v) t
  have eq := main_read parameter p b a hb hmain z
  rw [Axis.congr hmain k hP (pow_width _ _ _ _) rfl rfl,
      Axis.outer h k (Axis.cat u v) t z (Axis.cat_val _ _)] at eq
  simp only [z,Axis.cat_val] at eq; exact eq

theorem target {K : Type} [Field K] (x : Fin (tailCount p b * p.w) → K)
    (t : Fin (tailCount p b)) (d : Fin p.w) :
    (swaps parameter p b a hb).target x (Axis.cat t d) = x (Axis.cat (row parameter p b a hb t) d) := by
  rw [swaps,Axis.band_target,Function.comp_apply,Axis.inner (rowCount parameter p b a hb)]
  rfl

#print axioms row_read
#print axioms target
end
end AdaptiveTape.NativeFourier.Packet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
