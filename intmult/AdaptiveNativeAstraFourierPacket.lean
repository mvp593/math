/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierStretch
import AdaptiveNativeMaskLiveRestoreEquality
import AdaptiveNativeLiveFragment

/-! The full main-block exchange has the physical ordinal just proved
for the product, at the REAL `mainRestored` result, not a surrogate. -/
namespace AdaptiveTape.NativeFourier.Packet
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open NativeAstraChart NativeLiveFragment InterchangeFrameExec InterchangeNativeMaskLiveRestoreEquality
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}

theorem slice_read (s : Slice)
    (h : count (room s.before) (2^s.width) (room s.gap) (room s.suffix) = n) (z : Fin n) :
    (parentBank s.result)[z.val]? = (parentBank s.parent)[(exchange h z).val]? := by
  have he : parentBank s.result = s.child.rows.tab (s.child.bits ∘ swapper _ _ _) :=
    (s.view.route (s.child.bits ∘ swapper _ _ _)).symm
  obtain ⟨p,l,g,r,t,rfl⟩ := Axis.atRow_surj h z
  rw [he,Axis.swap]
  exact reply_rank s le_rfl p l g r t

variable (parameter : ℕ) (p : InterchangeROMBinary.Packet) (b a : ℕ) (hb : b ≤ p.n)

abbrev m := interchangeArity parameter p.n
abbrev f := slotWidth p.n b a (m parameter p)
abbrev front := a * f parameter p b a
abbrev width := m parameter p * f parameter p b a

include hb in
theorem fits : b + front parameter p b a + width parameter p b a ≤ p.n := by
  have h := MultiplierWorkDraft.reserveSlotWidth_fits (reserve := a) (main := m parameter p) hb
  change b + (a + m parameter p + a) * f parameter p b a ≤ p.n at h
  rw [Nat.add_mul,Nat.add_mul] at h
  unfold front width; omega

def cut (hb : b ≤ p.n) : Slice :=
  ⟨p,b + front parameter p b a,b + front parameter p b a,width parameter p b a,
    fits parameter p b a hb,fits parameter p b a hb⟩

theorem main_bits :
    (mainRestored parameter p b a hb).bits = (cut parameter p b a hb).result.bits := by
  funext z
  obtain ⟨x,hx,hmask⟩ := mainRestored_swapped parameter p b a hb z
  have hc := (cut parameter p b a hb).exchange_aligned rfl z
  have he := show b + front parameter p b a + width parameter p b a =
      b + (a + m parameter p) * f parameter p b a from by
    unfold front width; rw [Nat.add_mul,Nat.add_assoc]
  have hcut : AddressSwap (p := mainRestored parameter p b a hb) (q := p)
      (fun j => decide (b + front parameter p b a ≤ j ∧ j < b + front parameter p b a + width parameter p b a))
      z ((cut parameter p b a hb).exchange z) :=
    ⟨hc.prefixKey,hc.gapKey,hc.suffixKey,hc.leftDigit,hc.rightDigit⟩
  rw [he] at hcut
  have heq := AddressSwap_partner_unique hmask hcut
  exact hx.trans (congrArg p.bits heq)

theorem main_read (h : count (room (cut parameter p b a hb).before)
      (2^(width parameter p b a)) (room (cut parameter p b a hb).gap)
      (room (cut parameter p b a hb).suffix) = n) (z : Fin n) :
    (parentBank (mainRestored parameter p b a hb))[z.val]? =
      (parentBank p)[(exchange h z).val]? := by
  have he : parentBank (mainRestored parameter p b a hb) = parentBank (cut parameter p b a hb).result :=
    congrArg p.rows.tab (main_bits parameter p b a hb)
  rw [he]
  exact slice_read _ h z

#print axioms main_bits
#print axioms main_read
end
end AdaptiveTape.NativeFourier.Packet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
