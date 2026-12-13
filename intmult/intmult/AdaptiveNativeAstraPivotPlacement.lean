/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPosition
import AdaptiveNativeAstraFourierSuffix

/-! # Place the binary atlas around the main band of the original packet -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot Interchange InterchangeROMBinary AdaptivePacketSlice
open OAI.Computability.IntegerMultiplication Strip Strip.Dims
open NativeAstraChart NativeLiveFragment NativeFourier NativeFourier.Packet
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

/-- The reserve banks are exactly as wide as the Hamming outer array, not
padded by an unpriced extra slot. -/
structure Placement (p k : ℕ) {m n : ℕ} (D : Swaps m n) where
  width : ℕ
  gap : ℕ
  last : ℕ
  count : Capacity p k width m gap last = n
  query : ∀ j, D.Q j = (NativeFourier.Axis.band count).Q j

section
variable (parameter : ℕ) (x : InterchangeROMBinary.Packet) (b a : ℕ) (hb : b ≤ x.n)

def lastCount :=
  2^(x.n-(b+front parameter x b a+width parameter x b a+front parameter x b a)) * room x.B * x.w

theorem spareFits (hb : b ≤ x.n) :
    b + front parameter x b a + width parameter x b a + front parameter x b a ≤ x.n := by
  have h := MultiplierWorkDraft.reserveSlotWidth_fits (reserve := a) (main := m parameter x) hb
  change b + (a + m parameter x + a) * f parameter x b a ≤ x.n at h
  rw [Nat.add_mul,Nat.add_mul] at h
  unfold front NativeFourier.Packet.width; omega

theorem back_eq (hb : b ≤ x.n) :
    back parameter x b a hb * x.w = (radix parameter x b a)^a * lastCount parameter x b a := by
  let w := b+front parameter x b a+width parameter x b a
  let u := front parameter x b a
  change room (Adic.field 2 (x.n-w) ++ x.B) * x.w = _
  rw [room_cat,room_field]
  have he : x.n-w = u + (x.n-(w+u)) := by
    have hh : w+u ≤ x.n := spareFits parameter x b a hb
    omega
  have hf : (radix parameter x b a)^a = 2^u := by
    rw [radix,← pow_mul,Nat.mul_comm]
  rw [he,pow_add,hf]
  change 2^u * 2^(x.n-(w+u)) * room x.B * x.w = 2^u * (2^(x.n-(w+u)) * room x.B * x.w)
  ac_rfl

theorem span_eq : span parameter x b a = (radix parameter x b a)^a := by
  rw [span,radix,← pow_mul,Nat.mul_comm]

variable {p k : ℕ}

def place (hb : b ≤ x.n) (ha : a = hammingReserve p k) :
    Placement p k (swaps parameter x b a hb) := by
  have hp : span parameter x b a = (radix parameter x b a)^hammingReserve p k := by
    rw [span_eq,← ha]
  have hs : back parameter x b a hb * x.w =
      (radix parameter x b a)^hammingReserve p k * lastCount parameter x b a := by
    rw [back_eq,← ha]
  let n := tailCount x b * x.w
  have hh : Capacity p k (f parameter x b a) (m parameter x) (middle parameter x b a hb)
      (lastCount parameter x b a) = n := by
    have he := bitCount parameter x b a hb
    rw [hp,hs] at he; exact he
  refine ⟨_,_,_,hh,fun j => ?_⟩
  exact congrArg DFunLike.coe (NativeFourier.Axis.congr (NativeFourier.Axis.atSlot
    (bitCount parameter x b a hb) j) (NativeFourier.Axis.atSlot hh j)
    (congrArg (· * (radix parameter x b a)^j.val) hp) rfl rfl
    (congrArg ((radix parameter x b a)^(m parameter x-j.val-1) * ·) hs))
end
end
#print axioms spareFits
#print axioms back_eq
#print axioms place
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
