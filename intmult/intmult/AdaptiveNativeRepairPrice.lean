/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeRepairClose

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeRetarget NativeStrideGather
open AdaptiveTape.NativeLiveFrame AdaptiveTape.InterchangeFrameExec

noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ}

/-- Price closure for the native repair packets: representing the changed
stride labels gives the `reads` field of `Repairable`, and the width of the
changed labels is paid by `width_paid` after `pad_vol_le` (the retargeted
packet has the job packet's volume).  Combined with the assumed bound on
`(1 + w + 2) ^ exponent` by a multiple of `2 + interchangeArity`, this pays
`(B i).cost exponent` by a uniform multiple of `Entry.scale … 100000`. -/
theorem repairable_of_paid_pow (D : Radices cutoff parameter)
    {B : WidePacket cutoff → Repair.Data}
    (hreads : ∀ i, (B i).Represents (bits (strideLabels (D.changed i))))
    (hpow : ∃ K, ∀ i, (1 + (B i).w + 2) ^ Repair.Data.exponent ≤
      K * (2 + interchangeArity parameter i.1.n)) :
    D.Repairable Repair.Data.exponent B := by
  obtain ⟨Kw, hKw⟩ := width_paid (cutoff := cutoff) (parameter := parameter)
  obtain ⟨K0, hK0⟩ := hpow
  refine ⟨hreads, ⟨2 * (Kw + 1) * K0, fun i => ?_⟩⟩
  have hpad := pad_vol_le D i
  have hvol_changed : AdaptivePacketDirect.volume (D.changed i).1.packet.1
      = AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    retarget_volume (D.job i)
  have hw := hKw (D.changed i)
  rw [hvol_changed] at hw
  have hlen : (B i).px.length = width (D.changed i) := (hreads i).1
  have h1 : width (D.changed i) ≤ Kw * (2 * vol i + 1) :=
    hw.trans (Nat.mul_le_mul_left Kw (by omega))
  have h3 : Kw * (2 * vol i + 1) + 1 ≤ 2 * (Kw + 1) * (vol i + 1) := by
    nlinarith [Nat.zero_le Kw, Nat.zero_le (vol i)]
  have hwidth1 : (B i).px.length + 1 ≤ 2 * (Kw + 1) * (vol i + 1) := by
    have hle : (B i).px.length + 1 ≤ Kw * (2 * vol i + 1) + 1 := by omega
    exact hle.trans h3
  have hA : (2 + interchangeArity parameter i.1.n)
      ≤ (2 + interchangeArity parameter i.1.n) ^ 100000 := by
    have h := Nat.pow_le_pow_right (show 0 < 2 + interchangeArity parameter i.1.n by omega)
      (show 1 ≤ 100000 by norm_num)
    simpa using h
  have hpow100 : (1 + (B i).w + 2) ^ Repair.Data.exponent
      ≤ K0 * (2 + interchangeArity parameter i.1.n) ^ 100000 :=
    (hK0 i).trans (Nat.mul_le_mul_left K0 hA)
  calc (B i).cost Repair.Data.exponent
      = ((B i).px.length + 1) * (1 + (B i).w + 2) ^ Repair.Data.exponent := rfl
    _ ≤ (2 * (Kw + 1) * (vol i + 1))
          * (K0 * (2 + interchangeArity parameter i.1.n) ^ 100000) :=
        Nat.mul_le_mul hwidth1 hpow100
    _ = (2 * (Kw + 1) * K0) * Entry.scale parameter i 100000 := by
        show (2 * (Kw + 1) * (vol i + 1))
            * (K0 * (2 + interchangeArity parameter i.1.n) ^ 100000)
          = (2 * (Kw + 1) * K0)
            * ((vol i + 1) * (2 + interchangeArity parameter i.1.n) ^ 100000)
        generalize (2 + interchangeArity parameter i.1.n) ^ 100000 = P
        ring

#print axioms repairable_of_paid_pow
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
