/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinPath
import AdaptiveNativeAstraMintSpeed

namespace AdaptiveTape.NativeFourier.Batch
open Filter
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeGood
open InterchangeFrameExec
open OAI.Computability.NearSquareRoot

noncomputable section
set_option maxHeartbeats 800000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- The thin physical batch's Fast bill `(m+1)(N+1)(R+1)^e` is bounded by a
constant multiple of the `FieldMeter` ordinary allowance, uniformly over
Ready clocks in large parameter/cutoff.  The three factors are paid
respectively by `(2 + arity)^100000`, by the padded packet volume, and by
`Entry.multiplier = R^parameter` (using `e ≤ parameter` eventually). -/
theorem fastPrice_le_allowance_eventually (e : ℕ) :
    ∃ K, ∀ᶠ parameter in atTop, ∀ᶠ cutoff in atTop,
      ∀ H : Ready cutoff parameter, ∀ i : WidePacket cutoff,
        ((ThinRun.B H i).m + 1) * ((ThinRun.B H i).N + 1) * ((ThinRun.B H i).R + 1) ^ e
          ≤ K * Entry.allowance parameter i := by
  refine ⟨5 * 2 ^ e, ?_⟩
  filter_upwards [eventually_ge_atTop (max 40000 e)] with parameter hpar
  have he : e ≤ parameter := le_trans (Nat.le_max_right 40000 e) hpar
  refine Filter.Eventually.of_forall fun cutoff H i => ?_
  -- Abbreviations for the arity and the shift-radix of this packet.
  set a := AdaptiveTape.interchangeArity parameter i.1.n with ha
  set s := (ThinRun.B H i).R with hs
  have hm : (ThinRun.B H i).m = a := rfl
  have hmult : Entry.multiplier parameter i.1.n = s ^ parameter := rfl
  have hs1 : 1 ≤ s := by
    show 1 ≤ (ThinRun.B H i).R
    unfold Batch.R NativeGood.rows
    exact Nat.one_le_two_pow
  -- The packet volume.
  set vol := AdaptivePacketDirect.volume i.1 with hvol
  have hallow : Entry.allowance parameter i
      = (2 + a) ^ 100000 * (vol + 1) * s ^ parameter := by
    unfold Entry.allowance Entry.scale
    rw [hmult, Nat.mul_comm (vol + 1) ((2 + a) ^ 100000), Nat.mul_assoc]
  -- The batch length `N` is at most four times the padded volume.
  have hN : (ThinRun.B H i).N ≤ 4 * (vol + 1) := by
    have hsize := Wire.size (H.clock.radices.job i) (physicalArity H i) (physicalStride H i)
    have hlen := NativeAstraChart.Layout.length (H.clock.radices.job i)
    have hpres := Wire.preserved (H.clock.radices.job i)
    have hN_eq : (ThinRun.B H i).N
        = NativeAstraChart.Layout.live (H.clock.radices.job i)
          * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w := by
      show (Wire.batch (H.clock.radices.job i) (physicalArity H i)).N = _
      rw [hsize, ← hpres]
      exact hlen
    have hlive := (NativeAstraChart.Layout.live_bounds (H.clock.radices.job i)).2
    have hsrc : NativeAstraChart.Layout.src (H.clock.radices.job i)
        = AdaptiveTape.NativePositivePacket.pad i.1 := rfl
    have hvolsrc : (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count
          * ((NativeAstraChart.Layout.src (H.clock.radices.job i)).w + 1)
        ≤ AdaptivePacketDirect.volume (NativeAstraChart.Layout.src (H.clock.radices.job i)) := by
      have hv : AdaptivePacketDirect.volume
            (NativeAstraChart.Layout.src (H.clock.radices.job i))
          = (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count
            * ((NativeAstraChart.Layout.src (H.clock.radices.job i)).w + 1)
            + (NativeAstraChart.Layout.src (H.clock.radices.job i)).description.count := rfl
      rw [hv]; exact Nat.le_add_right _ _
    have hpad := AdaptiveTape.NativePositivePacket.pad_volume_le i.1
    rw [hN_eq]
    calc NativeAstraChart.Layout.live (H.clock.radices.job i)
            * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w
        ≤ (2 * (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count)
          * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w :=
        Nat.mul_le_mul_right _ hlive
      _ ≤ 2 * AdaptivePacketDirect.volume
            (NativeAstraChart.Layout.src (H.clock.radices.job i)) := by
          have h2v := Nat.mul_le_mul_left 2 hvolsrc
          have hw : (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count
                * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w
              ≤ (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count
                * ((NativeAstraChart.Layout.src (H.clock.radices.job i)).w + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          have hmul := Nat.mul_le_mul_left 2 hw
          calc (2 * (NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count)
                * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w
              = 2 * ((NativeAstraChart.Layout.src (H.clock.radices.job i)).rows.count
                  * (NativeAstraChart.Layout.src (H.clock.radices.job i)).w) := by
                rw [Nat.mul_assoc]
            _ ≤ 2 * AdaptivePacketDirect.volume
                  (NativeAstraChart.Layout.src (H.clock.radices.job i)) :=
                le_trans hmul h2v
      _ ≤ 4 * (vol + 1) := by
          rw [hsrc]
          have := Nat.mul_le_mul_left 2 hpad
          have hv1 : AdaptivePacketDirect.volume i.1 ≤ vol + 1 := by omega
          have := Nat.mul_le_mul_left 2 hv1
          omega
  -- The three factor bounds.
  have h1 : (ThinRun.B H i).m + 1 ≤ (2 + a) ^ 100000 := by
    rw [hm]
    calc a + 1 ≤ 2 + a := by omega
      _ = (2 + a) ^ 1 := (pow_one _).symm
      _ ≤ (2 + a) ^ 100000 :=
          Nat.pow_le_pow_right (by omega : 0 < 2 + a) (by norm_num : 1 ≤ 100000)
  have h2 : (ThinRun.B H i).N + 1 ≤ 5 * (vol + 1) := by
    have hq : 1 ≤ vol + 1 := Nat.le_add_left 1 vol
    calc (ThinRun.B H i).N + 1 ≤ 4 * (vol + 1) + 1 := Nat.add_le_add_right hN 1
      _ ≤ 5 * (vol + 1) := by
          have h5 : 5 * (vol + 1) = 4 * (vol + 1) + (vol + 1) := by
            show 5 * (vol + 1) = _
            rw [show (5 : ℕ) = 4 + 1 from rfl, Nat.add_mul, Nat.one_mul]
          rw [h5]; exact Nat.add_le_add_left hq _
  have h3 : ((ThinRun.B H i).R + 1) ^ e ≤ 2 ^ e * s ^ parameter := by
    rw [hs]
    calc (s + 1) ^ e ≤ (2 * s) ^ e := by
          apply Nat.pow_le_pow_left
          omega
      _ = 2 ^ e * s ^ e := mul_pow 2 s e
      _ ≤ 2 ^ e * s ^ parameter :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 he)
  calc ((ThinRun.B H i).m + 1) * ((ThinRun.B H i).N + 1) * ((ThinRun.B H i).R + 1) ^ e
      ≤ ((2 + a) ^ 100000 * (5 * (vol + 1))) * (2 ^ e * s ^ parameter) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (5 * 2 ^ e) * Entry.allowance parameter i := by
        rw [hallow]
        have aux : ∀ x y z w : ℕ, (x * (5 * y)) * (z * w) = (5 * z) * ((x * y) * w) := by
          intro x y z w; ac_rfl
        exact aux ((2 + a) ^ 100000) (vol + 1) (2 ^ e) (s ^ parameter)

#print axioms fastPrice_le_allowance_eventually
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
