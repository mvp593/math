/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideHeader
import AdaptiveNativeGatherVolume
import AdaptiveNativeStrideSize

/-! # Native gather input size: linear-in-volume bounds for the actual stage

For a real `StrideStage cutoff parameter` `j` (a `RectStageInput` `i := j.1`
with `0 < i.fragment`), `p := i.packet.1`, `b := i.fragment`:

* `size (forwardInput p b (labelFullControls i)) ≤ 48 * (V + 1)`,
  `V = AdaptivePacketDirect.volume p`;
* `size (labelFullControls i, encodedPair p) ≤ 48 * (V + 1)`;
* the gather rows-budget term `(size zero + 11) * size rows` (the
  `budget` shape of `gatherFlatFragmentInterval_bounded`, with
  `zero = zeroOfControls (labelFullControls i)` and
  `rows = (stockChunks p b).flatten`) is
  `≤ 24 * (p.w + 1) * (V + 1)`, and the excess width factor is exact:
  `size zero + 11 = 2 * (p.w + 1) + 10`, i.e. the leading factor is
  `2*(w+1) + 10` (excess `+10` over the doubled width), absorbed by
  `2*w + 12 ≤ 12 * (w + 1)`.

Route: `forwardInput` parks each control tally once and the stock rows
once (`stockChunks_flatten = parentBank p = flatRows p`, bounded by
`flatRows_size_le`).  The five control lengths `q, u, w, P, W` are all
`≤ 2V`/`≤ V`: `q*u ≤ 2W` (conformance cover), `u ≤ W` (stride fit),
`W, P, w ≤ V` from `V ≥ P*W*(w+1)` (`stock_count_factor`). -/

namespace AdaptiveTape.NativeGatherInputSize

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativeStrideSize
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeGatherVolume
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}

private theorem prefixCount_pos_of (p : Packet) : 0 < prefixCount p := by
  unfold prefixCount
  rw [OAI.Computability.IntegerMultiplication.Strip.Dims.space]
  exact room_pos_of_admissible p p.P (fun d hd =>
    (p.admissible d (by simp [hd])).1)

/-- Length bounds for the five `labelFullControls` tallies at a real
stage: every length is `≤ V` except `q ≤ 2V` (from the cover `q*u ≤ 2W`
and `u ≥ 1`). -/
theorem labelFullControls_lengths_le_volume (j : StrideStage cutoff parameter) :
    (labelFullControls j.1).1.length ≤
        2 * AdaptivePacketDirect.volume j.1.packet.1 ∧
    (labelFullControls j.1).2.1.length ≤
        AdaptivePacketDirect.volume j.1.packet.1 ∧
    (labelFullControls j.1).2.2.1.length ≤
        AdaptivePacketDirect.volume j.1.packet.1 ∧
    (labelFullControls j.1).2.2.2.1.length ≤
        AdaptivePacketDirect.volume j.1.packet.1 ∧
    (labelFullControls j.1).2.2.2.2.length ≤
        AdaptivePacketDirect.volume j.1.packet.1 := by
  obtain ⟨hP, hWlen, _, _, hfit, hcover⟩ := labelFullControls_conform j.1
  set p := j.1.packet.1 with hp
  set b := j.1.fragment with hb
  set P := prefixCount p with hPdef
  set W := liveWidthStock p b with hWdef
  have hPpos : 0 < P := prefixCount_pos_of p
  have hWpos : 0 < W := liveWidthStock_pos p b ⟨j.2, j.1.fragmentFits⟩
  have hVge : P * W * (p.w + 1) ≤ AdaptivePacketDirect.volume p := by
    have hvol : AdaptivePacketDirect.volume p =
        p.rows.count * (p.w + 1) + p.description.count := rfl
    rw [hvol, stock_count_factor p b j.1.fragmentFits]
    have heq : P * W * (p.w + 1) = (P * W) * (p.w + 1) := by ring
    rw [heq]; exact Nat.le_add_right _ _
  have hPWV : P * W ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos p.w)).trans hVge
  have hWV : W ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_left _ hPpos).trans hPWV
  have hPV : P ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_right _ hWpos).trans hPWV
  have hwV : p.w + 1 ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hPpos hWpos)).trans hVge
  have hu_pos : 0 < (labelFullControls j.1).2.1.length := by
    rw [labelFullControls_eq]
    simp only [tally_length]
    exact Nat.mul_pos (Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive)
      (tailCount_pos j.1.packet.1 j.1.fragment)
  have hq : (labelFullControls j.1).1.length ≤
      (labelFullControls j.1).1.length * (labelFullControls j.1).2.1.length :=
    Nat.le_mul_of_pos_right _ hu_pos
  refine ⟨?_, hfit.trans hWV, ?_, ?_, ?_⟩
  · calc (labelFullControls j.1).1.length
        ≤ (labelFullControls j.1).1.length * (labelFullControls j.1).2.1.length := hq
      _ ≤ 2 * W := hcover
      _ ≤ 2 * AdaptivePacketDirect.volume p := Nat.mul_le_mul_left 2 hWV
  · have hz : (labelFullControls j.1).2.2.1.length = p.w := by
      rw [labelFullControls_eq]; simp only [← hp, tally_length]
    rw [hz]; exact Nat.le_of_succ_le hwV
  · rw [hP]; exact hPV
  · rw [hWlen]; exact hWV

/-- Coded size of the full controls: each of the five tallies contributes
`2*length + 1`, plus four product nodes. -/
theorem labelFullControls_size_le (j : StrideStage cutoff parameter) :
    size (labelFullControls j.1) ≤
      13 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  obtain ⟨hq, hu, hw, hP, hW⟩ := labelFullControls_lengths_le_volume j
  have hsz : size (labelFullControls j.1) =
      2 * ((labelFullControls j.1).1.length + (labelFullControls j.1).2.1.length +
        (labelFullControls j.1).2.2.1.length + (labelFullControls j.1).2.2.2.1.length +
        (labelFullControls j.1).2.2.2.2.length) + 9 := by
    rw [labelFullControls_eq]
    simp only [size_prod, size_tally, tally_length]
    ring
  rw [hsz]
  omega

/-- The flattened stock rows are the parent bank, of coded size
`≤ 2 * (V + 1)`. -/
theorem stockRows_size_le (j : StrideStage cutoff parameter) :
    size ((stockChunks j.1.packet.1 j.1.fragment).flatten) ≤
      2 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  set p := j.1.packet.1 with hp
  set b := j.1.fragment with hb
  have hflat : (stockChunks p b).flatten = parentBank p :=
    stockChunks_flatten p b j.1.fragmentFits
      (liveWidthStock_pos p b ⟨j.2, j.1.fragmentFits⟩)
  have hrows : size (parentBank p) ≤ p.rows.count * (2 * p.w + 2) + 1 :=
    flatRows_size_le p
  have hvol : AdaptivePacketDirect.volume p =
      p.rows.count * (p.w + 1) + p.description.count := rfl
  have hmul : p.rows.count * (2 * p.w + 2) ≤
      2 * (AdaptivePacketDirect.volume p) := by
    have h1 : p.rows.count * (2 * p.w + 2) = 2 * (p.rows.count * (p.w + 1)) := by ring
    rw [h1, hvol]; omega
  rw [hflat]
  omega

/-- **Forward gather input size.** `size (forwardInput p b
(labelFullControls i)) ≤ 48 * (V + 1)` for the actual stage `j`,
`i = j.1`, `p = i.packet.1`, `b = i.fragment`. -/
theorem forwardInput_size_le_volume (j : StrideStage cutoff parameter) :
    size (forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)) ≤
      48 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  obtain ⟨hq, hu, hw, hP, hW⟩ := labelFullControls_lengths_le_volume j
  have hz : (labelFullControls j.1).2.2.1.length = j.1.packet.1.w := by
    rw [labelFullControls_eq]; simp [tally_length]
  have hzero : size (zeroOfControls (labelFullControls j.1)) =
      2 * j.1.packet.1.w + 1 :=
    size_zeroOfControls j.1.packet.1 (labelFullControls j.1) hz
  have hrows := stockRows_size_le j
  have ht1 : size (labelFullControls j.1).1 =
      2 * (labelFullControls j.1).1.length + 1 :=
    size_tally_any _
  have ht2 : size (labelFullControls j.1).2.1 =
      2 * (labelFullControls j.1).2.1.length + 1 :=
    size_tally_any _
  have ht3 : size (labelFullControls j.1).2.2.2.1 =
      2 * (labelFullControls j.1).2.2.2.1.length + 1 :=
    size_tally_any _
  have ht4 : size (labelFullControls j.1).2.2.2.2 =
      2 * (labelFullControls j.1).2.2.2.2.length + 1 :=
    size_tally_any _
  have hexp : size (forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)) =
      size (labelFullControls j.1).1 +
        ((size (labelFullControls j.1).2.2.2.1 +
            size (labelFullControls j.1).2.2.2.2 +
            size ((stockChunks j.1.packet.1 j.1.fragment).flatten) + 1) +
          (size (labelFullControls j.1).2.1 +
            size (zeroOfControls (labelFullControls j.1)) + 1) + 1 + 1) + 3 := by
    show size ((labelFullControls j.1).1,
      (((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.2.2.2),
        (stockChunks j.1.packet.1 j.1.fragment).flatten),
        ((labelFullControls j.1).2.1,
          zeroOfControls (labelFullControls j.1)), []) = _
    simp only [size_prod, size_nil]
    ring
  rw [hexp, ht1, ht2, ht3, ht4, hzero]
  omega

/-- **Controls paired with the encoded packet.** `size
(labelFullControls i, encodedPair p) ≤ 48 * (V + 1)` for the actual
stage `j`, `i = j.1`, `p = i.packet.1`. -/
theorem labelFullControls_encodedPair_size_le_volume
    (j : StrideStage cutoff parameter) :
    size (labelFullControls j.1, encodedPair j.1.packet.1) ≤
      48 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  have hctl := labelFullControls_size_le j
  have henc := encodedPair_size_le_volume j.1.packet.1
  have hpair : size (labelFullControls j.1, encodedPair j.1.packet.1) =
      size (labelFullControls j.1) + size (encodedPair j.1.packet.1) + 1 :=
    size_prod _
  rw [hpair]
  omega

/-- **Excess width factor, exact.** The zero record parked in the
forward input has `size zero + 11 = 2 * (p.w + 1) + 10`: the gather
budget's leading factor `size zero + 11` is twice the coded word width
plus an excess of exactly `10`. -/
theorem zeroPlusEleven_eq (j : StrideStage cutoff parameter) :
    size (zeroOfControls (labelFullControls j.1)) + 11 =
      2 * (j.1.packet.1.w + 1) + 10 := by
  have hz : (labelFullControls j.1).2.2.1.length = j.1.packet.1.w := by
    rw [labelFullControls_eq]; simp [tally_length]
  have hzero := size_zeroOfControls j.1.packet.1 (labelFullControls j.1) hz
  rw [hzero]; ring

/-- **Rows budget term.** `(size zero + 11) * size rows ≤
24 * (p.w + 1) * (V + 1)`, where `rows = (stockChunks p b).flatten` and
`V = volume p`.  The excess factor `+10` over `2*(w+1)` is absorbed by
`2*w + 12 ≤ 12 * (w + 1)`; `size rows ≤ 2*(V+1)`.  Hence the term is
`≤ 24 * (V * (w+1) + (w+1))`: linear in `V` at fixed width, with the
width factor made explicit — it is **not** `≤ C*(V+1)` uniformly in
`w` for any fixed `C` independent of `w`. -/
theorem gatherRowsBudget_le_volume (j : StrideStage cutoff parameter) :
    (size (zeroOfControls (labelFullControls j.1)) + 11) *
        size ((stockChunks j.1.packet.1 j.1.fragment).flatten) ≤
      24 * (j.1.packet.1.w + 1) *
        (AdaptivePacketDirect.volume j.1.packet.1 + 1) ∧
    (size (zeroOfControls (labelFullControls j.1)) + 11) *
        size ((stockChunks j.1.packet.1 j.1.fragment).flatten) ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 * (j.1.packet.1.w + 1) +
        (j.1.packet.1.w + 1)) := by
  have hfactor := zeroPlusEleven_eq j
  have hrows := stockRows_size_le j
  have hle1 : size (zeroOfControls (labelFullControls j.1)) + 11 ≤
      12 * (j.1.packet.1.w + 1) := by rw [hfactor]; omega
  have hprod : (size (zeroOfControls (labelFullControls j.1)) + 11) *
        size ((stockChunks j.1.packet.1 j.1.fragment).flatten) ≤
      (12 * (j.1.packet.1.w + 1)) *
        (2 * (AdaptivePacketDirect.volume j.1.packet.1 + 1)) :=
    Nat.mul_le_mul hle1 hrows
  refine ⟨?_, ?_⟩
  · calc (size (zeroOfControls (labelFullControls j.1)) + 11) *
          size ((stockChunks j.1.packet.1 j.1.fragment).flatten)
        ≤ (12 * (j.1.packet.1.w + 1)) *
            (2 * (AdaptivePacketDirect.volume j.1.packet.1 + 1)) := hprod
      _ = 24 * (j.1.packet.1.w + 1) *
            (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by ring
  · calc (size (zeroOfControls (labelFullControls j.1)) + 11) *
          size ((stockChunks j.1.packet.1 j.1.fragment).flatten)
        ≤ (12 * (j.1.packet.1.w + 1)) *
            (2 * (AdaptivePacketDirect.volume j.1.packet.1 + 1)) := hprod
      _ = 24 * (AdaptivePacketDirect.volume j.1.packet.1 *
              (j.1.packet.1.w + 1) + (j.1.packet.1.w + 1)) := by ring

#print axioms labelFullControls_lengths_le_volume
#print axioms labelFullControls_size_le
#print axioms stockRows_size_le
#print axioms forwardInput_size_le_volume
#print axioms labelFullControls_encodedPair_size_le_volume
#print axioms zeroPlusEleven_eq
#print axioms gatherRowsBudget_le_volume

end AdaptiveTape.NativeGatherInputSize
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
