/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideInputABI
import AdaptiveNativeGatherVolumeClosure
import AdaptiveArityCore

/-! # Native stride size: unconditional linear count bounds for the real stage inputs

For a real `StrideStage cutoff parameter` `j` (a `RectStageInput` with
`0 < fragment`), the two actual stride input trees

* `strideInput j` (`AdaptiveNativeStrideGather.strideInput`): the `send`
  of `((compactLabelFactors j.1, tally j.1.fragment, headerVal p), bitRows p)`, and
* `abiInput j` (`AdaptiveNativeStrideInputABI.abiInput`): the right-associated
  fork of `send (compactLabelFactors j.1)`, `send (tally j.1.fragment)` and
  the real packet native input,

have tree counts bounded unconditionally (no extra hypotheses on `j`)
by a fixed constant times the packet volume `V = AdaptivePacketDirect.volume p`
plus `1`, where `p = j.1.packet.1`.

Tier 1 (`*_count_le_tier1`) charges the compact geometry factors and the
fragment tally explicitly:
`count ≤ 12 * (V + 1) + size (compactLabelFactors j.1) + size (tally j.1.fragment)`.

Tier 2 (`*_count_le_volume`, `*_count_le_predPoly`) then bounds those
factor tallies by the actual geometry of the stage: with
`N, R, C` the label/shift/clock fields, `batchFits` gives
`N * (R * C) ≤ 2 ^ fragment`, hence `N, R, C ≤ 2 ^ fragment ≤ 2 ^ p.n ≤ V`,
and `batches ≤ 2 ^ fragment + 1 ≤ V + 1` (division by a positive width
plus at most one).  The fragment itself satisfies
`fragment ≤ p.n ≤ 2 ^ p.n ≤ V`.  So both counts are `≤ 24 * (V + 1)`,
and in particular `≤ 24 * (V + 1) * (2 + interchangeArity parameter p.n)`
(the PredPoly shape with exponent `1`; the argument in fact gives
exponent `0`).  The packet part (`headerVal`, `bitRows`, native input)
is bounded by the checked `encodedPair_size_add_one_le`
(`AdaptiveNativePacketFlatRead`): `size (encodedPair p) + 1 ≤ 6 * (V + 1)`,
and `size (headerVal p) = p.description.count ≤ V`. -/

namespace AdaptiveTape.NativeStrideSize

open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeStrideInputABI
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativeGatherVolumeClosure
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

variable {cutoff parameter : ℕ}

/-- `(send x).count = size x` definitionally. -/
theorem count_send {X : Type*} [Codec X] (x : X) : (send x).count = size x := rfl

/-- The packet volume, unfolded (the `rfl` form used throughout the
packet files). -/
theorem volume_eq (p : Packet) :
    AdaptivePacketDirect.volume p =
      p.rows.count * (p.w + 1) + p.description.count := rfl

theorem description_count_le_volume (p : Packet) :
    p.description.count ≤ AdaptivePacketDirect.volume p :=
  Nat.le_add_left _ _

/-- `p.rows.count ≤ volume p`. -/
theorem rows_count_le_volume (p : Packet) :
    p.rows.count ≤ AdaptivePacketDirect.volume p := by
  rw [volume_eq]
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)

/-- The tail count `S0 ≥ 2 ^ p.n`: every other factor is positive
(`room` positivity from packet admissibility). -/
theorem two_pow_n_le_tailCount (p : Packet) (b : ℕ) :
    2 ^ p.n ≤ tailCount p b := by
  have hG : 0 < room p.G :=
    room_pos_of_admissible p p.G (fun d hd => (p.admissible d (by simp [hd])).1)
  have hB : 0 < room p.B :=
    room_pos_of_admissible p p.B (fun d hd => (p.admissible d (by simp [hd])).1)
  have h1 : (0 : ℕ) < 2 ^ (p.n - b) * room p.G := Nat.mul_pos (pow_pos (by norm_num : (0:ℕ) < 2) _) hG
  unfold tailCount
  exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ hB)

/-- `2 ^ p.n ≤ p.rows.count`, via `stock_count_factor` at the stage
fragment: `rows = P * (2 ^ b * S0)` with `P ≥ 1` and `S0 ≥ 2 ^ p.n`. -/
theorem two_pow_n_le_rows (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    2 ^ p.n ≤ p.rows.count := by
  have hP : 0 < prefixCount p := prefixCount_pos p
  rw [stock_count_factor p b hb]
  unfold liveWidthStock middleExtent
  have hS := two_pow_n_le_tailCount p b
  have h1 : tailCount p b ≤ 2 ^ b * tailCount p b :=
    Nat.le_mul_of_pos_left _ (pow_pos (by norm_num : (0:ℕ) < 2) _)
  have h2 : 2 ^ b * tailCount p b ≤ prefixCount p * (2 ^ b * tailCount p b) :=
    Nat.le_mul_of_pos_left _ hP
  exact hS.trans (h1.trans h2)

/-- `2 ^ p.n ≤ volume p`. -/
theorem two_pow_n_le_volume (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    2 ^ p.n ≤ AdaptivePacketDirect.volume p :=
  (two_pow_n_le_rows p b hb).trans (rows_count_le_volume p)

/-- `p.n ≤ volume p` (via `p.n ≤ 2 ^ p.n`). -/
theorem n_le_volume (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    p.n ≤ AdaptivePacketDirect.volume p :=
  Nat.lt_two_pow_self.le.trans (two_pow_n_le_volume p b hb)

/-- For a stage input, `2 ^ fragment ≤ volume` and `fragment ≤ volume`. -/
theorem pow_fragment_le_volume (i : RectStageInput cutoff parameter) :
    2 ^ i.fragment ≤ AdaptivePacketDirect.volume i.packet.1 :=
  (Nat.pow_le_pow_right (by norm_num) i.fragmentFits).trans
    (two_pow_n_le_volume i.packet.1 i.fragment i.fragmentFits)

theorem fragment_le_volume (i : RectStageInput cutoff parameter) :
    i.fragment ≤ AdaptivePacketDirect.volume i.packet.1 :=
  i.fragmentFits.trans (n_le_volume i.packet.1 i.fragment i.fragmentFits)

/-- The coded size of the packet header value is exactly the packet
description count, hence `≤ volume`. -/
theorem headerVal_size (p : Packet) :
    size (headerVal p) = p.description.count := rfl

/-- `size (bitRows p) ≤ 6 * (volume p + 1)`, from the checked
`encodedPair_size_add_one_le`. -/
theorem bitRows_size_le_volume (p : Packet) :
    size (bitRows p) ≤ 6 * (AdaptivePacketDirect.volume p + 1) := by
  have h := encodedPair_size_add_one_le p
  have hpair : size (encodedPair p) =
      size p.description + size (bitRows p) + 1 := rfl
  omega

/-- `size (encodedPair p) ≤ 6 * (volume p + 1)`. -/
theorem encodedPair_size_le_volume (p : Packet) :
    size (encodedPair p) ≤ 6 * (AdaptivePacketDirect.volume p + 1) := by
  have h := encodedPair_size_add_one_le p
  omega

/-! ## Geometry factor bounds for a stage input -/

/-- The geometry fields of a stage input are definitionally the raw
field lengths, and `batches` is the `Geometry.live` padded count at
width `2 ^ fragment`. -/
theorem geometry_labels_eq (i : RectStageInput cutoff parameter) :
    i.geometry.labels = i.params.2.2.2.2.2.1.length := rfl

theorem geometry_shifts_eq (i : RectStageInput cutoff parameter) :
    i.geometry.shifts = i.coefficients.2.2.2.1.length := rfl

theorem geometry_clocks_eq (i : RectStageInput cutoff parameter) :
    i.geometry.clocks = i.coefficients.2.2.2.2.length := rfl

theorem geometry_batches_eq (i : RectStageInput cutoff parameter) :
    i.geometry.batches =
      2 ^ i.fragment /
        (i.params.2.2.2.2.2.1.length *
          (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length)) +
      (if 2 ^ i.fragment %
          (i.params.2.2.2.2.2.1.length *
            (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length)) = 0
        then 0 else 1) := rfl

/-- `labels, shifts, clocks ≤ 2 ^ fragment ≤ volume`, from `batchFits`
and the separate positivities; `batches ≤ 2 ^ fragment + 1 ≤ volume + 1`. -/
theorem geometry_factors_le (i : RectStageInput cutoff parameter) :
    i.geometry.batches ≤ AdaptivePacketDirect.volume i.packet.1 + 1 ∧
    i.geometry.labels ≤ AdaptivePacketDirect.volume i.packet.1 ∧
    i.geometry.shifts ≤ AdaptivePacketDirect.volume i.packet.1 ∧
    i.geometry.clocks ≤ AdaptivePacketDirect.volume i.packet.1 := by
  have hpow := pow_fragment_le_volume i
  have hpos : 0 < i.params.2.2.2.2.2.1.length *
      (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length) :=
    Nat.mul_pos i.labelsPositive (Nat.mul_pos i.shiftsPositive i.clocksPositive)
  have hN : i.params.2.2.2.2.2.1.length ≤ 2 ^ i.fragment :=
    (Nat.le_mul_of_pos_right _
      (Nat.mul_pos i.shiftsPositive i.clocksPositive)).trans i.batchFits
  have hR : i.coefficients.2.2.2.1.length ≤ 2 ^ i.fragment := by
    have h1 : i.coefficients.2.2.2.1.length ≤
        i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length :=
      Nat.le_mul_of_pos_right _ i.clocksPositive
    have h2 : i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length ≤
        i.params.2.2.2.2.2.1.length *
          (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length) :=
      Nat.le_mul_of_pos_left _ i.labelsPositive
    exact (h1.trans h2).trans i.batchFits
  have hC : i.coefficients.2.2.2.2.length ≤ 2 ^ i.fragment := by
    have h1 : i.coefficients.2.2.2.2.length ≤
        i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length :=
      Nat.le_mul_of_pos_left _ i.shiftsPositive
    have h2 : i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length ≤
        i.params.2.2.2.2.2.1.length *
          (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length) :=
      Nat.le_mul_of_pos_left _ i.labelsPositive
    exact (h1.trans h2).trans i.batchFits
  have hB : i.geometry.batches ≤ 2 ^ i.fragment + 1 := by
    rw [geometry_batches_eq]
    have hdiv : 2 ^ i.fragment /
        (i.params.2.2.2.2.2.1.length *
          (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length)) ≤
        2 ^ i.fragment := Nat.div_le_self _ _
    by_cases h0 : 2 ^ i.fragment %
        (i.params.2.2.2.2.2.1.length *
          (i.coefficients.2.2.2.1.length * i.coefficients.2.2.2.2.length)) = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · rw [geometry_labels_eq]; exact hN.trans hpow
  · rw [geometry_shifts_eq]; exact hR.trans hpow
  · rw [geometry_clocks_eq]; exact hC.trans hpow

/-- Coded size of the four compact factor tallies:
`size (compactLabelFactors i) ≤ 9 * (volume + 1)`. -/
theorem compactLabelFactors_size_le_volume (i : RectStageInput cutoff parameter) :
    size (compactLabelFactors i) ≤
      9 * (AdaptivePacketDirect.volume i.packet.1 + 1) := by
  obtain ⟨hB, hN, hR, hC⟩ := geometry_factors_le i
  have hsz : size (compactLabelFactors i) =
      2 * (i.geometry.batches + i.geometry.labels +
        i.geometry.shifts + i.geometry.clocks) + 7 := by
    show size ((tally i.geometry.batches, tally i.geometry.labels),
      (tally i.geometry.shifts, tally i.geometry.clocks)) = _
    simp only [size_prod, size_tally, tally_length]
    ring
  rw [hsz]
  omega

/-- Coded size of the fragment tally: `≤ 2 * volume + 1`. -/
theorem fragment_tally_size_le_volume (i : RectStageInput cutoff parameter) :
    size (tally i.fragment) ≤ 2 * AdaptivePacketDirect.volume i.packet.1 + 1 := by
  have h := fragment_le_volume i
  rw [size_tally, tally_length]
  omega

/-! ## Tier 1: explicit factor + fragment charges -/

/-- `(strideInput j).count` with the compact factors and fragment tally
charged explicitly; the packet header/rows part costs `12 * (V + 1)`. -/
theorem strideInput_count_le_tier1 (j : StrideStage cutoff parameter) :
    (strideInput j).count ≤
      12 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) +
        size (compactLabelFactors j.1) + size (tally j.1.fragment) := by
  have hhead : size (headerVal j.1.packet.1) ≤
      AdaptivePacketDirect.volume j.1.packet.1 := by
    rw [headerVal_size]; exact description_count_le_volume _
  have hrows := bitRows_size_le_volume j.1.packet.1
  have hcount : (strideInput j).count =
      size ((compactLabelFactors j.1, tally j.1.fragment,
        headerVal j.1.packet.1), bitRows j.1.packet.1) := count_send _
  rw [hcount]
  have hexp : size ((compactLabelFactors j.1, tally j.1.fragment,
        headerVal j.1.packet.1), bitRows j.1.packet.1) =
      size (compactLabelFactors j.1) + (size (tally j.1.fragment) +
        (size (headerVal j.1.packet.1) + size (bitRows j.1.packet.1) + 1) + 1) + 1 := by
    simp only [size_prod]
    ring
  rw [hexp]
  omega

/-- `(abiInput j).count` with the compact factors and fragment tally
charged explicitly; the packet native-input part costs
`12 * (V + 1)`. -/
theorem abiInput_count_le_tier1 (j : StrideStage cutoff parameter) :
    (abiInput j).count ≤
      12 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) +
        size (compactLabelFactors j.1) + size (tally j.1.fragment) := by
  have henc := encodedPair_size_le_volume j.1.packet.1
  have hinput : (AdaptivePacketNative.input j.1.packet.1).count =
      size (encodedPair j.1.packet.1) := by
    rw [nativeInput_eq]; exact count_send _
  have hcount : (abiInput j).count =
      size (compactLabelFactors j.1) + size (tally j.1.fragment) +
        (AdaptivePacketNative.input j.1.packet.1).count + 2 := by
    show (Tree.fork (send (compactLabelFactors j.1))
      (Tree.fork (send (tally j.1.fragment))
        (AdaptivePacketNative.input j.1.packet.1))).count = _
    simp only [Tree.count, count_send]
    ring
  rw [hcount, hinput]
  omega

/-! ## Tier 2: pure linear volume bound, and the PredPoly shape -/

/-- `(strideInput j).count ≤ 24 * (volume + 1)`, unconditionally. -/
theorem strideInput_count_le_volume (j : StrideStage cutoff parameter) :
    (strideInput j).count ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  have h1 := strideInput_count_le_tier1 j
  have h2 := compactLabelFactors_size_le_volume j.1
  have h3 := fragment_tally_size_le_volume j.1
  omega

/-- `(abiInput j).count ≤ 24 * (volume + 1)`, unconditionally. -/
theorem abiInput_count_le_volume (j : StrideStage cutoff parameter) :
    (abiInput j).count ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  have h1 := abiInput_count_le_tier1 j
  have h2 := compactLabelFactors_size_le_volume j.1
  have h3 := fragment_tally_size_le_volume j.1
  omega

/-- PredPoly shape (exponent `1`): both counts are
`≤ 24 * (volume + 1) * (2 + interchangeArity parameter p.n)`. -/
theorem strideInput_count_le_predPoly (j : StrideStage cutoff parameter) :
    (strideInput j).count ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) *
        (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) := by
  have h := strideInput_count_le_volume j
  have hpos : 0 < 2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n := by omega
  calc (strideInput j).count
      ≤ 24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := h
    _ ≤ 24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) *
        (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) :=
      Nat.le_mul_of_pos_right _ hpos

theorem abiInput_count_le_predPoly (j : StrideStage cutoff parameter) :
    (abiInput j).count ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) *
        (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) := by
  have h := abiInput_count_le_volume j
  have hpos : 0 < 2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n := by omega
  calc (abiInput j).count
      ≤ 24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := h
    _ ≤ 24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) *
        (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) :=
      Nat.le_mul_of_pos_right _ hpos

#print axioms strideInput_count_le_tier1
#print axioms abiInput_count_le_tier1
#print axioms strideInput_count_le_volume
#print axioms abiInput_count_le_volume
#print axioms strideInput_count_le_predPoly
#print axioms abiInput_count_le_predPoly

end AdaptiveTape.NativeStrideSize
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
