/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideLeaves
import AdaptiveNativeStrideSize

/-! # Native stride stock: `assemblyMatSize` on the actual stage input is linear in packet volume

For an actual `StrideStage cutoff parameter` `j`, the materialised size
`assemblyMatSize w₀` of the real assembly input
`w₀ = ((compactLabelFactors j.1, tally j.1.fragment, headerVal p), bitRows p)`
(where `p = j.1.packet.1`) is at most `300 * (volume p + 1)`.

This is a pure size bound (no task/clock claim).  The fourteen summands of
`assemblyMatSize` are, on the actual input, tallies (or the input itself,
the packet encoded pair, and the assembled value):

* `tallySub`/`tallyPow` pieces are `tally (p.n - b)`, `tally (2^(p.n-b))`,
  `tally (2^b)`; each exponent count divides `S0 = tailCount p b`
  (positive `room` factors), and `S0 ≤ W = liveWidthStock p b ≤ V`.
* `roomTally (shape ·)` pieces are `tally (room p.G)`, `tally (room p.B)`,
  again `≤ S0`; the two partial products in the tail chain are
  `tally (2^n * roomB)` and `tally (roomG * (2^n * roomB))`, both `≤ S0`
  since every other factor of `S0` is positive.
* `tailTallyOf` is `tally S0` (`tailTallyOf_live`).
* The `(q, u)` bytes are `tally (B*N)` and `tally (J*S0)` with
  `J = R*C`: the production cover `q*u ≤ 2*W` (from
  `labelHeaderControls_conform`) plus `u ≥ 1` gives `q ≤ 2*W ≤ 2*V`,
  the stride fit gives `u ≤ W ≤ V`, and `J ≤ u`.
* Input/rows/header pieces use the checked tier-2 bounds of
  `AdaptiveNativeStrideSize` (`24*(V+1)`, `6*(V+1)`, …).

Here `V = AdaptivePacketDirect.volume p ≥ P*W*(p.w+1)` with
`P = prefixCount p ≥ 1`, so `W ≤ V` and `P*W ≤ V`. -/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeStrideStock

open AdaptiveTape.NativeStrideAssemblyPrice
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeStrideSize
open AdaptiveTape.NativeGatherVolumeClosure
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativeLinearMul (linearMulTally linearMulTally_tally)
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_tally)
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative

variable {cutoff parameter : ℕ}

/-- **The stock bound.** For an actual positive-fragment stage `j`,
`assemblyMatSize` of the real assembly input is at most
`300 * (volume + 1)`. -/
theorem assemblyMatSize_strideStage_le (j : StrideStage cutoff parameter) :
    assemblyMatSize
        ((compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1),
          bitRows j.1.packet.1) ≤
      300 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  -- Abbreviations (only local `have`s below use the unfolded forms).
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hbpos : 0 < j.1.fragment := j.2
  -- Positivity of the packet rooms and of the tail count.
  have hGpos : 0 < room j.1.packet.1.G :=
    room_pos_of_admissible j.1.packet.1 j.1.packet.1.G
      (fun d hd => (j.1.packet.1.admissible d (by simp [hd])).1)
  have hBpos : 0 < room j.1.packet.1.B :=
    room_pos_of_admissible j.1.packet.1 j.1.packet.1.B
      (fun d hd => (j.1.packet.1.admissible d (by simp [hd])).1)
  have hS0pos : 0 < tailCount j.1.packet.1 j.1.fragment :=
    tailCount_pos j.1.packet.1 j.1.fragment
  have hPpos : 0 < prefixCount j.1.packet.1 := prefixCount_pos j.1.packet.1
  -- Volume dominates `P * W * (w+1)`, hence `W ≤ V`.
  have hVge : prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment *
        (j.1.packet.1.w + 1) ≤ AdaptivePacketDirect.volume j.1.packet.1 := by
    have hvol : AdaptivePacketDirect.volume j.1.packet.1 =
        j.1.packet.1.rows.count * (j.1.packet.1.w + 1) +
          j.1.packet.1.description.count := rfl
    rw [hvol, stock_count_factor j.1.packet.1 j.1.fragment hb]
    exact Nat.le_add_right _ _
  have hPWV : prefixCount j.1.packet.1 *
        liveWidthStock j.1.packet.1 j.1.fragment ≤
      AdaptivePacketDirect.volume j.1.packet.1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hVge
  have hWV : liveWidthStock j.1.packet.1 j.1.fragment ≤
      AdaptivePacketDirect.volume j.1.packet.1 :=
    (Nat.le_mul_of_pos_left _ hPpos).trans hPWV
  -- `S0 ≤ W` since `W = 2^b * S0`.
  have hS0W : tailCount j.1.packet.1 j.1.fragment ≤
      liveWidthStock j.1.packet.1 j.1.fragment := by
    unfold liveWidthStock middleExtent
    exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num : (0 : ℕ) < 2) _)
  have hS0V : tailCount j.1.packet.1 j.1.fragment ≤
      AdaptivePacketDirect.volume j.1.packet.1 := hS0W.trans hWV
  -- Every factor of `S0` and the two partial tail products are `≤ S0`.
  have h2nS0 : 2 ^ j.1.packet.1.n ≤ tailCount j.1.packet.1 j.1.fragment := by
    have e : tailCount j.1.packet.1 j.1.fragment =
        2 ^ j.1.packet.1.n *
          (2 ^ (j.1.packet.1.n - j.1.fragment) * room j.1.packet.1.G *
            room j.1.packet.1.B) := by
      unfold tailCount; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 2) _) hGpos) hBpos)
  have h2bS0 : 2 ^ j.1.fragment ≤ tailCount j.1.packet.1 j.1.fragment :=
    (Nat.pow_le_pow_right (by norm_num) hb).trans h2nS0
  have hnbS0 : 2 ^ (j.1.packet.1.n - j.1.fragment) ≤
      tailCount j.1.packet.1 j.1.fragment := by
    have e : tailCount j.1.packet.1 j.1.fragment =
        2 ^ (j.1.packet.1.n - j.1.fragment) *
          (room j.1.packet.1.G * 2 ^ j.1.packet.1.n * room j.1.packet.1.B) := by
      unfold tailCount; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (Nat.mul_pos hGpos (pow_pos (by norm_num : (0 : ℕ) < 2) _)) hBpos)
  have hGS0 : room j.1.packet.1.G ≤ tailCount j.1.packet.1 j.1.fragment := by
    have e : tailCount j.1.packet.1 j.1.fragment =
        room j.1.packet.1.G *
          (2 ^ (j.1.packet.1.n - j.1.fragment) * 2 ^ j.1.packet.1.n *
            room j.1.packet.1.B) := by
      unfold tailCount; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 2) _)
        (pow_pos (by norm_num : (0 : ℕ) < 2) _)) hBpos)
  have hBS0 : room j.1.packet.1.B ≤ tailCount j.1.packet.1 j.1.fragment := by
    have e : tailCount j.1.packet.1 j.1.fragment =
        room j.1.packet.1.B *
          (2 ^ (j.1.packet.1.n - j.1.fragment) * room j.1.packet.1.G *
            2 ^ j.1.packet.1.n) := by
      unfold tailCount; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 2) _)
        hGpos) (pow_pos (by norm_num : (0 : ℕ) < 2) _))
  have hB2nS0 : room j.1.packet.1.B * 2 ^ j.1.packet.1.n ≤
      tailCount j.1.packet.1 j.1.fragment := by
    calc room j.1.packet.1.B * 2 ^ j.1.packet.1.n
        = 2 ^ j.1.packet.1.n * room j.1.packet.1.B := by ring
      _ ≤ (2 ^ (j.1.packet.1.n - j.1.fragment) * room j.1.packet.1.G) *
            (2 ^ j.1.packet.1.n * room j.1.packet.1.B) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos
            (pow_pos (by norm_num : (0 : ℕ) < 2) _) hGpos)
      _ = tailCount j.1.packet.1 j.1.fragment := by unfold tailCount; ring
  have hGB2nS0 : room j.1.packet.1.G * room j.1.packet.1.B * 2 ^ j.1.packet.1.n ≤
      tailCount j.1.packet.1 j.1.fragment := by
    calc room j.1.packet.1.G * room j.1.packet.1.B * 2 ^ j.1.packet.1.n
        = 2 ^ j.1.packet.1.n * (room j.1.packet.1.G * room j.1.packet.1.B) := by ring
      _ ≤ 2 ^ (j.1.packet.1.n - j.1.fragment) *
            (2 ^ j.1.packet.1.n * (room j.1.packet.1.G * room j.1.packet.1.B)) :=
          Nat.le_mul_of_pos_left _ (pow_pos (by norm_num : (0 : ℕ) < 2) _)
      _ = tailCount j.1.packet.1 j.1.fragment := by unfold tailCount; ring
  -- Production `(q, u)` bounds from conformance.
  obtain ⟨hqB, huJ, -, hJlen⟩ := labelHeaderControls_lengths j.1
  have hconf := labelHeaderControls_conform j.1
  have hfit : (labelHeaderControls j.1).2.1.length ≤
      liveWidthStock j.1.packet.1 j.1.fragment := hconf.1
  have hcover : (labelHeaderControls j.1).1.length *
        (labelHeaderControls j.1).2.1.length ≤
      2 * liveWidthStock j.1.packet.1 j.1.fragment := hconf.2.1
  rw [huJ] at hfit
  rw [hqB, huJ] at hcover
  have huV : j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment ≤
      AdaptivePacketDirect.volume j.1.packet.1 := hfit.trans hWV
  have hupos : 0 < j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment :=
    Nat.mul_pos (Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive) hS0pos
  have hqV : j.1.geometry.batches * j.1.geometry.labels ≤
      2 * AdaptivePacketDirect.volume j.1.packet.1 := by
    have h1 : j.1.geometry.batches * j.1.geometry.labels ≤
        (j.1.geometry.batches * j.1.geometry.labels) *
          (j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment) :=
      Nat.le_mul_of_pos_right _ hupos
    exact h1.trans (hcover.trans (Nat.mul_le_mul_left 2 hWV))
  have hJV : j.1.geometry.stride ≤
      AdaptivePacketDirect.volume j.1.packet.1 := by
    have h1 : j.1.geometry.stride ≤
        j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment :=
      Nat.le_mul_of_pos_right _ hS0pos
    exact h1.trans huV
  have hnV : j.1.packet.1.n ≤ AdaptivePacketDirect.volume j.1.packet.1 :=
    n_le_volume j.1.packet.1 j.1.fragment hb
  have hbV : j.1.fragment ≤ AdaptivePacketDirect.volume j.1.packet.1 :=
    fragment_le_volume j.1
  have hnbV : j.1.packet.1.n - j.1.fragment ≤
      AdaptivePacketDirect.volume j.1.packet.1 := by omega
  have h2GS0 : room j.1.packet.1.G * 2 ^ j.1.packet.1.n ≤
      tailCount j.1.packet.1 j.1.fragment := by
    calc room j.1.packet.1.G * 2 ^ j.1.packet.1.n
        = 2 ^ j.1.packet.1.n * room j.1.packet.1.G := by ring
      _ = (2 ^ j.1.packet.1.n * room j.1.packet.1.G) * 1 := by ring
      _ ≤ (2 ^ j.1.packet.1.n * room j.1.packet.1.G) *
            (2 ^ (j.1.packet.1.n - j.1.fragment) * room j.1.packet.1.B) :=
          Nat.mul_le_mul_left _ (Nat.mul_pos
            (pow_pos (by norm_num : (0 : ℕ) < 2) _) hBpos)
      _ = tailCount j.1.packet.1 j.1.fragment := by unfold tailCount; ring
  have hGB2nS0b : (room j.1.packet.1.B * 2 ^ j.1.packet.1.n) *
        room j.1.packet.1.G ≤ tailCount j.1.packet.1 j.1.fragment := by
    have e : (room j.1.packet.1.B * 2 ^ j.1.packet.1.n) * room j.1.packet.1.G =
        room j.1.packet.1.G * room j.1.packet.1.B * 2 ^ j.1.packet.1.n := by ring
    rw [e]; exact hGB2nS0
  -- Value identifications on the actual input.
  have htail : tailTallyOf (compactLabelFactors j.1, tally j.1.fragment,
        headerVal j.1.packet.1) =
      tally (tailCount j.1.packet.1 j.1.fragment) :=
    tailTallyOf_live j.1.packet.1 j.1.fragment _
  have hq : linearMulTally (compactLabelFactors j.1).1 =
      (labelHeaderControls j.1).1 := compactLabelPair_fst j.1
  have hJ : linearMulTally (compactLabelFactors j.1).2 =
      labelStrideTally j.1 := compactLabelPair_snd j.1
  have hu2 : linearMulTally (labelStrideTally j.1,
        tally (tailCount j.1.packet.1 j.1.fragment)) =
      (labelHeaderControls j.1).2.1 := by
    simp [labelStrideTally, labelHeaderControls, linearMulTally_tally,
      Geometry.stride]
  have hlive : liveControlsOf (compactLabelFactors j.1, tally j.1.fragment,
        headerVal j.1.packet.1) =
      ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) :=
    liveControlsOf_eq j.1
  -- Expand `assemblyMatSize` on the literal input (definitional projections).
  show size ((compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1),
        bitRows j.1.packet.1)
      + size (tallySub (tally j.1.packet.1.n, tally j.1.fragment))
      + size (tallyPow (tallySub (tally j.1.packet.1.n, tally j.1.fragment)))
      + size (tallyPow (tally j.1.packet.1.n))
      + size (roomTally (shape j.1.packet.1.G))
      + size (roomTally (shape j.1.packet.1.B))
      + size (linearTallyMul (tallyPow (tally j.1.packet.1.n),
          roomTally (shape j.1.packet.1.B)))
      + size (linearTallyMul (roomTally (shape j.1.packet.1.G),
          linearTallyMul (tallyPow (tally j.1.packet.1.n),
            roomTally (shape j.1.packet.1.B))))
      + size (tailTallyOf (compactLabelFactors j.1, tally j.1.fragment,
          headerVal j.1.packet.1))
      + size (linearMulTally (compactLabelFactors j.1).1)
      + size (linearMulTally (compactLabelFactors j.1).2)
      + size (linearMulTally (linearMulTally (compactLabelFactors j.1).2,
          tailTallyOf (compactLabelFactors j.1, tally j.1.fragment,
            headerVal j.1.packet.1)))
      + size (liveControlsOf (compactLabelFactors j.1, tally j.1.fragment,
          headerVal j.1.packet.1))
      + size (strideAssemblyValue
          ((compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1),
            bitRows j.1.packet.1))
      ≤ 300 * (AdaptivePacketDirect.volume j.1.packet.1 + 1)
  -- Rewrite every piece to a tally (or label byte) of explicit length.
  rw [tallySub_tally, tallyPow_eq, tallyPow_eq, room_shape, room_shape]
  simp only [linearTallyMul_tally, htail, hq, hJ, hu2, hlive]
  rw [strideAssemblyValue_job j.1 j.2]
  · -- Bound each reassembled piece; `omega` closes the sum.
    have hinput : size ((compactLabelFactors j.1, tally j.1.fragment,
          headerVal j.1.packet.1), bitRows j.1.packet.1) ≤
        24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) :=
      strideInput_count_le_volume j
    have hqsz : size (labelHeaderControls j.1).1 ≤
        5 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
      have e : size (labelHeaderControls j.1).1 =
          2 * (j.1.geometry.batches * j.1.geometry.labels) + 1 := by
        show size (tally (j.1.geometry.batches * j.1.geometry.labels)) = _
        rw [size_tally, tally_length]
      rw [e]; omega
    have husz : size (labelHeaderControls j.1).2.1 ≤
        3 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
      have e : size (labelHeaderControls j.1).2.1 =
          2 * (j.1.geometry.stride * tailCount j.1.packet.1 j.1.fragment) + 1 := by
        show size (tally (j.1.geometry.stride *
          tailCount j.1.packet.1 j.1.fragment)) = _
        rw [size_tally, tally_length]
      rw [e]; omega
    have hJsz : size (labelStrideTally j.1) ≤
        3 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
      have e : size (labelStrideTally j.1) = 2 * j.1.geometry.stride + 1 := by
        show size (tally (j.1.geometry.shifts * j.1.geometry.clocks)) = _
        rw [size_tally, tally_length]
        simp [Geometry.stride]
      rw [e]; omega
    have hlusz : size ((labelHeaderControls j.1).1,
          (labelHeaderControls j.1).2.1) ≤
        9 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
      have e : size ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) =
          size (labelHeaderControls j.1).1 + size (labelHeaderControls j.1).2.1 + 1 :=
        size_prod _
      rw [e]; omega
    have hvalsz : size ((strideJob j.1 j.2).lu, tally (strideJob j.1 j.2).b,
          encodedPair j.1.packet.1) ≤
        20 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
      have hlu : (strideJob j.1 j.2).lu =
          ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) := rfl
      have hb2 : (strideJob j.1 j.2).b = j.1.fragment := rfl
      rw [hlu, hb2]
      have henc := encodedPair_size_le_volume j.1.packet.1
      have hfsz : size (tally j.1.fragment) ≤
          3 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
        rw [size_tally, tally_length]; omega
      have e : size ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) +
            (size (tally j.1.fragment) + size (encodedPair j.1.packet.1) + 1) + 1 =
          size ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) +
            size (tally j.1.fragment) + size (encodedPair j.1.packet.1) + 2 := by ring
      have e2 : size ((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1) +
            (size (tally j.1.fragment) + size (encodedPair j.1.packet.1) + 1) + 1 =
          size (((labelHeaderControls j.1).1, (labelHeaderControls j.1).2.1),
            tally j.1.fragment, encodedPair j.1.packet.1) := by
        simp only [size_prod]
      rw [← e2, e]; omega
    have hsV : j.1.geometry.shifts * j.1.geometry.clocks ≤
        AdaptivePacketDirect.volume j.1.packet.1 := hJV
    simp only [size_tally, tally_length]
    omega

#print axioms assemblyMatSize_strideStage_le

end AdaptiveTape.NativeStrideStock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
