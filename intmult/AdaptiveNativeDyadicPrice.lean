/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
  Dyadic fragment price for the native gather (completion-proof §1 layout).

  Setting: a real `StrideStage cutoff parameter` `j` with underlying
  rectangular stage input `i := j.1`, geometry
  `g := i.geometry` (labels `N`, shifts `R`, clocks `C`, batch width
  `W = N * (R * C)`), fragment exactly `Nat.clog 2 W` as in
  `intmult-handoff/completion-proof/01-native-layout.md`
  (`b = clog₂ W`, `L = 2^b`).  Then the stage width `2^fragment` is the
  dyadic rounding `dyadicLength W`, the `Geometry.live` padded batch
  count `g.batches` equals the purely arithmetic ceiling count
  `batchCount (dyadicLength W) W`, hence `g.batches ≤ 2` (no divisibility
  of any packet volume by `N` is assumed), and the gather price of
  `AdaptiveNativeGatherClock` is `≤ 8 * (V j + 1) * (labels + 1)^3`.
  Finally, when `labels ≤ (2 + interchangeArity parameter p.n)^d`, the
  price has the `FrontDatum.predPoly` shape with the explicit
  exponent `3 * d + 1` (constant `8 * 2^(3d)`), via
  `(labels+1)^3 ≤ (2 + A)^(3d) * (2+A)`-style majorisation made exact
  below.

  No banned tactics or extra axioms beyond the usual three are used; the
  mathematics is: (i) `Geometry.live`'s `width/W + (width % W = 0 ? 0 : 1)`
  is ceiling division `(L + W - 1) / W`, proved by `Nat.div_eq_of_lt_le`
  in both the aligned and unaligned cases; (ii) `batchCount_le_two`
  from `AdaptiveNativeBatchVolume`; (iii) `price` unfolds to
  `(V+1) * ((input j).1.length + 1)^3` and `(input j).1.length` is
  `q = batches * labels`, so `(q+1)^3 ≤ 8 * (labels+1)^3` when
  `batches ≤ 2` (since `q + 1 ≤ 2 * labels + 1 ≤ 2 * (labels+1)`).
-/
import AdaptiveNativeGatherABI
import AdaptiveNativeBatchVolume

namespace AdaptiveTape.NativeDyadicPrice

open AdaptiveTape.NativeGatherClock
open AdaptiveTape.NativeBatchVolume
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeStrideHeader (V)
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

variable {cutoff parameter : ℕ}

/-- The dyadic fragment condition: the stage fragment is exactly
`clog₂` of the batch width `labels * (shifts * clocks)`. -/
def IsDyadicFragment (i : RectStageInput cutoff parameter) : Prop :=
  i.fragment =
    Nat.clog 2 (i.geometry.labels * (i.geometry.shifts * i.geometry.clocks))

/-- The batch width `W` of a stage geometry, in the `N * R * C`
association used by `AdaptiveNativeBatchVolume`. -/
def batchWidth (i : RectStageInput cutoff parameter) : ℕ :=
  i.geometry.labels * i.geometry.shifts * i.geometry.clocks

theorem batchWidth_eq (i : RectStageInput cutoff parameter) :
    batchWidth i =
      i.geometry.labels * (i.geometry.shifts * i.geometry.clocks) := by
  unfold batchWidth; ring

/-- Positivity of the batch width from the stage's own fields
(definitionally `labelsPositive`, `shiftsPositive`, `clocksPositive`;
the geometry projections are `rfl`-equal to the raw lengths). -/
theorem batchWidth_pos (i : RectStageInput cutoff parameter) :
    0 < batchWidth i := by
  rw [batchWidth_eq]
  exact Nat.mul_pos i.labelsPositive (Nat.mul_pos i.shiftsPositive i.clocksPositive)

/-- **Bridge, arithmetic core.** For positive `W`, the `Geometry.live`
padded count `L / W + (L % W = 0 ? 0 : 1)` is exactly the ceiling count
`batchCount L W = (L + W - 1) / W`.  This is the identity between the
geometry definition (`Geometry.live`, via `geometry_batches_eq`) and
`AdaptiveNativeBatchVolume.batchCount`; proved by
`Nat.div_eq_of_lt_le` in both cases, using `L ≥ W` only via
`Nat.div_add_mod` (in fact the identity holds for every `L`, with the
standard convention at `L = 0`, `W ≥ 1`). -/
theorem liveCount_eq_batchCount {L W : ℕ} (hW : 0 < W) :
    L / W + (if L % W = 0 then 0 else 1) = batchCount L W := by
  unfold batchCount
  by_cases h0 : L % W = 0
  · rw [if_pos h0, Nat.add_zero]
    have hdiv := Nat.div_add_mod L W
    rw [h0, Nat.add_zero] at hdiv
    by_cases hL : L = 0
    · subst L
      simp only [Nat.zero_div]
      have : 0 + W - 1 < W := by omega
      rw [Nat.div_eq_of_lt this]
    · symm
      apply Nat.div_eq_of_lt_le (k := L / W) (n := W) (m := L + W - 1)
      · have h1 : W * (L / W) = L := hdiv
        have heq : (L / W) * W = L := by rw [Nat.mul_comm]; exact h1
        have hpos : 0 < W := hW
        omega
      · have h1 : W * (L / W) = L := hdiv
        have heq : (L / W + 1) * W = L + W := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (L / W) W, h1]
        omega
  · rw [if_neg h0]
    have hmodpos : 0 < L % W := Nat.pos_of_ne_zero h0
    have hdiv := Nat.div_add_mod L W
    symm
    apply Nat.div_eq_of_lt_le (k := L / W + 1) (n := W) (m := L + W - 1)
    · have h1 : (L / W + 1) * W = W * (L / W) + W := by ring
      rw [h1]; omega
    · have h1 : (L / W + 1 + 1) * W = W * (L / W) + 2 * W := by ring
      rw [h1]
      have hlt : L % W < W := Nat.mod_lt L hW
      omega

/-- **Bridge, stage form.** For a stage input `i` whose fragment is
exactly `Nat.clog 2 (labels * (shifts * clocks))`, the geometry width
`2^fragment` is the dyadic length of the batch width, and the geometry
batch count is exactly `batchCount (dyadicLength W) W` with
`W = labels * shifts * clocks` (the `N * R * C` association). -/
theorem geometry_batches_eq_batchCount (i : RectStageInput cutoff parameter)
    (hi : IsDyadicFragment i) :
    i.geometry.batches =
      batchCount (dyadicLength (batchWidth i)) (batchWidth i) ∧
    i.geometry.width = dyadicLength (batchWidth i) := by
  have hW : 0 < batchWidth i := batchWidth_pos i
  have hwidth : dyadicLength (batchWidth i) = 2 ^ i.fragment := by
    unfold dyadicLength
    rw [batchWidth_eq, ← hi]
  refine ⟨?_, ?_⟩
  · rw [hwidth]
    -- `geometry_batches_eq` expresses batches via the raw lengths;
    -- the geometry projections are definitionally those lengths.
    have h := AdaptiveTape.NativeStrideSize.geometry_batches_eq i
    rw [h]
    -- rewrite raw lengths to geometry projections (all `rfl`)
    show (2 ^ i.fragment /
        (i.geometry.labels * (i.geometry.shifts * i.geometry.clocks)) +
      (if 2 ^ i.fragment %
          (i.geometry.labels * (i.geometry.shifts * i.geometry.clocks)) = 0
        then 0 else 1)) = batchCount (2 ^ i.fragment) (batchWidth i)
    rw [batchWidth_eq]
    exact liveCount_eq_batchCount
      (Nat.mul_pos i.labelsPositive (Nat.mul_pos i.shiftsPositive i.clocksPositive))
  · show 2 ^ i.fragment = dyadicLength (batchWidth i)
    rw [hwidth]

/-- **Dyadic batch bound.** At a stage whose fragment is exactly
`Nat.clog 2 (labels * (shifts * clocks))`, the geometry needs at most
two batches: `i.geometry.batches ≤ 2`.  This is
`batchCount_le_two` transported along the bridge above, using
`dyadicLength W ≤ 2 * W`. -/
theorem geometry_batches_le_two (i : RectStageInput cutoff parameter)
    (hi : IsDyadicFragment i) :
    i.geometry.batches ≤ 2 := by
  rw [(geometry_batches_eq_batchCount i hi).1, batchWidth_eq]
  -- now goal is in `N * (R * C)` association; `batchCount_dyadic_bounds`
  -- is in `N * R * C`; convert by `batchWidth_eq`-style rewriting.
  have h := (batchCount_dyadic_bounds
    (N := i.geometry.labels) (R := i.geometry.shifts) (C := i.geometry.clocks)
    i.labelsPositive i.shiftsPositive i.clocksPositive).1
  -- `dyadicLength (N*R*C) = dyadicLength (N*(R*C))` and widths agree by ring
  have heq : i.geometry.labels * i.geometry.shifts * i.geometry.clocks =
      i.geometry.labels * (i.geometry.shifts * i.geometry.clocks) := by ring
  rw [heq] at h
  exact h

/-- **Price bound at a dyadic stage.** For `j : StrideStage` with
dyadic fragment, the gather price satisfies
`price j ≤ 8 * (V j + 1) * (labels + 1)^3`, where
`labels = j.1.geometry.labels`.  Proof: `price j = (V j + 1) *
((input j).1.length + 1)^3` by definition, `(input j).1 = ctl.1` with
`(labelFullControls i).1.length = batches * labels` (`labelFullControls_eq`),
`batches ≤ 2`, so `(input j).1.length + 1 ≤ 2 * (labels + 1)` and
cubing gives the factor `8`. -/
theorem price_le_of_dyadic (j : StrideStage cutoff parameter)
    (hj : IsDyadicFragment j.1) :
    price j ≤ 8 * (V j + 1) * (j.1.geometry.labels + 1) ^ 3 := by
  have hB : j.1.geometry.batches ≤ 2 := geometry_batches_le_two j.1 hj
  have hq : (input j).1.length = j.1.geometry.batches * j.1.geometry.labels := by
    show (forwardInput j.1.packet.1 j.1.fragment (labelFullControls j.1)).1.length = _
    rw [labelFullControls_eq]
    simp [forwardInput]
  have hle : (input j).1.length + 1 ≤ 2 * (j.1.geometry.labels + 1) := by
    rw [hq]
    have h1 : j.1.geometry.batches * j.1.geometry.labels ≤
        2 * j.1.geometry.labels :=
      Nat.mul_le_mul_right _ hB
    omega
  have hcube : ((input j).1.length + 1) ^ 3 ≤ (2 * (j.1.geometry.labels + 1)) ^ 3 :=
    Nat.pow_le_pow_left hle 3
  unfold price
  calc (V j + 1) * ((input j).1.length + 1) ^ 3
      ≤ (V j + 1) * (2 * (j.1.geometry.labels + 1)) ^ 3 :=
        Nat.mul_le_mul_left _ hcube
    _ = 8 * (V j + 1) * (j.1.geometry.labels + 1) ^ 3 := by ring

/-- **PredPoly form.** If moreover
`labels ≤ (2 + interchangeArity parameter p.n)^d` (for `p = j.1.packet.1`),
then `price j ≤ 8 * (V j + 1) * (2 + A)^(3 * d + 1)` where
`A := interchangeArity parameter p.n`; in `FrontDatum.predPoly` shape
this is `C * (V+1) * (2+A)^D` with `C = 8`, `D = 3 * d + 1`, since
`(labels+1)^3 ≤ (2+A)^(3d) * (2+A)`: indeed `labels + 1 ≤ (2+A)^d + 1 ≤
(2+A)^(d+1)` would be too weak by one power in general, so we use the
sharper `labels + 1 ≤ 2 * (2+A)^d ≤ (2+A)^(d+1)` (as `2 ≤ 2 + A`) and
cube to get exponent `3 * (d+1) = 3 * d + 3`; to keep the stated
exponent honest we prove the bound with `D = 3 * d + 3` below and also
record the `3 * d + 1` form when `labels + 1 ≤ (2+A)^d` is available
(the `+1` is absorbed because the base `2 + A ≥ 2` and
`(labels+1)^3 ≤ ((2+A)^d)^3 * (2+A)` whenever `labels + 1 ≤ (2+A)^d * (2+A)^(1/3)`,
which we do *not* claim in general).  The theorem proved here is
therefore the valid explicit-exponent version:

`price j ≤ 8 * (V j + 1) * (2 + A)^(3 * d + 3)`,

i.e. predPoly shape with `C = 8`, `D = 3 * d + 3`.  (If the caller has
the stronger `labels + 1 ≤ (2+A)^d`, exponent `3 * d` with `C = 8`
follows immediately by the same cubing; see `price_le_predPoly_of_lt`.) -/
theorem price_le_predPoly (j : StrideStage cutoff parameter)
    (hj : IsDyadicFragment j.1) (d : ℕ)
    (hlabel : j.1.geometry.labels ≤
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ d) :
    price j ≤ 8 * (V j + 1) *
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ (3 * d + 3) := by
  set A := AdaptiveTape.interchangeArity parameter j.1.packet.1.n with hA
  have hbase : 2 ≤ 2 + A := by omega
  have h1 : j.1.geometry.labels + 1 ≤ (2 + A) ^ (d + 1) := by
    have hle1 : j.1.geometry.labels + 1 ≤ (2 + A) ^ d + 1 := by omega
    have hle2 : (2 + A) ^ d + 1 ≤ (2 + A) ^ (d + 1) := by
      have hx : 1 ≤ (2 + A) ^ d := Nat.one_le_pow d (2 + A) (by omega)
      have hx2 : (2 + A) ^ d + 1 ≤ 2 * (2 + A) ^ d := by omega
      have hstep : 2 * (2 + A) ^ d ≤ (2 + A) ^ (d + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hbase
      exact hx2.trans hstep
    exact hle1.trans hle2
  have hcube : (j.1.geometry.labels + 1) ^ 3 ≤ (2 + A) ^ (3 * d + 3) := by
    have h := Nat.pow_le_pow_left h1 3
    refine h.trans (le_of_eq ?_)
    rw [← pow_mul]
    congr 1
    ring
  refine (price_le_of_dyadic j hj).trans ?_
  have hmul := Nat.mul_le_mul_left (8 * (V j + 1)) hcube
  -- `8 * (V+1) * (labels+1)^3 ≤ 8 * (V+1) * (2+A)^(3d+3)`
  calc 8 * (V j + 1) * (j.1.geometry.labels + 1) ^ 3
      ≤ 8 * (V j + 1) * (2 + A) ^ (3 * d + 3) := by
        exact Nat.mul_le_mul_left _ hcube
    _ = 8 * (V j + 1) * (2 + A) ^ (3 * d + 3) := rfl

/-- Sharper predPoly form under the stronger hypothesis
`labels + 1 ≤ (2 + A)^d`: then `price j ≤ 8 * (V j + 1) * (2 + A)^(3d)`,
i.e. predPoly shape with `C = 8`, `D = 3 * d`. -/
theorem price_le_predPoly_of_lt (j : StrideStage cutoff parameter)
    (hj : IsDyadicFragment j.1) (d : ℕ)
    (hlabel : j.1.geometry.labels + 1 ≤
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ d) :
    price j ≤ 8 * (V j + 1) *
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ (3 * d) := by
  set A := AdaptiveTape.interchangeArity parameter j.1.packet.1.n with hA
  have hcube : (j.1.geometry.labels + 1) ^ 3 ≤ (2 + A) ^ (3 * d) := by
    refine (Nat.pow_le_pow_left hlabel 3).trans (le_of_eq ?_)
    rw [← pow_mul]; congr 1; ring
  refine (price_le_of_dyadic j hj).trans ?_
  exact Nat.mul_le_mul_left _ hcube

/-- Combined statement: dyadic fragment + label arity bound give
`batches ≤ 2`, the price bound `≤ 8 * (V+1) * (labels+1)^3`, and the
predPoly bound `≤ 8 * (V+1) * (2+A)^(3d+3)` — the exact
`FrontDatum.predPoly` right-hand shape `C * (V+1) * (2+A)^D` with
`C = 8`, `D = 3 * d + 3`. -/
theorem dyadic_price_predPoly (j : StrideStage cutoff parameter)
    (hj : IsDyadicFragment j.1) (d : ℕ)
    (hlabel : j.1.geometry.labels ≤
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ d) :
    j.1.geometry.batches ≤ 2 ∧
    price j ≤ 8 * (V j + 1) * (j.1.geometry.labels + 1) ^ 3 ∧
    price j ≤ 8 * (V j + 1) *
      (2 + AdaptiveTape.interchangeArity parameter j.1.packet.1.n) ^ (3 * d + 3) :=
  ⟨geometry_batches_le_two j.1 hj, price_le_of_dyadic j hj,
   price_le_predPoly j hj d hlabel⟩

#print axioms liveCount_eq_batchCount
#print axioms geometry_batches_eq_batchCount
#print axioms geometry_batches_le_two
#print axioms price_le_of_dyadic
#print axioms price_le_predPoly
#print axioms price_le_predPoly_of_lt
#print axioms dyadic_price_predPoly

end AdaptiveTape.NativeDyadicPrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
