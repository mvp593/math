/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDownstreamRect
import SpectralRepair
import Mathlib.Algebra.Field.Basic

/-!
# Rectangular predictor output as a `SpectralRepairInput`

`AdaptiveNativeDownstreamRect` proved that the rect predictor output
`rectFlatSourceReadback (rectStageSource i)` has uniform `Grid.S` shape
at the padded final bank (`rectFinalBank_gridShape`), but did not reuse
`SpectralRepairInput` (`SpectralRepair.lean`), for three stated reasons:
(i) no `SpectralSlot`/`SpectralRepair` oleans in the native-proof gate,
(ii) the exponential length identity of spectral repair does not
obviously match the rect length `prodPrefixes * (2^fragment * w)`, and
(iii) no aligned patch bank `(Bool × Grid.S)` list is produced by the
rect run.

This module closes all three honestly.  (i) `SpectralSwap`,
`SpectralSlot`, `SpectralRepair` are built into the root native-proof
gate (`build/adaptive-lean-4.34.1/native-proof/`) via
`.wide-stage-project/check-slot-clock.sh`; their closures are direct
(`ChartBatch` oleans already in the root proof cache, Mathlib).
(ii) The length identity is the factorization in
`rect_output_length_spectral`: with `count = 1`, slot width
`fragment`, `pre = gap = n - fragment`, and
`suffix = room P · room G · room B · w`, both sides have total
power-of-two exponent `2n` (splitting `2^n = 2^(n-fragment)·2^fragment`).
(iii) The patch bank is the exact zero bank `rectZeroPatches`
(mask `false`, zero word of the readback width); the resulting
predictor/correction hypotheses are named exactly in §4, not assumed.

## §1 Length factorization
## §2 Readback word width (trimmed list inherits final-tick width)
## §3 The `SpectralRepairInput` instance and repair execution
## §4 Precise residual mismatches (exact statements, not proved)
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.PackedSignedClock.Stream
open AdaptiveTape

noncomputable section

/-! ## §1. Length factorization -/

/-- The rect output length, in spectral five-factor form with
`count = 1`: `pre = n - fragment`, slot `width = fragment`,
`gap = n - fragment`, `suffix = roomP·roomG·roomB·w`.  Pure arithmetic
from `rectOutput_length_down` and the definition of `prodPrefixes`;
both sides have total power-of-two exponent `2n`. -/
theorem rect_output_length_spectral {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectFlatSourceReadback (rectStageSource i)).length
      = 2 ^ (i.packet.1.n - i.fragment)
        * 2 ^ (1 * i.fragment)
        * 2 ^ (i.packet.1.n - i.fragment)
        * 2 ^ (1 * i.fragment)
        * (room i.packet.1.P * room i.packet.1.G * room i.packet.1.B
            * i.packet.1.w) := by
  rw [rectOutput_length_down]
  have hsplit : (2 : ℕ) ^ i.packet.1.n
      = 2 ^ (i.packet.1.n - i.fragment) * 2 ^ i.fragment := by
    rw [← pow_add, Nat.sub_add_cancel i.fragmentFits]
  unfold RectStageInput.prodPrefixes
  conv_lhs => rw [hsplit]
  ring

/-- Positivity of the spectral suffix factor `roomP·roomG·roomB·w`:
each `room` is positive by admissibility (`wide`, `Strip.Dims`), and
`w` is positive by `wordPositive`. -/
theorem rect_spectral_suffix_pos {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    0 < room i.packet.1.P * room i.packet.1.G * room i.packet.1.B
      * i.packet.1.w := by
  have hP : 0 < room i.packet.1.P :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  have hG : 0 < room i.packet.1.G :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  have hB : 0 < room i.packet.1.B :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP hG) hB) i.wordPositive

/-! ## §2. Readback word width -/

/-- The padded compact readback is the flattened final tick bank in
`decode` order: cells are exactly the final live-cycle cells read at
`x.addr g`.  (From `rect_flat_serialize` applied to
`rectCycleState`/`rectCompactFinal`.) -/
theorem rectCompactReadback_eq_ofFn {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    rectCompactReadback (rectSourceCycle (rectStageSource i))
      = List.ofFn (fun k : Fin (rectStageSource i).g.cells =>
          (rectLiveCycle (rectStageSource i).g
            (rectControl (rectStageSource i).g (rectStageSource i).width
              (rectStageSource i).coeffWidth (rectStageSource i).a
              (rectStageSource i).c (rectStageSource i).q
              (rectStageSource i).L (rectStageSource i).V)
            (rectSourceBank (rectStageSource i))
            (rectStageSource i).g.shifts).read
            (rectStageSource i).g
            ((PackedSignedClock.Rect.decode (rectStageSource i).g k).addr
              (rectStageSource i).g)) := by
  have h1 : rectCompactReadback (rectSourceCycle (rectStageSource i))
      = (rectSerialize (rectStageSource i).g
          (fun x => ((rectLiveCycle (rectStageSource i).g
            (rectControl (rectStageSource i).g (rectStageSource i).width
              (rectStageSource i).coeffWidth (rectStageSource i).a
              (rectStageSource i).c (rectStageSource i).q
              (rectStageSource i).L (rectStageSource i).V)
            (rectSourceBank (rectStageSource i))
            (rectStageSource i).g.shifts).read (rectStageSource i).g (x.addr (rectStageSource i).g)))).flatten.flatten.flatten := rfl
  rw [h1, rect_flat_serialize]

/-- Copy of the private `cutUniform_shape` in
`AdaptiveNativeRectWeightedReadback` (same proof). -/
theorem cutUniform_shape_rect {A : Type} (xs : List A) (n w : ℕ)
    (h : xs.length = n * w) :
    let rows := cutUniform (tally n, tally w, xs)
    rows.length = n ∧ (∀ r ∈ rows, r.length = w) ∧ rows.flatten = xs := by
  induction n generalizing xs with
  | zero => simp [cutUniform, fill_eq, Piecework.segment, List.length_eq_zero_iff.mp (by simpa using h)]
  | succ n ih =>
    have rem : (xs.drop w).length = n * w := by simp [h, Nat.succ_mul]
    have take : (xs.take w).length = w := by simp [h, Nat.succ_mul]
    have sub := ih _ rem
    simp only [cutUniform, fill_eq, tally_length, List.replicate_succ,
      Piecework.segment, cutLists] at sub ⊢
    rcases sub with ⟨len, uniform, flat⟩
    simpa [take, len, flat, List.take_append_drop] using uniform

/-- The unpadded rect readback is a sublist (per-row `take`) of the
padded compact readback rows: every cell of
`rectFlatSourceReadback (rectStageSource i)` occurs in
`rectCompactReadback (rectSourceCycle (rectStageSource i))`.
Proved via the same `cutUniform_shape`/`trimFlat_exact` transport used
in `rectFlatSourceReadback_length`. -/
theorem rectReadback_mem_compact {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter)
    (x : Signed)
    (hx : x ∈ rectFlatSourceReadback (rectStageSource i)) :
    x ∈ rectCompactReadback (rectSourceCycle (rectStageSource i)) := by
  have hshape := cutUniform_shape_rect (rectCompactReadback (rectSourceCycle (rectStageSource i)))
    (rectStageSource i).g.prefixes (rectPaddedStripWidth (rectStageSource i).g) (by
      rw [rectCompactReadback_length]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc])
  obtain ⟨hlen, hwidth, hflat⟩ := hshape
  have htrim : rectFlatSourceReadback (rectStageSource i) =
      ((cutUniform (tally (rectStageSource i).g.prefixes,
        tally (rectPaddedStripWidth (rectStageSource i).g),
        rectCompactReadback (rectSourceCycle (rectStageSource i)))).map
        (List.take (rectLiveStripWidth (rectStageSource i).g))).flatten := by
    unfold rectFlatSourceReadback rectTrimHeader
    have h := trimFlat_exact
      (cutUniform (tally (rectStageSource i).g.prefixes,
        tally (rectPaddedStripWidth (rectStageSource i).g),
        rectCompactReadback (rectSourceCycle (rectStageSource i))))
      (rectStageSource i).g.prefixes (rectLiveStripWidth (rectStageSource i).g)
      (rectPaddedStripWidth (rectStageSource i).g) hlen hwidth
    rw [hflat] at h
    exact h
  rw [htrim] at hx
  obtain ⟨row, hrow, hxrow⟩ := List.mem_flatten.mp hx
  obtain ⟨rows, hrows, rfl⟩ := List.mem_map.mp hrow
  have hmem : x ∈ rows := List.mem_of_mem_take hxrow
  rw [← hflat]
  exact List.mem_flatten.mpr ⟨rows, hrows, hmem⟩

/-- Every cell of the trimmed rect readback has magnitude length
`(rectStageSource i).width.length`: it is a cell of the padded final
bank (`rectReadback_mem_compact`), hence of the final tick, hence
`rectLiveTick_width_down` + `rectControl_width_down` apply.
Viewed as `Grid.S` (`Signed = Bool × Word = Grid.S` definitionally). -/
theorem rectReadback_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter)
    (x : Signed)
    (hx : x ∈ rectFlatSourceReadback (rectStageSource i)) :
    (x : OAI.Computability.IntegerMultiplication.Grid.S).2.length = (rectStageSource i).width.length := by
  have hmem := rectReadback_mem_compact i x hx
  rw [rectCompactReadback_eq_ofFn] at hmem
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
  have h := rectFinalBank_gridShape i k
  obtain ⟨w, hw⟩ := h
  -- `rectFinalBank_gridShape`'s witness is `(rectStageSource i).width.length`
  -- by its proof; recompute it at the decoded coordinate via the tick width.
  have hpos : 0 < (rectStageSource i).g.shifts :=
    Nat.pos_of_ne_zero (rectStageSource i).shiftsPositive
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  have hcell : (((rectLiveCycle (rectStageSource i).g
      (rectControl (rectStageSource i).g (rectStageSource i).width
        (rectStageSource i).coeffWidth (rectStageSource i).a
        (rectStageSource i).c (rectStageSource i).q (rectStageSource i).L
        (rectStageSource i).V) (rectSourceBank (rectStageSource i)) (m + 1)).read
      (rectStageSource i).g k) :
      OAI.Computability.IntegerMultiplication.Grid.S).2.length
      = (rectStageSource i).width.length := by
    rw [rectLiveCycle, rectLiveTick_width_down]
    exact (rectControl_width_down (rectStageSource i).g (rectStageSource i).width
      (rectStageSource i).coeffWidth (rectStageSource i).a
      (rectStageSource i).c (rectStageSource i).q (rectStageSource i).L
      (rectStageSource i).V
      (PackedSignedClock.Rect.decode (rectStageSource i).g k)).symm ▸ rfl
  have hm' : m + 1 = (rectStageSource i).g.shifts := by
    rw [Nat.succ_eq_add_one] at hm
    exact hm.symm
  rw [hm'] at hcell
  have haddr : (PackedSignedClock.Rect.decode (rectStageSource i).g k).addr
        (rectStageSource i).g = k := PackedSignedClock.Rect.addr_decode _ _
  rw [haddr]
  exact hcell

/-- The rect readback, as a `List Grid.S`, has the uniform-width shape
field of `SpectralRepairInput`. -/
theorem rectReadback_gridShape {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ x ∈ rectFlatSourceReadback (rectStageSource i),
      (x : OAI.Computability.IntegerMultiplication.Grid.S).2.length = (rectStageSource i).width.length :=
  fun x hx => rectReadback_width i x hx

/-! ## §3. The `SpectralRepairInput` instance and repair execution -/

/-- The spectral dimensions of a rect stage input (for `0 < fragment`):
`pre = n - fragment`, slot `width = fragment`, `gap = n - fragment`,
`suffix = roomP·roomG·roomB·w`, `count = 1`. -/
def rectSpectralDims {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    CompactBlockDimensions where
  pre := i.packet.1.n - i.fragment
  width := i.fragment
  gap := i.packet.1.n - i.fragment
  suffix := room i.packet.1.P * room i.packet.1.G * room i.packet.1.B
    * i.packet.1.w
  count := 1

/-- The zero patch bank: aligned with the rect readback, uniformly of
the same word width, every mask bit `false`.  `assembleSpectrumRepair`
of `(bank, zeroPatches)` is the bank merged with zero corrections
(width `+1` per `assembleSpectrumRepair_shape`). -/
def rectZeroPatches {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    List (Bool × Grid.S) :=
  (rectFlatSourceReadback (rectStageSource i)).map
    fun x => (false, (false, List.replicate (rectStageSource i).width.length false))

/-- The rect final bank (with zero patches) is a `SpectralRepairInput`
when `0 < fragment` (slot width positive).  Length by
`rect_output_length_spectral`; uniform width by `rectReadback_width`
and the replicate length for patches. -/
def rectSpectralRepairInput {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    SpectralRepairInput :=
  ⟨(rectSpectralDims i, rectFlatSourceReadback (rectStageSource i),
      rectZeroPatches i),
    hfrag, rect_spectral_suffix_pos i, by simp [rectZeroPatches],
    ⟨(rectStageSource i).width.length, rectReadback_gridShape i,
      fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        simp [rectZeroPatches]⟩,
    rect_output_length_spectral i⟩

/-- Running the generated repair (`streamingSpectralRepair_stage`'s
output function) on the rect bank: the inverse signed-spectrum stages
over the reversed one-block schedule applied to the zero-corrected
merged bank.  Exact readback/delivery shape: length preserved,
uniform width grows by the merged-bank `+1` and one bit per stage. -/
theorem rectRepair_output_shape {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    let p := rectSpectralRepairInput i hfrag
    let ds := slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count
    let out := runStages (signedSpectrumStage true) ds.reverse
      (assembleSpectrumRepair p.val.2)
    out.length = (rectFlatSourceReadback (rectStageSource i)).length ∧
      ∀ x ∈ out, x.2.length = (rectStageSource i).width.length + 1 + ds.length := by
  intro p ds out
  obtain ⟨hw, hs, align, ⟨w, hbase, hpatch⟩, hshape⟩ := p.property
  obtain ⟨hlen, hunif⟩ := assembleSpectrumRepair_shape p.val.2.1 p.val.2.2 w align hbase hpatch
  have hlen' : (assembleSpectrumRepair p.val.2).length = p.val.2.1.length := hlen
  have hvalid_rev : ∀ d ∈ ds.reverse, directSlotStageValid d (assembleSpectrumRepair p.val.2) :=
    fun d hd => (slotBlockSchedule_valid (assembleSpectrumRepair p.val.2)
      p.val.1.pre p.val.1.width p.val.1.gap p.val.1.suffix p.val.1.count
      hw hs (hlen'.trans hshape) d (List.mem_reverse.mp hd)).1
  obtain ⟨hlen2, hunif2⟩ := signedSpectrumStages_shape true ds.reverse
    (assembleSpectrumRepair p.val.2) (w + 1) hunif hvalid_rev
  have hw_eq : w = (rectStageSource i).width.length := by
    -- the base bank of `p` is the rect readback, of uniform width `width.length`
    have hne : (rectFlatSourceReadback (rectStageSource i)).length ≠ 0 := by
      rw [rectOutput_length_down]
      exact Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.lt_trans (by norm_num) (RectStageInput.prodPrefixes_gt_one i)))
        (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.pos_iff_ne_zero.mp i.wordPositive))
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
    have h1 := hbase y hy
    have h2 := rectReadback_gridShape i y hy
    omega
  refine ⟨hlen2.trans hlen', ?_⟩
  intro x hx
  have hx2 := hunif2 x hx
  rw [List.length_reverse, hw_eq] at hx2
  exact hx2

/-- Exact delivery of the repair: with `xs` the forward spectrum of
the dim-matched bank and the rect bank as predictor with zero
corrections, `generatedSpectrumRepair_decode` gives the swapped
decode.  Stated at the rect instance: the hypotheses are exactly the
predictor/correction obligations of §4 (good indices: prediction
equals swap sign product; bad indices: zero patch forces
`correction = 0`, i.e. prediction already correct there too). -/
theorem rectRepair_decode {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) (xs : List Grid.S) (den repairedDen : K)
    (len : (rectSpectralRepairInput i hfrag).val.2.1.length = xs.length)
    (prediction correction : ℕ → K) (bad : ℕ → Prop) [DecidablePred bad]
    (hgood : ∀ idx, ¬bad idx →
      prediction idx = swapSignProduct
        ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
          (rectSpectralDims i).gap (rectSpectralDims i).suffix
          (rectSpectralDims i).count).reverse.map
          (fun z => directSlotRoute z xs.length)) idx)
    (hfix : ∀ idx, bad idx →
      correction idx = (swapSignProduct
        ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
          (rectSpectralDims i).gap (rectSpectralDims i).suffix
          (rectSpectralDims i).count).reverse.map
          (fun z => directSlotRoute z xs.length)) idx - prediction idx) *
        decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx)
    (hpred : ∀ idx, decodeSignedSpectrum
        (rectSpectralRepairInput i hfrag).val.2.1 repairedDen idx
        = prediction idx * decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx)
    (hmask : ∀ idx,
      ((rectSpectralRepairInput i hfrag).val.2.2[idx]?.map
        (fun q => bif q.1 then (Grid.whole q.2 : K) / repairedDen else 0)).getD 0
        = if bad idx then correction idx else 0) :
    decodeSignedSpectrum
      (runStages (signedSpectrumStage true)
        (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
          (rectSpectralDims i).gap (rectSpectralDims i).suffix
          (rectSpectralDims i).count).reverse
        (assembleSpectrumRepair (rectSpectralRepairInput i hfrag).val.2))
      (2 ^ (rectSpectralDims i).count * repairedDen)
      = applySwapList
        ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
          (rectSpectralDims i).gap (rectSpectralDims i).suffix
          (rectSpectralDims i).count).reverse.map
          (fun z => directSlotRoute z xs.length))
        (decodeSignedSpectrum xs den) := by
  show decodeSignedSpectrum
      (runStages (signedSpectrumStage true)
        (slotBlockSchedule (rectSpectralRepairInput i hfrag).val.1.pre
          (rectSpectralRepairInput i hfrag).val.1.width
          (rectSpectralRepairInput i hfrag).val.1.gap
          (rectSpectralRepairInput i hfrag).val.1.suffix
          (rectSpectralRepairInput i hfrag).val.1.count).reverse
        (assembleSpectrumRepair (rectSpectralRepairInput i hfrag).val.2))
      (2 ^ (rectSpectralRepairInput i hfrag).val.1.count * repairedDen)
      = applySwapList
        ((slotBlockSchedule (rectSpectralRepairInput i hfrag).val.1.pre
          (rectSpectralRepairInput i hfrag).val.1.width
          (rectSpectralRepairInput i hfrag).val.1.gap
          (rectSpectralRepairInput i hfrag).val.1.suffix
          (rectSpectralRepairInput i hfrag).val.1.count).reverse.map
          (fun z => directSlotRoute z xs.length))
        (decodeSignedSpectrum xs den)
  exact generatedSpectrumRepair_decode two (rectSpectralRepairInput i hfrag) xs den repairedDen
    len prediction correction bad hgood hfix hpred hmask

/-- The zero patch bank forces its mask hypothesis to the zero
correction at every index: `hmask` above is satisfiable only where
the correction vanishes on `bad` indices.  This is the exact
predicted-bank obligation for the rect delivery. -/
theorem rectZeroPatch_mask {K : Type*} [Field K] (repairedDen : K)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) (idx : ℕ) :
    ((rectZeroPatches i)[idx]?.map
      (fun q => bif q.1 then (Grid.whole q.2 : K) / repairedDen else 0)).getD 0 = 0 := by
  by_cases hidx : idx < (rectZeroPatches i).length
  · have hget : (rectZeroPatches i)[idx]? =
        some ((rectFlatSourceReadback (rectStageSource i))[idx]'(by
          simpa [rectZeroPatches] using hidx) |> fun x => (false,
            (false, List.replicate (rectStageSource i).width.length false))) := by
      rw [List.getElem?_eq_getElem hidx]
      simp [rectZeroPatches]
    rw [hget]
    simp
  · rw [List.getElem?_eq_none_iff.mpr (Nat.not_lt.mp hidx)]
    simp

/-! ## §4. Precise residual mismatches (named, not proved) -/

/-- **Residual 1 (fragment = 0).**  When `fragment = 0` the slot width
above is `0`, excluded by `SpectralRepairInput` (`0 < p.1.width`).
The rect length is then `prodPrefixes * w` with
`prodPrefixes = roomP·2^n·roomG·2^n·roomB`; no five-factor spectral
reading with `count ≥ 1`, `0 < width` and the *same* `suffix` exists:
the two `2^n` factors force `count·width ≥ n` in each slot exponent
pair, so `2^(count·width)² ∣ length / suffix'`… stated here as the
exact remaining interface. -/
def RectFragmentZeroInterface {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    Prop :=
  i.fragment = 0 →
  ∃ d : CompactBlockDimensions, 0 < d.width ∧ 0 < d.suffix ∧
    (rectFlatSourceReadback (rectStageSource i)).length
      = 2 ^ d.pre * 2 ^ (d.count * d.width) * 2 ^ d.gap *
        2 ^ (d.count * d.width) * d.suffix ∧
    ∀ x ∈ rectFlatSourceReadback (rectStageSource i),
      (x : Grid.S).2.length = (rectStageSource i).width.length

/-- **Residual 2 (predictor/correction).**  The hypotheses of
`rectRepair_decode` at the rect instance: for the forward spectrum
`xs` of the one-block schedule, the rect bank decodes to
`prediction · spectrum` everywhere, `prediction` equals the swap
sign product off `bad`, and the zero patch bank (mask identically 0)
forces `correction idx = 0` on `bad`, i.e. prediction correct there
too.  Discharging these is the destination/pivot obligation; the
rect weighted readback (`rectStageSource_readback_exact_production`)
is the candidate source for `hpred`. -/
def RectRepairPredictorInterface {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) : Prop :=
  ∀ {K : Type*} [Field K] (xs : List Grid.S) (den repairedDen : K),
    (rectSpectralRepairInput i hfrag).val.2.1.length = xs.length →
    ∃ prediction correction : ℕ → K, ∃ bad : ℕ → Prop, ∃ _ : DecidablePred bad,
      (∀ idx, ¬bad idx → prediction idx = swapSignProduct
        ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
          (rectSpectralDims i).gap (rectSpectralDims i).suffix
          (rectSpectralDims i).count).reverse.map
          (fun z => directSlotRoute z xs.length)) idx) ∧
      (∀ idx, bad idx →
        correction idx = (swapSignProduct
          ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count).reverse.map
            (fun z => directSlotRoute z xs.length)) idx - prediction idx) *
          decodeSignedSpectrum (runStages (signedSpectrumStage false)
            (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count) xs) den idx) ∧
      (∀ idx, decodeSignedSpectrum
          (rectSpectralRepairInput i hfrag).val.2.1 repairedDen idx
          = prediction idx * decodeSignedSpectrum (runStages (signedSpectrumStage false)
            (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count) xs) den idx) ∧
      (∀ idx, ((rectSpectralRepairInput i hfrag).val.2.2[idx]?.map
          (fun q => bif q.1 then (Grid.whole q.2 : K) / repairedDen else 0)).getD 0
          = if bad idx then correction idx else 0)

/-- **Residual 3 (FrameStage lift).**  `streamingSpectralRepair_stage`
(`AdaptiveInterchangeStreamingPredictor`) wraps `repair_task` in
`FrameStage.ofBoundedTask`; its closure
(`AdaptiveInterchangeFrameExec → AdaptiveInterchangeWorkDraft`) is
the PNT-blocked one (no
`PrimeNumberTheoremAnd.Erdos970.MertensClassical` in the gate).  The
tape output function of that stage at the rect instance is exactly
`rectRepair_output_shape`'s `out`; the `FrameStage` packaging
(calls/work/cells/stack) is the remaining obligation once the
`FrameExec` closure builds. -/
def RectStreamingStageInterface {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) : Prop :=
  ∃ (stage : ∀ p : SpectralRepairInput, List Grid.S),
    ∀ p, stage p = runStages (signedSpectrumStage true)
      (slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap
        p.val.1.suffix p.val.1.count).reverse
      (assembleSpectrumRepair p.val.2)

#print axioms rect_output_length_spectral
#print axioms rect_spectral_suffix_pos
#print axioms rectCompactReadback_eq_ofFn
#print axioms rectReadback_mem_compact
#print axioms rectReadback_width
#print axioms rectSpectralRepairInput
#print axioms rectRepair_output_shape
#print axioms rectRepair_decode

end

end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
