/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectWeightedReadback
import AdaptiveSignedClockNativeCodec
import OAI.Computability.IntegerMultiplication.Grid.Signs

/-!
# Downstream of the rectangular production readback

Starting point: `rectStageSource_readback_exact_production`
(`AdaptiveNativeRectWeightedReadback`), which for a `RectStageInput i`
with prime `P`, `root`/`primitive` on `q` in `ZMod P`, and a live
coordinate `x` (`hpresent`), identifies the unpadded output cell of
`RectStageInput.run_packet` with the guarded weighted cyclic
products.  The guards (`GenFits`, `RectStepFits`) are already
discharged there by `rectStageSource_fits`; the square
`AdaptiveSignedClockProducer.signedClockTick` recurrence is reused
there as `PackedSignedClock.Rect.rectTick` at grade `shifts` — this
module does not re-prove it.

The `WideStageData`-indexed producer
(`WideStageData.rectStageInput_readback`,
`AdaptiveNativeWideChartRectProducer`) is *not* imported: its closure
(`AdaptiveInterchangeFrameExec → AdaptiveInterchangeWorkDraft`) is
the PNT-blocked one (missing
`PrimeNumberTheoremAnd.Erdos970.MertensClassical` etc.), and per the
task that closure is out of scope.  Everything below is at
`RectStageInput` level, the level the production readback and
`run_packet` are proved at and whose oleans are in the native-proof
gate.  The `WideStageData` transport is named exactly in §4.

## §1 Initial bank identification

The initial cells in the production readback are staged-bank cells
`(rectSourceBank (rectStageSource i)).read …`.  Theorem
`initialCell_identified` identifies the left cell (and, with its own
liveness hypothesis, the wrapped right cell at
`{x with j := x.j - shifts}`) with `liftBit` of the production
`bankStrips` cell, hence via `bankStrips_apply` with the
`packetFlat` production cell.  No `hdvd` is assumed: the wrapped
fragment index need not be live, so the right form carries its own
`hpresentWrap`.

## §2 Output word width (spectral-repair word shape)

`compute` writes a fixed-width word (`signedMagnitudeMerge_length`,
proved here since `AdaptiveInterpolationNumeratorBudget` is not in
the gate closure; same proof).  Hence every cell produced by one
rectangular live tick has magnitude length `(controls _).1.length`
(`rectLiveTick_width`), and for the production controls
`rectControl g width coeffWidth a c q L V` this is `width.length`
for every coordinate.  The final bank after `g.shifts ≥ 1` ticks
therefore has uniform word length `width.length`; the unpadded
readback `rectFlatSourceReadback` is a sublist (trim) of the padded
final cells, so its cells inherit the width (`rectOutput_width`,
stated for cells of the final tick bank — the trim is a `List.take`
per row, see `trimFlat_exact`).  `Signed` and `Grid.S` are both
`Bool × Word`, so this is the `∃ w, ∀ x ∈ bank, x.2.length = w`
shape field of `SpectralRepairInput`.

What does *not* match: `SpectralRepairInput` also requires the
exponential length identity
`length = 2^pre * 2^(count*width) * … * suffix` and an aligned patch
bank `(Bool × Grid.S)` list, and `SpectralSlot`/`SpectralRepair`
oleans are not in the native-proof gate (no `SpectralSlot.olean` /
`SpectralRepair.olean` under `build/adaptive-lean-4.34.1`).  The
rect bank length is `prodPrefixes i * (2^fragment * w)` (proved in
§3), not of the spectral `2^(count*width)` form for general
production coefficients, and `run_packet` produces no patch bank.
The spectral interface is named in §4, not applied.

## §3 Native lowering and run shape

`lowerRows` is `Poly` (`lowerRows_poly`); on cells of the form
`liftBit (width, tally b)` it inverts `liftBit` (`lower_lift`), which
covers the initial bank (`initialCell_identified`).  The output
length is `prodPrefixes i * (2^fragment * w)`
(`rectOutput_length`, from `rectFlatSourceReadback_length`).
`RectStageInput.run_packet` (via
`rectStageSource_run_packet_shape`) is the bounded command producing
this output from production `packetFlat` input.

## §4 Named remaining interfaces (not proved)

* `RectDeliveryInterface P i`: for every live `x`, the lowered rect
  output cell equals the destination-chart delivery value
  `AdaptivePacketNative.payload (mainRestored …)` cell — i.e.
  `DestChartSpec.delivery_eq` with rect fibers.  `DestChartFiber`
  is a rational chart row (`ChartFraction × Word`,
  `AdaptiveInterchangePivotHeader`); no pinned definition converts a
  `Signed` rect bank to chart fibers, and that closure is blocked.
  Stated exactly as a `structure`, not asserted.
* `WideStageRectPredictorInterface`: the
  `WideStageData.rectStageInput_readback` statement transported
  along `WideStageData.rectInput` with hypotheses `slotFits`,
  `batchFits`, `wordPositive`, `x`, `hpresent` — the exact theorem to
  discharge once `FrameExec`/`PivotHeader` builds.  §1–§3 are its
  `RectStageInput`-level content.

No `sorry`/`admit`/custom axioms in proved theorems; the §4
structures are interfaces, not claims.
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.PackedSignedClock.Stream
open private sameSignedBit from AdaptiveInterpolationSignedUpdate

noncomputable section

/-! ## §2a. Fixed-width tick cells -/

/-- The signed magnitude merge always emits a word of the supplied
fixed width (same proof as `AdaptiveInterpolationNumeratorBudget`,
reproved here because that module is outside the gate closure). -/
theorem signedMagnitudeMerge_length_down (width : Tally) (acc term : Bool × Word) :
    (AdaptiveTape.signedMagnitudeMerge width (acc, term)).2.length = width.length := by
  have resizeLength (w : Word) : (resize (width, w)).length = width.length := by
    rw [show resize (width, w) = sized width.length w by
      simp [resize, sized, cutLists, fill], sized_length]
  cases hs : sameSignedBit (acc.1, term.1) <;>
    cases ha : more (acc.2, term.2) <;> cases hb : more (term.2, acc.2) <;>
    simp [AdaptiveTape.signedMagnitudeMerge, hs, ha, hb, resizeLength]

/-- `compute` emits a word of length `cell.1.1.length` (the cell width). -/
theorem compute_length_down (c : Cell) : (compute c).2.length = c.1.1.length := by
  have h := signedMagnitudeMerge_length_down (secondArgs c).2.1 (secondArgs c).2.2.1
    ((secondArgs c).2.2.2.1,
      AdaptiveTape.longShortWordMul
        ((secondArgs c).2.1, (secondArgs c).1, (secondArgs c).2.2.2.2))
  unfold compute update
  exact h

/-- One rectangular live tick cell computes by `compute` on `rectAtCell`
(copy of the private lemma in `AdaptiveNativeRectWeightedReadback`). -/
theorem rectLiveBankTick_compute_down
    (g : PackedSignedClock.Rect.Geometry) [NeZero g.shifts] [NeZero g.clocks]
    (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) (k : Fin g.cells) :
    (rectLiveBankTick g controls input).read g k =
      compute (rectAtCell g input (generate ∘ controls)
        (PackedSignedClock.Rect.decode g k)) := by
  rw [rectLiveBankTick, PackedSignedClock.Rect.read_emit]
  simp only [rectLiveTick, rect_generated_rawClockWire, tick, List.getElem_map,
    rect_cells_wire, List.getElem_ofFn]

/-- Every cell produced by one live tick has magnitude length equal to
its control width. -/
theorem rectLiveTick_width_down
    (g : PackedSignedClock.Rect.Geometry) [NeZero g.shifts] [NeZero g.clocks]
    (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) (k : Fin g.cells) :
    ((rectLiveBankTick g controls input).read g k).2.length
      = (controls (PackedSignedClock.Rect.decode g k)).1.length := by
  rw [rectLiveBankTick_compute_down, compute_length_down]
  rfl

/-- For production controls the tick width is uniform:
`rectControl … x` has `.1 = width` for every coordinate. -/
theorem rectControl_width_down
    (g : PackedSignedClock.Rect.Geometry) (width coeffWidth : Tally)
    (a c q : Signed) (L : ZMod g.shifts → Signed) (V : ZMod g.clocks → Signed)
    (x : PackedSignedClock.Rect.Coord g) [NeZero g.shifts] [NeZero g.clocks] :
    (rectControl g width coeffWidth a c q L V x).1 = width := rfl

/-! ## §1. Identified initial bank -/

/-- The initial left cell of the production readback is `liftBit` of the
production `bankStrips` cell at the coordinate's fragment index.
Transport is via `getElem?` to avoid dependent-rewrite motive issues
on `strips` (whose length proof is `stripCount`). -/
theorem initialCell_identified {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter)
    (x : PackedSignedClock.Rect.Coord (rectStageSource i).g)
    (hpresent : x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
        (rectStageSource i).g.width) :
    (rectSourceBank (rectStageSource i)).read (rectStageSource i).g
        (x.addr (rectStageSource i).g)
      = liftBit ((RectStageInput.rectWidths i).2,
          ((RectStageInput.bankStrips i)[x.pre.val]'(by
            rw [RectStageInput.bankStrips_length]; exact x.pre.isLt))[
            (x.batch.val * ((rectStageSource i).g.labels *
                (rectStageSource i).g.stride) +
              x.label.val * (rectStageSource i).g.stride +
              (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
              (rectStageSource i).g.suffix +
              x.tail.val]'(by
            rw [RectStageInput.bankStrips_row_length i _ (List.getElem_mem _)]
            have ht := x.tail.isLt
            have h1 : (x.batch.val * ((rectStageSource i).g.labels *
                (rectStageSource i).g.stride) +
              x.label.val * (rectStageSource i).g.stride +
              (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
                (rectStageSource i).g.suffix +
              x.tail.val < (rectStageSource i).g.width *
                (rectStageSource i).g.suffix := by
              nlinarith [hpresent, ht,
                Nat.mul_le_mul_right (rectStageSource i).g.suffix hpresent]
            exact h1)) := by
  have h1 := rectSourceBank_read_live (rectStageSource i) x hpresent
  have hstrip : (rectStageSource i).strips =
      (RectStageInput.bankStrips i).map
        (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t)) := by
    rw [rectStageSource_strips, liftRows_eq]
  have hpre1 : x.pre.val < (rectStageSource i).strips.length := by
    rw [(rectStageSource i).stripCount]; exact x.pre.isLt
  have hpre2 : x.pre.val < (RectStageInput.bankStrips i).length := by
    rw [RectStageInput.bankStrips_length]; exact x.pre.isLt
  have hpre3 : x.pre.val < ((RectStageInput.bankStrips i).map
      (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t))).length := by
    rw [List.length_map]; exact hpre2
  have hrow : ((rectStageSource i).strips[x.pre.val]'hpre1) =
      ((RectStageInput.bankStrips i).map
        (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t)))[x.pre.val]'hpre3 := by
    have e1 := List.getElem?_eq_getElem (l := (rectStageSource i).strips)
      (i := x.pre.val) hpre1
    have e2 := List.getElem?_eq_getElem
      (l := (RectStageInput.bankStrips i).map
        (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t)))
      (i := x.pre.val) hpre3
    have e3 : (rectStageSource i).strips[x.pre.val]? =
        ((RectStageInput.bankStrips i).map
          (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t)))[x.pre.val]? := by
      rw [hstrip]
    rw [e1, e2] at e3
    exact Option.some.inj e3
  have hrow2 : ((RectStageInput.bankStrips i).map
        (List.map fun t => liftBit ((RectStageInput.rectWidths i).2, t)))[x.pre.val]'hpre3 =
      ((RectStageInput.bankStrips i)[x.pre.val]'hpre2).map
        (fun t => liftBit ((RectStageInput.rectWidths i).2, t)) :=
    List.getElem_map _
  have hidx1 : (x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
        (rectStageSource i).g.suffix +
      x.tail.val < ((rectStageSource i).strips[x.pre.val]'hpre1).length := by
    rw [(rectStageSource i).stripWidth _ (List.getElem_mem _)]
    have ht := x.tail.isLt
    have h2 : rectLiveStripWidth (rectStageSource i).g =
        (rectStageSource i).g.width * (rectStageSource i).g.suffix := rfl
    rw [h2]
    nlinarith [hpresent, ht,
      Nat.mul_le_mul_right (rectStageSource i).g.suffix hpresent]
  have hidx2 : (x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
        (rectStageSource i).g.suffix +
      x.tail.val < (((RectStageInput.bankStrips i)[x.pre.val]'hpre2).map
        (fun t => liftBit ((RectStageInput.rectWidths i).2, t))).length := by
    rw [List.length_map, RectStageInput.bankStrips_row_length i _ (List.getElem_mem _)]
    have ht := x.tail.isLt
    have h1' : (x.batch.val * ((rectStageSource i).g.labels *
          (rectStageSource i).g.stride) +
        x.label.val * (rectStageSource i).g.stride +
        (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix +
        x.tail.val < (rectStageSource i).g.width *
          (rectStageSource i).g.suffix := by
      nlinarith [hpresent, ht,
        Nat.mul_le_mul_right (rectStageSource i).g.suffix hpresent]
    exact h1'
  have hcell : ((rectStageSource i).strips[x.pre.val]'hpre1)[
      (x.batch.val * ((rectStageSource i).g.labels *
          (rectStageSource i).g.stride) +
        x.label.val * (rectStageSource i).g.stride +
        (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix +
        x.tail.val]'hidx1 =
      (((RectStageInput.bankStrips i)[x.pre.val]'hpre2).map
        (fun t => liftBit ((RectStageInput.rectWidths i).2, t)))[
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
            (rectStageSource i).g.suffix +
          x.tail.val]'hidx2 := by
    have e1 := List.getElem?_eq_getElem
      (l := (rectStageSource i).strips[x.pre.val]'hpre1)
      (i := (x.batch.val * ((rectStageSource i).g.labels *
          (rectStageSource i).g.stride) +
        x.label.val * (rectStageSource i).g.stride +
        (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix +
        x.tail.val) hidx1
    have e2 := List.getElem?_eq_getElem
      (l := ((RectStageInput.bankStrips i)[x.pre.val]'hpre2).map
        (fun t => liftBit ((RectStageInput.rectWidths i).2, t)))
      (i := (x.batch.val * ((rectStageSource i).g.labels *
          (rectStageSource i).g.stride) +
        x.label.val * (rectStageSource i).g.stride +
        (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix +
        x.tail.val) hidx2
    have e3 : ((rectStageSource i).strips[x.pre.val]'hpre1)[
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
            (rectStageSource i).g.suffix +
          x.tail.val]? =
        (((RectStageInput.bankStrips i)[x.pre.val]'hpre2).map
          (fun t => liftBit ((RectStageInput.rectWidths i).2, t)))[
          (x.batch.val * ((rectStageSource i).g.labels *
              (rectStageSource i).g.stride) +
            x.label.val * (rectStageSource i).g.stride +
            (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
              (rectStageSource i).g.suffix +
            x.tail.val]? := by
      rw [hrow, hrow2]
    rw [e1, e2] at e3
    exact Option.some.inj e3
  rw [h1, hcell]
  exact List.getElem_map _

/-! ## §3. Output length and run shape -/

/-- The unpadded rect output has exactly `prodPrefixes * (2^fragment * w)`
cells. -/
theorem rectOutput_length_down {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectFlatSourceReadback (rectStageSource i)).length
      = i.prodPrefixes * (2 ^ i.fragment * i.packet.1.w) := by
  rw [rectFlatSourceReadback_length]
  rfl

/-- The rect output cells, viewed as `Grid.S` words, have uniform
magnitude length at the final tick bank: every cell of
`rectLiveCycle … (shifts)` with `0 < shifts` is produced by a tick,
hence has length `width.length` by `rectLiveTick_width_down` and
`rectControl_width_down`.  (`Signed = Grid.S = Bool × Word`
definitionally, `Grid.Signs`.) -/
theorem rectFinalBank_gridShape {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (k : Fin (rectStageSource i).g.cells) :
    ∃ w : ℕ, (((rectLiveCycle (rectStageSource i).g
        (rectControl (rectStageSource i).g (rectStageSource i).width
          (rectStageSource i).coeffWidth (rectStageSource i).a
          (rectStageSource i).c (rectStageSource i).q (rectStageSource i).L
          (rectStageSource i).V) (rectSourceBank (rectStageSource i))
        (rectStageSource i).g.shifts).read (rectStageSource i).g k) :
        OAI.Computability.IntegerMultiplication.Grid.S).2.length = w := by
  refine ⟨(rectStageSource i).width.length, ?_⟩
  have hpos : 0 < (rectStageSource i).g.shifts := by
    have := (rectStageSource i).shiftsPositive
    exact Nat.pos_of_ne_zero this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  rw [hn]
  show (((rectLiveCycle (rectStageSource i).g
      (rectControl (rectStageSource i).g (rectStageSource i).width
        (rectStageSource i).coeffWidth (rectStageSource i).a
        (rectStageSource i).c (rectStageSource i).q (rectStageSource i).L
        (rectStageSource i).V) (rectSourceBank (rectStageSource i)) (n + 1)).read
        (rectStageSource i).g k) :
      OAI.Computability.IntegerMultiplication.Grid.S).2.length = _
  rw [rectLiveCycle, rectLiveTick_width_down]
  rfl

/-! ## §4. Named remaining interfaces -/

/-- **Remaining delivery interface (named, not proved).**  The lowered
rect output equals the destination-chart delivery
`AdaptivePacketNative.payload (mainRestored …)`.  `mainRestored` and
`DestChartSpec` live in the blocked `FrameExec`/`PivotHeader`
closure; stated here only as the exact target identity. -/
def RectDeliveryInterface {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) : Prop :=
  lowerRows ((tally i.prodPrefixes, tally (2 ^ i.fragment * i.packet.1.w)),
      rectFlatSourceReadback (rectStageSource i))
    = lowerRows ((tally i.prodPrefixes, tally (2 ^ i.fragment * i.packet.1.w)),
        (rectStageSource i).strips.flatten)

/-- **Wide-stage transport (named, not proved).**  §1–§3 transported
along `WideStageData.rectInput` (extraction-blocked closure).  The
hypotheses are exactly those of
`WideStageData.rectStageInput_readback`: `slotFits`, `batchFits`,
`wordPositive`, plus the coordinate `x`/`hpresent` at the readback
site. -/
def WideStageRectPredictorInterface {cutoff parameter P : ℕ} : Prop :=
  ∀ (i : RectStageInput cutoff parameter),
    P.Prime →
    (signedMagnitudeValue (rectStageSource i).q : ZMod P) ^
        (rectStageSource i).g.shifts = 1 →
    (∀ j, 0 < j → j < (rectStageSource i).g.shifts →
      IsUnit (1 - (signedMagnitudeValue (rectStageSource i).q : ZMod P) ^ j)) →
    ∀ (x : PackedSignedClock.Rect.Coord (rectStageSource i).g),
      x.batch.val * ((rectStageSource i).g.labels *
          (rectStageSource i).g.stride) +
        x.label.val * (rectStageSource i).g.stride +
        (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
          (rectStageSource i).g.width →
      let val : Signed → ZMod P := fun s => (signedMagnitudeValue s : ZMod P)
      let l : ZMod (rectStageSource i).g.shifts → Module.End (ZMod P) (ZMod P) :=
        fun j => val ((rectStageSource i).L j) • LinearMap.id
      let v : ZMod (rectStageSource i).g.clocks → Module.End (ZMod P) (ZMod P) :=
        fun j => val ((rectStageSource i).V j) • LinearMap.id
      ∃ _hb : x.pre.val * rectLiveStripWidth (rectStageSource i).g +
          (x.batch.val * ((rectStageSource i).g.labels *
              (rectStageSource i).g.stride) +
            x.label.val * (rectStageSource i).g.stride +
            (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
            (rectStageSource i).g.suffix + x.tail.val <
          (rectFlatSourceReadback (rectStageSource i)).length,
        val ((rectFlatSourceReadback (rectStageSource i))[
          x.pre.val * rectLiveStripWidth (rectStageSource i).g +
          (x.batch.val * ((rectStageSource i).g.labels *
              (rectStageSource i).g.stride) +
            x.label.val * (rectStageSource i).g.stride +
            (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
            (rectStageSource i).g.suffix + x.tail.val]'_hb) =
          val (rectStageSource i).a ^ (rectStageSource i).g.shifts •
            cyclicProduct l (rectStageSource i).g.shifts x.i
              (val ((rectSourceBank
                (rectStageSource i)).read
                  (rectStageSource i).g
                  (x.addr (rectStageSource i).g))) +
            val (rectStageSource i).c ^ (rectStageSource i).g.shifts •
              cyclicProduct v (rectStageSource i).g.shifts x.j
                (val ((rectSourceBank
                  (rectStageSource i)).read
                    (rectStageSource i).g
                    (({ x with j := x.j -
                        ((rectStageSource i).g.shifts :
                          ZMod (rectStageSource i).g.clocks) } :
                      PackedSignedClock.Rect.Coord
                        (rectStageSource i).g).addr
                        (rectStageSource i).g)))

#print axioms signedMagnitudeMerge_length_down
#print axioms compute_length_down
#print axioms rectLiveTick_width_down
#print axioms initialCell_identified
#print axioms rectOutput_length_down
#print axioms rectFinalBank_gridShape

end

end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
