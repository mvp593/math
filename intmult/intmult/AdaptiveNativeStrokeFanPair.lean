/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMarkWire
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokeEarly

/-! # Priced gate-code pair for the two actual early fans of `±uA b`

Per chapters 03-04 of `intmult-handoff/completion-proof`
(native predictor / frame rates), `StrokeScript.early` opens and closes
with the two actual fans of `StrokeEarly.early`:
`fan (axes p k) (anchor b) (-(uA b))` and
`fan (axes p k) (anchor b) (uA b)`, where `b : Pin r` is the pivot pin,
`anchor b = b.z`, `uA b = mark b.ref.lab - spike (anchor b)`, and `axes`
is the full axis list in `axisIndex` order.

This file combines, for arbitrary varying `p k n m` (nothing hardcoded),
the scalar mark wire `StrokeMarkWireSlim41.markWire`
(`markWire_tally`: on `tally n`, `PinWire.record r b`, `tally a.1.val`,
`codedWord a.2`, `tally p` it returns exactly
`(tally (uA (n := n) b a).val, tally (-(uA b a)).val)`) in a `Poly.push` over the
axes-ordered entry list `(axisIdx tally, row tally, encWord)`, with the
fan wire `StrokeFanWireSlim40.fanBlockCode`/`fanWire`
(`fanWire_eq_map`: exactly `(fan L b u).map gateCode`, gate opcodes by the
`StrokeFanWireSlim40.gateCode` convention), to give one `Code.Poly`
function `pairWire` whose value on the actual inputs
`(tally n, PinWire.record r b, tally (axisIndex p k (anchor b)).val,
(axes p k).map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
codedWord a.2)), tally p)`
is exactly
`((fan (axes p k) (anchor b) (-(uA b)) ++
   fan (axes p k) (anchor b) (uA b)).map gateCode)`,
the priced gate-code expansion of the two early fans, in actual order
(negated fan first, as in `early`), with total length at most
`6 * width p k`.  Namespace
`AdaptiveTape.StrokeMinor.StrokeFanPairSlim43`.  No downstream imports,
no dependence on other slim43 workers, no `sorry`/`admit`/axioms. -/

namespace AdaptiveTape.StrokeMinor.StrokeFanPairSlim43

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokeFan
open AdaptiveTape.NativeSite.AstraMint.StrokePre
open AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40
open AdaptiveTape.StrokeMinor.StrokeMarkWireSlim41

noncomputable section
set_option maxHeartbeats 1200000

variable {p k n m : ℕ}

/-- Physical pair input: `(tally n, record, anchor tally, entries, tally p)`
with each entry `(axisIdx tally, row tally, encWord)` in axes order. -/
abbrev PairInput := Tally × AdaptiveTape.StrokeMinor.PinWire.Record × Tally ×
  List (Tally × Tally × List Tally) × Tally

/-- Shared per-axis data pushed over the entries:
`((tally n, record, tally p), anchor tally)`. -/
abbrev PairCommon := (Tally × AdaptiveTape.StrokeMinor.PinWire.Record × Tally) × Tally

/-- One axes-order entry: `(axisIdx tally, row tally, encWord)`. -/
abbrev PairEntry := Tally × Tally × List Tally

/-- The `±uA b a` coefficient tallies for one entry, from `markWire`:
`(tally (uA (n := n) b a).val, tally (-(uA b a)).val)` on actual inputs. -/
def coeffPair (q : PairCommon × PairEntry) : Tally × Tally :=
  markWire (q.1.1.1, q.1.1.2.1, q.2.2.1, q.2.2.2, q.1.1.2.2)

/-- **`coeffPair` is `Poly`** (projection prep composed with `markWire_poly`). -/
theorem coeffPair_poly : Poly coeffPair := by
  have hprep : Poly (fun q : PairCommon × PairEntry =>
      ((q.1.1.1, q.1.1.2.1, q.2.2.1, q.2.2.2, q.1.1.2.2) : MarkInput)) := by fun_prop
  exact hprep.compose markWire_poly

/-- One negated-fan block: `fanBlockCode` at the anchor pivot with the
axis entry and the `-uA` coefficient tally. -/
def negEntry (q : PairCommon × PairEntry) : List GateCode :=
  fanBlockCode (q.1.2, (q.2.1, (coeffPair q).2))

/-- **`negEntry` is `Poly`**: prep the `fanBlockCode` input, compose. -/
theorem negEntry_poly : Poly negEntry := by
  have h1 : Poly (fun q : PairCommon × PairEntry => q.1.2) := by fun_prop
  have h2 : Poly (fun q : PairCommon × PairEntry => q.2.1) := by fun_prop
  have h3 : Poly (fun q : PairCommon × PairEntry => (coeffPair q).2) :=
    coeffPair_poly.sndCompose
  show Poly (fun q : PairCommon × PairEntry =>
    fanBlockCode (q.1.2, (q.2.1, (coeffPair q).2)))
  exact (h1.pair (h2.pair h3)).compose fanBlockCode_poly

/-- One positive-fan block: `fanBlockCode` at the anchor pivot with the
axis entry and the `+uA` coefficient tally. -/
def posEntry (q : PairCommon × PairEntry) : List GateCode :=
  fanBlockCode (q.1.2, (q.2.1, (coeffPair q).1))

/-- **`posEntry` is `Poly`**: prep the `fanBlockCode` input, compose. -/
theorem posEntry_poly : Poly posEntry := by
  have h1 : Poly (fun q : PairCommon × PairEntry => q.1.2) := by fun_prop
  have h2 : Poly (fun q : PairCommon × PairEntry => q.2.1) := by fun_prop
  have h3 : Poly (fun q : PairCommon × PairEntry => (coeffPair q).1) :=
    coeffPair_poly.fstCompose
  show Poly (fun q : PairCommon × PairEntry =>
    fanBlockCode (q.1.2, (q.2.1, (coeffPair q).1)))
  exact (h1.pair (h2.pair h3)).compose fanBlockCode_poly

/-- Extract `(common, entries)` from the pair input. -/
def pairPrep (q : PairInput) : PairCommon × List PairEntry :=
  (((q.1, q.2.1, q.2.2.2.2), q.2.2.1), q.2.2.2.1)

/-- **`pairPrep` is `Poly`** (projections only). -/
theorem pairPrep_poly : Poly pairPrep := by
  show Poly (fun q : PairInput =>
    (((q.1, q.2.1, q.2.2.2.2), q.2.2.1), q.2.2.2.1))
  fun_prop

/-- The negated early fan as gate codes: push `negEntry` over the entries
at the shared `(tally n, record, tally p, anchor)` data, then flatten. -/
def negFanWire (q : PairInput) : List GateCode :=
  (polyPush negEntry (pairPrep q)).flatten

/-- **`negFanWire` is `Poly`** (`Poly.push` of `negEntry`, flatten). -/
theorem negFanWire_poly : Poly negFanWire := by
  have hpush : Poly (polyPush negEntry) :=
    Poly.push (f := negEntry) (default : PairCommon) (default : PairEntry) negEntry_poly
  show Poly (fun q : PairInput => (polyPush negEntry (pairPrep q)).flatten)
  exact (pairPrep_poly.compose hpush).compose (Easy.flatten (X := GateCode)).poly

/-- The positive early fan as gate codes: push `posEntry`, then flatten. -/
def posFanWire (q : PairInput) : List GateCode :=
  (polyPush posEntry (pairPrep q)).flatten

/-- **`posFanWire` is `Poly`** (`Poly.push` of `posEntry`, flatten). -/
theorem posFanWire_poly : Poly posFanWire := by
  have hpush : Poly (polyPush posEntry) :=
    Poly.push (f := posEntry) (default : PairCommon) (default : PairEntry) posEntry_poly
  show Poly (fun q : PairInput => (polyPush posEntry (pairPrep q)).flatten)
  exact (pairPrep_poly.compose hpush).compose (Easy.flatten (X := GateCode)).poly

/-- The priced pair wire: negated early fan codes followed by positive
early fan codes (the fan order of `StrokeEarly.early`). -/
def pairWire (q : PairInput) : List GateCode :=
  negFanWire q ++ posFanWire q

/-- **`pairWire` is `Poly`**, uniformly in all parameters. -/
theorem pairWire_poly : Poly pairWire := by
  show Poly (fun q : PairInput => negFanWire q ++ posFanWire q)
  exact (negFanWire_poly.pair posFanWire_poly).compose Easy.append.poly

/-! ## Semantics on actual inputs -/

variable {hp : 0 < p} {r : Key k hp}

/-- Actual common data for a pin `b`. -/
def commonOf {p k n : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) : PairCommon :=
  ((tally n, AdaptiveTape.StrokeMinor.PinWire.record r b, tally p),
    tally (axisIndex p k (anchor b)).val)

/-- Actual axes-order entries: `(axisIdx, row, encWord)` for each axis. -/
def entriesOf (p k : ℕ) : List PairEntry :=
  (axes p k).map (fun a =>
    (tally (axisIndex p k a).val, tally a.1.val,
      AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord a.2))

/-- Actual pair input for a pin `b`. -/
def inputOf {p k n : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) : PairInput :=
  (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
    tally (axisIndex p k (anchor b)).val, entriesOf p k, tally p)

/-- Per-entry negated block on actual data is the coded `fanBlock` block
of `-(uA b)`. -/
theorem negEntry_actual (hn : 0 < n) (b : Pin r) (a : Axis p k) :
    negEntry (commonOf (n := n) b,
        (tally (axisIndex p k a).val, tally a.1.val,
          AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord a.2)) =
      fanBlockCode (tally (axisIndex p k (anchor b)).val,
        (tally (axisIndex p k a).val,
          tally ((-(uA (n := n) b : Reserve p k n)) a).val)) := by
  have hm := markWire_tally (p := p) (k := k) (n := n) hn b a
  simp only [negEntry, coeffPair, commonOf, Pi.neg_apply]
  rw [hm]

/-- Per-entry positive block on actual data is the coded `fanBlock` block
of `uA b`. -/
theorem posEntry_actual (hn : 0 < n) (b : Pin r) (a : Axis p k) :
    posEntry (commonOf (n := n) b,
        (tally (axisIndex p k a).val, tally a.1.val,
          AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord a.2)) =
      fanBlockCode (tally (axisIndex p k (anchor b)).val,
        (tally (axisIndex p k a).val, tally (uA (n := n) b a).val)) := by
  have hm := markWire_tally (p := p) (k := k) (n := n) hn b a
  simp only [posEntry, coeffPair, commonOf]
  rw [hm]

/-- The negated fan wire on actual inputs is exactly the gate codes of
the actual fan `fan (axes p k) (anchor b) (-(uA b))` of `StrokeEarly.early`. -/
theorem negFanWire_tally (hn : 0 < n) (b : Pin r) :
    negFanWire (inputOf (n := n) b) =
      (fan (m := m) (n := n) (axes p k) (anchor b) (-(uA (n := n) b))).map gateCode := by
  have h1 : negFanWire (inputOf (n := n) b) =
      fanWire (tally (axisIndex p k (anchor b)).val,
        (axes p k).map (fun a => (tally (axisIndex p k a).val,
          tally ((-(uA (n := n) b : Reserve p k n)) a).val))) := by
    show (polyPush negEntry (pairPrep _)).flatten = _
    simp only [pairPrep, inputOf, entriesOf, fanWire, polyPush,
      List.map_map, Function.comp_def]
    refine congrArg List.flatten (List.map_congr_left ?_)
    intro a _
    exact negEntry_actual hn b a
  rw [h1, fanWire_eq_map]

/-- The positive fan wire on actual inputs is exactly the gate codes of
the actual fan `fan (axes p k) (anchor b) (uA b)` of `StrokeEarly.early`. -/
theorem posFanWire_tally (hn : 0 < n) (b : Pin r) :
    posFanWire (inputOf (n := n) b) =
      (fan (m := m) (n := n) (axes p k) (anchor b) (uA (n := n) b)).map gateCode := by
  have h1 : posFanWire (inputOf (n := n) b) =
      fanWire (tally (axisIndex p k (anchor b)).val,
        (axes p k).map (fun a => (tally (axisIndex p k a).val,
          tally (uA (n := n) b a).val))) := by
    show (polyPush posEntry (pairPrep _)).flatten = _
    simp only [pairPrep, inputOf, entriesOf, fanWire, polyPush,
      List.map_map, Function.comp_def]
    refine congrArg List.flatten (List.map_congr_left ?_)
    intro a _
    exact posEntry_actual hn b a
  rw [h1, fanWire_eq_map]

/-- **Main theorem (`pairWire_tally`).** For arbitrary varying `p k n m`
with `0 < n`, `0 < p`, `r : Key k hp`, `b : Pin r`, the `Poly` wire
`pairWire` on the actual priced inputs — `tally n`, `PinWire.record r b`,
the anchor index tally, the axes-order list of
`(axisIdx, row, encWord)` entries, and `tally p` — returns exactly the
gate-code list (by `StrokeFanWireSlim40.gateCode`) of the two actual
early fans of `StrokeEarly.early`: first
`fan (axes p k) (anchor b) (-(uA b))`, then
`fan (axes p k) (anchor b) (uA b)`. -/
theorem pairWire_tally (hn : 0 < n) (b : Pin r) :
    pairWire (inputOf (n := n) b) =
      ((fan (m := m) (n := n) (axes p k) (anchor b) (-(uA (n := n) b))) ++
        (fan (m := m) (n := n) (axes p k) (anchor b) (uA (n := n) b))).map gateCode := by
  show negFanWire _ ++ posFanWire _ = _
  rw [negFanWire_tally hn b, posFanWire_tally hn b, List.map_append]

/-- **Priced length bound.** The actual pair gate-code list has length at
most `6 * width p k` (each fan at most `3 * width p k`). -/
theorem pairWire_length_le {m : ℕ} (hn : 0 < n) (b : Pin r) :
    (pairWire (inputOf (n := n) b)).length ≤ 6 * width p k := by
  rw [pairWire_tally hn b, List.length_map, List.length_append]
  have h1 := fan_length_card_le (m := m) (axes p k) (unique p k) (full) (anchor b)
    (-(uA (n := n) b : Reserve p k n))
  have h2 := fan_length_card_le (m := m) (axes p k) (unique p k) (full) (anchor b)
    (uA (n := n) b : Reserve p k n)
  have hw : width p k = Fintype.card (Axis p k) := rfl
  omega

#print axioms coeffPair_poly
#print axioms negEntry_poly
#print axioms posEntry_poly
#print axioms pairPrep_poly
#print axioms negFanWire_poly
#print axioms posFanWire_poly
#print axioms pairWire_poly
#print axioms negFanWire_tally
#print axioms posFanWire_tally
#print axioms pairWire_tally
#print axioms pairWire_length_le

end
end AdaptiveTape.StrokeMinor.StrokeFanPairSlim43
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
