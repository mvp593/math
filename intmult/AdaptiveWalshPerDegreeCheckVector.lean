/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveCheckVector

/-!
# The check-degree compensated Hermite vector, produced on tape

`AdaptiveWalshLiveCheckVector` identifies, for **one** degree `l`, the
post-conversion record at a production ordinal with the pinned check vector, and
bounds its two shortened-denominator readbacks
`compensatedReadbackRe` / `compensatedReadbackIm` by `walshPinnedTarget k`.  It
reads a single degree at a time and takes the compensated denominator as a
parameter.

This file produces the **whole check-degree vector** for one fixed
frequency/spectator ordinal, on tape, in degree order:

* `walshCompensatedSampleDenominatorFromTally`: the shortened denominator, cut
  from a *fixed-point tally* rather than from a `k`.  The length identity
  `2 ^ (fractionBits k - |scale|)` is unchanged, and the `k`-indexed generator
  denominator of `AdaptiveWalshPerDegreeCompensate` is its `tally (fractionBits k)`
  instance (`…_eq`), so the two agree definitionally.
* `walshDegreeScales` / `walshDegreeScales_eq`: **the per-degree scale schedule,
  generated from the degree counter.**  `Iter.lineup` turns the unary degree
  counter `tally n` into the list `tally 0, tally 1, …, tally (n-1)`, and each
  degree's scale word is the chain `walshScaleAt block` at that counter entry.
  So `d_l` is a function of the counter and the packed-row-width block, not a
  supplied schedule.
* `walshPerDegreeCheckVector`: the vector itself.  Entry `l` is the live
  fraction of the degree's record component word over the degree's shortened
  denominator.  `walshPerDegreeCheckVector_eq` states the **exact ABI**: at
  `frac = tally (fractionBits k)`, `block = tally (walshPackedRowWidth k)` and
  `degrees = tally (walshRepairChecks k)` the vector is *literally*
  `List.ofFn (fun l : Fin (walshRepairChecks k) =>
  walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val) …)` — one
  entry per check degree, in degree order, each over its own shortened
  denominator.  `…_length` and `…_valid` record the shape and the consumer's
  validity obligation.
* `walshPacketColumn`: the checked record picker.  It reads the fixed ordinal out
  of each converted packet row with `Iter.pick` and the neutral pad sample
  `default : Dusk.Pair` (the same checked reader `AdaptiveWalshRepairSampleRead`
  uses), and `walshPacketColumn_eq` says that for in-range ordinals it returns the
  actual stored entry — `Iter.search`, not an injection.
* `walshPerDegreeCheckVector_poly` / `…_bounded`: the vector is a **polynomial
  tape function** of its compact code, and an actual `BoundedTask` with an
  explicit `C * (size p + 1) ^ e` budget.
* `walshPerDegreeCheckVectorOfRows`: the same producer with the records still in
  unconverted row form — the pick happens inside the tape function
  (`walshPacketColumn`), and `…_eq` is its exact ABI at the actual counters, with
  the ordinal range `hm` explicit.  `…_poly` / `…_bounded` give the polynomial
  budget of this row-level producer.
* `perDegreeCheckRows` / `perDegreeConvertedVector`: the row set and the produced
  vector at the **actual converted packet**.  Row `l` is the converted row of
  degree `l`, lane by lane, through the pinned conversion plan; the ordinal `m` is
  a `Fin (laneCount a W s)`, i.e. the layout's own lane count.
* `perDegreeConvertedVector_getD_re` / `_im`: the **exact readback**.  Entry `l`
  of the produced vector is the very real (resp. imaginary) part that
  `compensatedReadbackRe` (resp. `compensatedReadbackIm`) decodes.
  `perDegreeConvertedVector_accuracy_re` / `_im` then transfer
  `perDegreeReadback_re` / `_im` to the produced entry, so every produced entry is
  within `walshPinnedTarget k` of the pinned check value.  `…_valid` discharges
  the consumer's `hermiteFractionValid` obligation on the produced vector.

## What is not claimed

* No supplied sample bank and no supplied schedule: the denominators are cut from
  the fixed-point tally by the *generated* scale chain, and the record words are
  the converted packet entries at the fixed ordinal (the ordinal descriptor is an
  input with the explicit range `m < laneCount`, as is the column it indexes).
* **No positional shift-bank read.**  The vector is indexed by the *check* count
  `walshRepairChecks k`, one entry per check degree; it is not a shift-bank
  sample and does not go through `walshRepairSamples`.  The only reuse of that
  reader is the neutral pad sample and the `Iter.pick` primitive.
* **No sign-dependent solve and no repair accuracy.**  Nothing here calls
  `binaryHermiteCorrection`, fixes a sign word, or bounds a correction; only the
  live fractions and their pinned-target readback are produced.
* No fit/headroom statement: the produced fractions are decoded at the shortened
  denominator and compared as rationals; no claim is made that they fit a
  component word at that scale.
* No endpoint, runner, header or arena-ledger change.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshBase
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.KernelScaleLayout
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.FixedPoint
open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

variable {a W : ℕ}

/-! ## 1. The shortened denominator, from a fixed-point tally -/

/-- **The compensated denominator from a fixed-point tally.**  `cutLists` splits
the tally at the scale word's length and the suffix is read as a unary block, so
the value is `2 ^ (|frac| - |scale|)`. -/
def walshCompensatedSampleDenominatorFromTally (frac s : Tally) : Word :=
  walshLiveSampleDenominator (cutLists (s, frac)).2

theorem walshCompensatedSampleDenominatorFromTally_value (frac s : Tally) :
    Bits.value (walshCompensatedSampleDenominatorFromTally frac s) =
      2 ^ (frac.length - s.length) := by
  unfold walshCompensatedSampleDenominatorFromTally
  rw [walshLiveSampleDenominator_value, cutLists, List.length_drop]

theorem walshCompensatedSampleDenominatorFromTally_length (frac s : Tally) :
    (walshCompensatedSampleDenominatorFromTally frac s).length =
      (frac.length - s.length) + 1 := by
  unfold walshCompensatedSampleDenominatorFromTally
  rw [walshLiveSampleDenominator_length, cutLists, List.length_drop]

/-- The `k`-indexed generator denominator is the fixed-point-tally instance. -/
theorem walshCompensatedSampleDenominatorFromTally_eq (k : ℕ) (s : Tally) :
    walshCompensatedSampleDenominatorFromTally (tally (fractionBits k)) s =
      walshCompensatedSampleDenominatorFromScale k s := rfl

/-- The cut denominator is a positive word for any tallies: the consumer's
validity gate is automatic. -/
theorem walshCompensatedSampleDenominatorFromTally_valid (frac s : Tally) :
    0 < Bits.value (walshCompensatedSampleDenominatorFromTally frac s) := by
  rw [walshCompensatedSampleDenominatorFromTally_value]
  exact pow_pos (by norm_num) _

theorem walshCompensatedSampleDenominatorFromTally_easy :
    Easy (fun p : Tally × Tally =>
      walshCompensatedSampleDenominatorFromTally p.1 p.2) := by
  have hsrc : Easy (fun p : Tally × Tally => (p.2, p.1)) := by fun_prop
  have hcut : Easy (fun p : Tally × Tally => cutLists (p.2, p.1)) := easy_cut hsrc
  have hdrop : Easy (fun p : Tally × Tally => (cutLists (p.2, p.1)).2) := hcut.sndCompose
  have hfill : Easy (fun p : Tally × Tally => fill false (cutLists (p.2, p.1)).2) :=
    easy_fill false hdrop
  have happ : Easy (fun p : Tally × Tally =>
      fill false (cutLists (p.2, p.1)).2 ++ [true]) := easy_append hfill (Easy.const _)
  unfold walshCompensatedSampleDenominatorFromTally walshLiveSampleDenominator
  exact happ

/-! ## 2. The per-degree scale schedule, from the degree counter -/

/-- **The degree scale chain.**  `Iter.lineup` enumerates the unary degree counter
as `tally 0, …, tally (n-1)`; the scale of degree `i` is the chain
`walshScaleAt block` at that entry.  So `d_i` is generated from the counter. -/
def walshDegreeScales (block degrees : Tally) : List Tally :=
  (Iter.lineup degrees).map (fun t => walshScaleAt block t)

theorem walshDegreeScales_length (block degrees : Tally) :
    (walshDegreeScales block degrees).length = degrees.length := by
  simp [walshDegreeScales]

/-- **The schedule at the actual counters.**  At the packed-row-width block and
the check counter the chain is the degree list `l ↦ tally l`. -/
theorem walshDegreeScales_eq (k : ℕ) :
    walshDegreeScales (tally (walshPackedRowWidth k)) (tally (walshRepairChecks k)) =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshScaleAt (tally (walshPackedRowWidth k)) (tally l.val)) := by
  rw [walshDegreeScales, Iter.lined, List.map_ofFn]
  rfl

/-- Each entry of the schedule at the actual counters has the per-degree scale
length. -/
theorem walshDegreeScales_length_eq (k : ℕ) (l : Fin (walshRepairChecks k)) :
    (walshScaleAt (tally (walshPackedRowWidth k)) (tally l.val)).length =
      walshScaledScale k l.val :=
  walshScaleAt_tally k l.val

theorem walshDegreeScales_poly :
    Poly (fun p : Tally × Tally => walshDegreeScales p.1 p.2) := by
  have sc : Poly (fun q : Tally × Tally => walshScaleAt q.1 q.2) :=
    Easy.exchange.poly.compose walshScaleAt_poly
  have pre : Poly (fun p : Tally × Tally => (p.1, Iter.lineup p.2)) := by fun_prop
  exact pre.compose (Poly.push (tally 0) (tally 0)
    (f := fun q : Tally × Tally => walshScaleAt q.1 q.2) sc)

/-! ## 3. The check-degree compensated vector -/

/-- One entry of the vector: the degree's scale word advances the chain, the
shortened denominator is cut from the fixed-point tally, and the numerator word
is the degree's record component at the fixed ordinal. -/
def walshCheckCell (part : Bool) (frac block : Tally) (column : List Dusk.Pair)
    (t : Tally) : HermiteFraction :=
  walshLiveSampleFraction
    (walshCompensatedSampleDenominatorFromTally frac (walshScaleAt block t))
    (walshLiveSampleWord part (Iter.pick (default : Dusk.Pair) (column, t)))

/-- **The check-degree compensated Hermite vector.**  One entry per degree
counter, in degree order: the denominator schedule is generated from the counter
and the numerator word is the record component of that degree. -/
def walshPerDegreeCheckVector (part : Bool)
    (p : (Tally × Tally × List Dusk.Pair) × Tally) : WalshSampleBank :=
  (Iter.lineup p.2).map (fun t => walshCheckCell part p.1.1 p.1.2.1 p.1.2.2 t)

/-- **The exact ABI.**  At the actual counters the produced vector is literally
`List.ofFn` over the check degrees, each entry the live fraction of that degree's
record component over that degree's own shortened denominator.  Same rows in
degree order, `walshRepairChecks k` of them, no supplied schedule. -/
theorem walshPerDegreeCheckVector_eq {k : ℕ} (part : Bool)
    (column : Fin (walshRepairChecks k) → Dusk.Pair) :
    walshPerDegreeCheckVector part
        ((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn column),
          tally (walshRepairChecks k)) =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (walshLiveSampleWord part (column l))) := by
  simp only [walshPerDegreeCheckVector, Iter.lined, List.map_ofFn]
  rw [List.ofFn_inj]
  funext i
  simp only [Function.comp_apply, walshCheckCell, walshCompensatedSampleDenominatorFromTally_eq,
    walshCompensatedSampleDenominatorFromScale_eq, Iter.entry]

theorem walshPerDegreeCheckVector_length {k : ℕ} (part : Bool)
    (column : Fin (walshRepairChecks k) → Dusk.Pair) :
    (walshPerDegreeCheckVector part
        ((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn column),
          tally (walshRepairChecks k))).length = walshRepairChecks k := by
  rw [walshPerDegreeCheckVector_eq]
  simp

/-- **Every produced entry is a valid Hermite fraction**, so the consumer's
`hermiteFractionValid` obligation is discharged entry by entry. -/
theorem walshPerDegreeCheckVector_valid {k : ℕ} (part : Bool)
    (column : Fin (walshRepairChecks k) → Dusk.Pair) :
    ∀ q ∈ walshPerDegreeCheckVector part
        ((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn column),
          tally (walshRepairChecks k)), hermiteFractionValid q := by
  rw [walshPerDegreeCheckVector_eq]
  intro q hq
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
  exact walshLiveSampleFraction_valid
    (walshLiveSampleDenominator_valid _) _


/-! ## 4. The vector is a polynomial tape function -/

/-- The scale chain with its arguments in the order the file uses. -/
theorem walshScaleAt_poly₂ :
    Poly (fun q : Tally × Tally => walshScaleAt q.1 q.2) :=
  Easy.exchange.poly.compose walshScaleAt_poly

/-- The stored component word of a pair is a linear read. -/
theorem walshLiveSampleWord_easy (part : Bool) : Easy (walshLiveSampleWord part) := by
  cases part
  · exact Easy.snd
  · exact Easy.fst

theorem walshLiveSampleFraction_poly :
    Poly (fun p : Word × Word => walshLiveSampleFraction p.1 p.2) := by
  have pull : Poly (fun p : Word × Word => Grid.pull p.2) :=
    (Easy.snd.compose Grid.facile_pull).poly
  have den : Poly (fun p : Word × Word => p.1) := Easy.fst.poly
  have e : (fun p : Word × Word => walshLiveSampleFraction p.1 p.2) =
      (fun p : Word × Word => (Grid.pull p.2, p.1)) := rfl
  rw [e]
  exact Poly.pair pull den

theorem walshCheckCell_poly (part : Bool) :
    Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      walshCheckCell part r.1.1 r.1.2.1 r.1.2.2 r.2) := by
  have sc : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      walshScaleAt r.1.2.1 r.2) :=
    (by fun_prop : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      (r.1.2.1, r.2))).compose walshScaleAt_poly₂
  have den : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      walshCompensatedSampleDenominatorFromTally r.1.1 (walshScaleAt r.1.2.1 r.2)) :=
    (by fun_prop : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      (r.1.1, walshScaleAt r.1.2.1 r.2))).compose
      walshCompensatedSampleDenominatorFromTally_easy.poly
  have pk : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      Iter.pick (default : Dusk.Pair) (r.1.2.2, r.2)) :=
    (by fun_prop : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      (r.1.2.2, r.2))).compose (Iter.facile (default : Dusk.Pair)).poly
  have wrd : Poly (fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      walshLiveSampleWord part (Iter.pick (default : Dusk.Pair) (r.1.2.2, r.2))) :=
    pk.compose (walshLiveSampleWord_easy part).poly
  exact (Poly.pair den wrd).compose walshLiveSampleFraction_poly

/-- **The vector is a polynomial tape function of its compact code.**  The degree
enumerator, the scale chain and the denominator cut are all polynomial, and the
rows are one `Poly.push` map around them. -/
theorem walshPerDegreeCheckVector_poly (part : Bool) :
    Poly (walshPerDegreeCheckVector part) := by
  have cell := walshCheckCell_poly part
  have pre : Poly (fun p : (Tally × Tally × List Dusk.Pair) × Tally =>
      (p.1, Iter.lineup p.2)) := by fun_prop
  exact pre.compose (Poly.push (tally 0, tally 0, ([] : List Dusk.Pair)) (tally 0)
    (f := fun r : (Tally × Tally × List Dusk.Pair) × Tally =>
      walshCheckCell part r.1.1 r.1.2.1 r.1.2.2 r.2) cell)

/-- **The actual bounded task.**  An explicit polynomial budget
`C * (size p + 1) ^ e` in the compact code, with the space charged the input plus
that budget.  No supplied bank and no supplied schedule appears in the source. -/
theorem walshPerDegreeCheckVector_bounded (part : Bool) :
    ∃ C e : ℕ, BoundedTask
      (fun p : (Tally × Tally × List Dusk.Pair) × Tally => C * (size p + 1) ^ e)
      (fun p => C * (size p + 1) ^ e + size p)
      (send : ((Tally × Tally × List Dusk.Pair) × Tally) → Tree)
      (fun p => send (walshPerDegreeCheckVector part p)) := by
  obtain ⟨t, ⟨e, C, ht⟩, run⟩ := walshPerDegreeCheckVector_poly part
  refine ⟨C, e, ?_⟩
  refine (BoundedTask.of_time run).mono (fun p => ht p) (fun p => ?_)
  have hc : (send p).count = size p := rfl
  rw [hc]
  have := ht p
  omega

/-! ## 5. The checked record column -/

/-- **The checked record picker.**  The fixed ordinal is read out of each
converted packet row with `Iter.pick` and the neutral pair, the same checked
primitive the repair sample reader uses.  For in-range ordinals it returns the
stored entry (`walshPacketColumn_eq`, via `Iter.search`), not an injection. -/
def walshPacketColumn (m : Tally) (rows : List (List Dusk.Pair)) : List Dusk.Pair :=
  rows.map (fun row => Iter.pick (default : Dusk.Pair) (row, m))

theorem walshPacketColumn_eq {n : ℕ} (rows : Fin n → List Dusk.Pair) (m : ℕ)
    (hm : ∀ l, m < (rows l).length) :
    walshPacketColumn (tally m) (List.ofFn rows) =
      List.ofFn (fun l : Fin n => (rows l)[m]'(hm l)) := by
  rw [walshPacketColumn, List.map_ofFn, List.ofFn_inj]
  funext i
  exact Iter.search (rows i) (default : Dusk.Pair) m (hm i)

theorem walshPacketColumn_length (m : Tally) (rows : List (List Dusk.Pair)) :
    (walshPacketColumn m rows).length = rows.length := by
  simp [walshPacketColumn]

theorem walshPacketColumn_poly :
    Poly (fun p : List (List Dusk.Pair) × Tally => walshPacketColumn p.2 p.1) := by
  have cell : Poly (fun q : Tally × List Dusk.Pair =>
      Iter.pick (default : Dusk.Pair) (q.2, q.1)) :=
    (by fun_prop : Poly (fun q : Tally × List Dusk.Pair => (q.2, q.1))).compose
      (Iter.facile (default : Dusk.Pair)).poly
  have pre : Poly (fun p : List (List Dusk.Pair) × Tally => (p.2, p.1)) := by fun_prop
  exact pre.compose (Poly.push (tally 0) ([] : List Dusk.Pair)
    (f := fun q : Tally × List Dusk.Pair =>
      Iter.pick (default : Dusk.Pair) (q.2, q.1)) cell)

/-! ## 6. The vector from the checked packet rows -/

/-- **The vector from checked packet rows.**  The rows are scanned with the
checked picker `walshPacketColumn` at the fixed ordinal, and the schedule,
denominators and record words are then generated exactly as in
`walshPerDegreeCheckVector`.  So the whole vector is one bounded tape function of
the packet's record rows, the ordinal tally `m` and the degree counter. -/
def walshPerDegreeCheckVectorOfRows (part : Bool)
    (p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally) : WalshSampleBank :=
  walshPerDegreeCheckVector part
    ((p.1.1.1, p.1.1.2.1, walshPacketColumn p.1.2 p.1.1.2.2), p.2)

/-- **The exact ABI of the row-level producer.**  At the actual counters and with
the ordinal `m` in range of every row, the produced vector is `List.ofFn` over the
check degrees, entry `l` being degree `l`'s record component read out of row `l`
at ordinal `m` over degree `l`'s own shortened denominator.  The ordinal range is
the explicit hypothesis `hm`; the pick is `Iter.search`, not an injection. -/
theorem walshPerDegreeCheckVectorOfRows_eq {k : ℕ} (part : Bool)
    (rows : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hm : ∀ l, m < (rows l).length) :
    walshPerDegreeCheckVectorOfRows part
        (((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn rows), tally m),
          tally (walshRepairChecks k)) =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (walshLiveSampleWord part ((rows l)[m]'(hm l)))) := by
  rw [walshPerDegreeCheckVectorOfRows, walshPacketColumn_eq rows m hm,
    walshPerDegreeCheckVector_eq part (fun l => (rows l)[m]'(hm l))]

theorem walshPerDegreeCheckVectorOfRows_length {k : ℕ} (part : Bool)
    (rows : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hm : ∀ l, m < (rows l).length) :
    (walshPerDegreeCheckVectorOfRows part
        (((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn rows), tally m),
          tally (walshRepairChecks k))).length = walshRepairChecks k := by
  rw [walshPerDegreeCheckVectorOfRows_eq part rows m hm]
  simp

/-- Every produced entry is a valid Hermite fraction even through the row picker. -/
theorem walshPerDegreeCheckVectorOfRows_valid {k : ℕ} (part : Bool)
    (rows : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hm : ∀ l, m < (rows l).length) :
    ∀ q ∈ walshPerDegreeCheckVectorOfRows part
        (((tally (fractionBits k), tally (walshPackedRowWidth k), List.ofFn rows), tally m),
          tally (walshRepairChecks k)), hermiteFractionValid q := by
  rw [walshPerDegreeCheckVectorOfRows_eq part rows m hm]
  intro q hq
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
  exact walshLiveSampleFraction_valid (walshLiveSampleDenominator_valid _) _

theorem walshPerDegreeCheckVectorOfRows_poly (part : Bool) :
    Poly (walshPerDegreeCheckVectorOfRows part) := by
  have col : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      walshPacketColumn p.1.2 p.1.1.2.2) :=
    (by fun_prop : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      (p.1.1.2.2, p.1.2))).compose walshPacketColumn_poly
  have hfrac : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      p.1.1.1) := by fun_prop
  have hblk : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      p.1.1.2.1) := by fun_prop
  have hdeg : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      p.2) := by fun_prop
  have pre : Poly (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
      ((p.1.1.1, (p.1.1.2.1, walshPacketColumn p.1.2 p.1.1.2.2)), p.2)) :=
    (hfrac.pair (hblk.pair col)).pair hdeg
  exact pre.compose (walshPerDegreeCheckVector_poly part)

/-- **The row-level producer is a bounded task**, with an explicit polynomial
budget in the compact code.  Nothing here is supplied: the rows are the input,
the ordinal is the input tally, and the counters drive the schedule. -/
theorem walshPerDegreeCheckVectorOfRows_bounded (part : Bool) :
    ∃ C e : ℕ, BoundedTask
      (fun p : ((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally =>
        C * (size p + 1) ^ e)
      (fun p => C * (size p + 1) ^ e + size p)
      (send : (((Tally × Tally × List (List Dusk.Pair)) × Tally) × Tally) → Tree)
      (fun p => send (walshPerDegreeCheckVectorOfRows part p)) := by
  obtain ⟨t, ⟨e, C, ht⟩, run⟩ := walshPerDegreeCheckVectorOfRows_poly part
  refine ⟨C, e, ?_⟩
  refine (BoundedTask.of_time run).mono (fun p => ht p) (fun p => ?_)
  have hc : (send p).count = size p := rfl
  rw [hc]
  have := ht p
  omega

/-! ## 7. The actual converted rows and the readback -/

/-- `List.getD` on a `ofFn` list, in range.  Stated on `getD` so that the list can
be rewritten without the dependent-index problem of `List.get`. -/
theorem walshGetD_ofFn_of_lt {α : Type*} {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n)
    (d : α) : (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h),
    List.getElem_ofFn]
  exact congrArg f (Fin.ext rfl)

/-- **The actual converted per-degree row set.**  Row `l` is the converted packet
row of degree `l`, lane by lane, read out of the live packet through the pinned
conversion plan.  `l` is a *check* counter and the lane ordinal `m` ranges over
the layout's own `laneCount`, so both indices are plan parameters with explicit
ranges.  The row producer is the pinned conversion plan, whose tape cost is the
arena ledger of `perDegreeForwardMomentConversion_runs_of_arena`; nothing here
supplies a sample bank. -/
noncomputable def perDegreeCheckRows {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) : Fin (walshRepairChecks k) → List Dusk.Pair :=
  fun l => List.ofFn (fun m : Fin (laneCount a W s) =>
    Dusk.mark (asRecord width
      (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l m.val)))

theorem perDegreeCheckRows_length {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) :
    (perDegreeCheckRows (a := a) (W := W) (k := k) hw (parent := parent) width x l).length =
      laneCount a W s := by
  simp [perDegreeCheckRows]

/-- **The produced vector, from the actual converted packet rows.**  This is the
whole object of the file: the bounded producer `walshPerDegreeCheckVectorOfRows`
run on the real converted rows at the fixed in-range ordinal. -/
noncomputable def perDegreeConvertedVector {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) : WalshSampleBank :=
  walshPerDegreeCheckVectorOfRows part
    (((tally (fractionBits k), tally (walshPackedRowWidth k),
        List.ofFn (perDegreeCheckRows (a := a) (W := W) (k := k) hw (parent := parent)
          width x)), tally m.val), tally (walshRepairChecks k))

theorem perDegreeConvertedVector_length {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    (perDegreeConvertedVector part hw parent width x m).length = walshRepairChecks k := by
  rw [perDegreeConvertedVector,
    walshPerDegreeCheckVectorOfRows_length part _ m.val
      (fun l => by rw [perDegreeCheckRows_length]; exact m.isLt)]

/-- **Every produced entry is a valid Hermite fraction**, so the consumer's
`hermiteFractionValid` obligation is discharged on the actual converted vector. -/
theorem perDegreeConvertedVector_valid {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    ∀ q ∈ perDegreeConvertedVector part hw parent width x m, hermiteFractionValid q :=
  walshPerDegreeCheckVectorOfRows_valid part _ m.val
    (fun l => by rw [perDegreeCheckRows_length]; exact m.isLt)

/-- **The produced real entry at each degree.**  Entry `l` of the vector is the
converted record's real component at the fixed ordinal, over degree `l`'s own
shortened denominator — the very fraction `compensatedReadbackRe` decodes. -/
theorem perDegreeConvertedVector_eq_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    perDegreeConvertedVector true hw parent width x m =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
              l m.val))).1) := by
  rw [perDegreeConvertedVector, walshPerDegreeCheckVectorOfRows_eq true _ m.val
    (fun l => by rw [perDegreeCheckRows_length]; exact m.isLt)]
  simp only [walshLiveSampleWord, Bool.cond_true, perDegreeCheckRows, List.getElem_ofFn]

/-- The imaginary companion. -/
theorem perDegreeConvertedVector_eq_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    perDegreeConvertedVector false hw parent width x m =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
              l m.val))).2) := by
  rw [perDegreeConvertedVector, walshPerDegreeCheckVectorOfRows_eq false _ m.val
    (fun l => by rw [perDegreeCheckRows_length]; exact m.isLt)]
  simp only [walshLiveSampleWord, Bool.cond_false, perDegreeCheckRows, List.getElem_ofFn]

/-- **The real readback is the decoder's own value.**  The produced entry at
degree `l` *is* the fraction `compensatedReadbackRe` decodes at degree `l`. -/
theorem perDegreeConvertedVector_getD_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (d : HermiteFraction) :
    (perDegreeConvertedVector true hw parent width x m).getD l.val d =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).1 := by
  rw [perDegreeConvertedVector_eq_re, walshGetD_ofFn_of_lt _ l.isLt]

/-- The imaginary companion. -/
theorem perDegreeConvertedVector_getD_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (d : HermiteFraction) :
    (perDegreeConvertedVector false hw parent width x m).getD l.val d =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).2 := by
  rw [perDegreeConvertedVector_eq_im, walshGetD_ofFn_of_lt _ l.isLt]

/-- **The produced real entry is within `walshPinnedTarget k` of the pinned check
value**, per degree, at the fixed production ordinal.  The only source of the
accuracy is `perDegreeReadback_re`; this theorem contributes the *production*
content, that the entry really is the decoded component of the converted record.
Nothing about a sign-dependent solve, the repair chain, or a fit guard. -/
theorem perDegreeConvertedVector_accuracy_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue ((perDegreeConvertedVector true hw parent width x
          (laneOrdinal (a := a) (W := W) s hl g hg z t)).getD l.val d) : ℚ) : ℝ) -
        (((walshLiveCheckRe (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  rw [perDegreeConvertedVector_getD_re]
  exact perDegreeReadback_re (a := a) (W := W) hw parent hacc hpos hd hdepth hvol width x l
    hcrit hsrc hx hl g hg t z

/-- **The produced imaginary entry is within `walshPinnedTarget k` of the pinned
check value**, with the same hypotheses and the same single source of accuracy. -/
theorem perDegreeConvertedVector_accuracy_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue ((perDegreeConvertedVector false hw parent width x
          (laneOrdinal (a := a) (W := W) s hl g hg z t)).getD l.val d) : ℚ) : ℝ) -
        (((walshLiveCheckIm (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  rw [perDegreeConvertedVector_getD_im]
  exact perDegreeReadback_im (a := a) (W := W) hw parent hacc hpos hd hdepth hvol width x l
    hcrit hsrc hx hl g hg t z

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
