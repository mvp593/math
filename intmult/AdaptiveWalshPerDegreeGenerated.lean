/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledGenerated

/-! # The per-degree dyadic scale chain, generated on tape

`AdaptiveWalshScaledGenerated` generates the scaled coefficient matrix with a
*uniform* scale: every moment row's denominator word is extended by the same
`fill false (tally k)`, and `scaledUniform_margin` shows that this scale meets
the guard under the width criterion.  `AdaptiveWalshScaledForwardError` states
the accuracy of the converted lane at the *per-degree* scale
`walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1` — a scale that grows with the
moment degree — but it states it for an arbitrary row obeying the fold charge at
that scale; it does not produce such a row.

This file closes that gap: the per-degree coefficient matrix is *generated* by a
compact tape computation from the unary width counter alone, and its exact
row/shift ABI is pinned down.

## The schedule

`d_l = walshPackedRowWidth k * (l + 1) + 1 = 6 deg ^ 2 (l + 1) + 1` — the packed
row width times the degree plus one.  The step from row `l` to row `l + 1` is one
block of `walshPackedRowWidth k` falses, so the unary scale words are the
*prefixes of one growing unary word*: `walshScaleAt block t` appends the block
`|t|` times to `block ++ [()]`.  The chain is a bounded fold — one linear append
per step — so it is a polynomial tape function of the tally (`Poly.bounder`).

## What is proved

* **The scale chain.**  `walshScaleAt_length`: the unary scale of row `t` has
  length `|block| (|t| + 1) + 1`, and `walshScaleAt_tally` instantiates it at
  `block = tally (walshPackedRowWidth k)`, `t = tally l` to get exactly
  `walshScaledScale k l`.
* **The generated bank.**  `walshPerDegreeGenerated k`: rows indexed by the
  repair-check counter, columns by the shift-tag schedule, cells the generated
  dyadic-scaled weights at the per-degree scale.  Every input is a unary tally
  derived from `k`.
* **Exact row/shift ABI.**  `walshPerDegreeGenerated_eq`: the generated bank is
  *literally* the per-degree matrix
  `fun l j => walshEmittedScaledCoeff (walshScaledScale k l.val) l j` that the
  stored-slice sweep consumes — same rows in sweep order, same columns in shift
  order, same cells.  `walshPerDegreeGenerated_shape` records the dimensions
  (one row per repair check, one cell per shift tag), so the ABI carries the
  shape as well as the content.
* **Computability.**  `walshPerDegreeScaledWeights_poly`: the bank is a nested
  map (the library's `Poly.push` at the cell and at the row level) around the
  scale chain, so it is a polynomial tape function of its compact code.
* **Compact setup.**  `walshPerDegreeScale_task`: a `Task.BT` at the wire scale
  whose source is `send (tally k)` and whose output is
  `send (walshPerDegreeGenerated k)`.  It reuses the verified repair-header
  counters (`repairCounters_task`) for the row width and the row count, the
  scaling-run tag schedule (`scalingRunWords_task`) for the columns, and the
  nested map above; no coefficient bank is supplied.
* **Parked payload.**  `walshPerDegreeScale_bounded`: the same as a
  `BoundedTask` that leaves the physical record tree untouched (its size charged
  to space only).
* **The composed sweep.**  `walshPerDegreeScaleSweep_bounded`: generation
  composed with the existing stored-slice iterator `walshMomentSweep_bounded` at
  the per-degree cells, with a source tree containing no coefficient matrix.  The
  only extra hypothesis is the width criterion
  `6 deg ^ 2 * checks + 1 + 6 deg ^ 2 ≤ k`, which keeps every per-degree scale
  inside the wire-scale cell budget
  (`walshEmittedScaledCoeff_cellWidth_perDegree`); the bank itself is
  `O(k * sqrt k * log k)` wide, hence polynomial in the wire scale.

## Note on cost, and scope

`walshPerDegreeRow` maps `walshPerDegreeCell` over the shift tags, and the cell
computes `walshScaleAt` itself.  The tape cost statements here are therefore the
ones the `Task`/`BoundedTask` theorems actually give (a polynomial setup, and the
composed sweep bound with the generated bank charged in full); this file does
**not** claim that the scale chain of a row is computed once and reused across
that row's cells on the live tape.  A sharper cost needs a separate task-level
witness.

Scope.  This is a generation result.  It does not claim that the uniform scale
`d = k` fails (the accuracy file only shows that the *available upper bound*
overshoots there), it claims no downstream margin, and it changes no endpoint, no
ABI of the packet path, no arena ledger and no supplied bank.  The per-degree
matrix is what the accuracy statements of `AdaptiveWalshScaledForwardError` need
as an input; installing it on the physical packet readback is the separate step
carried out in `AdaptiveWalshPerDegreePacket`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code (send)
open OAI.Computability.IntegerMultiplication.Bits (Word phrase size_word)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Carry
open private tallyRange tallyRange_poly from AdaptiveWalshWireProducersCoeffs
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private repairRegime repairCounters repairCounters_task RepairCounters
  from AdaptiveWalshRepairHeaderSetup
open private markSlice short from AdaptiveWalshMomentFold
open private momentRow packedBank shTime shRoom shState from AdaptiveWalshMomentSweep
open private momentClock_size from AdaptiveWalshMomentWeights

/-! ## The scale chain -/

/-- The packed row width is six `deg ^ 2`, the per-degree step of the scale. -/
theorem walshPackedRowWidth_eq (k : ℕ) :
    walshPackedRowWidth k = 6 * walshShiftDegree k ^ 2 := by
  unfold walshPackedRowWidth walshShiftMoment
  ring

/-- **The unary scale of row `t`.**  One block of `block.length` falses is
appended per row to `block ++ [()]`, so row `t` carries
`block.length * (t.length + 1) + 1` falses: the growing unary suffixes of a
single word. -/
def walshScaleAt (block : Tally) (t : Tally) : Tally :=
  (fun s => s ++ block)^[t.length] (block ++ tally 1)

theorem walshScaleAt_length_aux (block x : Tally) (n : ℕ) :
    ((fun s : Tally => s ++ block)^[n] x).length = x.length + n * block.length := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih (x ++ block), List.length_append]
      ring

/-- The step from row `l` to row `l + 1` is one block: the scale of row `t` has
`|block| (|t| + 1) + 1` falses. -/
theorem walshScaleAt_length (block t : Tally) :
    (walshScaleAt block t).length = block.length * (t.length + 1) + 1 := by
  rw [walshScaleAt, walshScaleAt_length_aux, List.length_append, tally_length]
  ring

/-- **The per-degree scale, from the row counter.**  At
`block = tally (walshPackedRowWidth k)` and `t = tally l` the scale chain gives
exactly `walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1`. -/
theorem walshScaleAt_tally (k l : ℕ) :
    (walshScaleAt (tally (walshPackedRowWidth k)) (tally l)).length =
      walshScaledScale k l := by
  rw [walshScaleAt_length, tally_length, tally_length, walshPackedRowWidth_eq]
  unfold walshScaledScale
  ring

/-- The generated dyadic weight only sees the *length* of its scale tally, so
the scale chain and the literal tally `tally d` give the same cell. -/
theorem walshDyadicMomentWeight_length {s s' : Tally} (h : s.length = s'.length)
    (p : Tally × Word) :
    walshDyadicMomentWeight s p = walshDyadicMomentWeight s' p := by
  unfold walshDyadicMomentWeight
  rw [fill_eq, fill_eq, h]

/-! ## The generated per-degree bank -/

/-- One cell of the per-degree bank: the generated dyadic weight of row degree
`t` at shift tag `w`, scaled by the scale chain at `block`. -/
def walshPerDegreeCell (block t : Tally) (w : Word) : HermiteFraction :=
  walshDyadicMomentWeight (walshScaleAt block t) (t, w)

/-- One row of the per-degree bank: the shift tags, each through the per-degree
scale of the row degree. -/
def walshPerDegreeRow (block : Tally) (tags : List Word) (t : Tally) :
    List HermiteFraction :=
  tags.map (fun w => walshPerDegreeCell block t w)

/-- The per-degree scaled coefficient bank, from its compact code
`(rows, (tags, block))`: row `t` is scaled by the scale chain at `block`, and
its columns are the shift tags. -/
def walshPerDegreeScaledWeights (p : Tally × (List Word × Tally)) :
    List (List HermiteFraction) :=
  (tallyRange p.1).map (fun t => walshPerDegreeRow p.2.2 p.2.1 t)

/-- **The per-degree bank generated from the unary width counter alone.**  The
row count and the row width come from the verified repair counters, the columns
from the shift-tag schedule, and the scale of row `l` is the scale chain at the
packed row width. -/
def walshPerDegreeGenerated (k : ℕ) : List (List HermiteFraction) :=
  walshPerDegreeScaledWeights (tally (walshRepairChecks k),
    (scalingRunWords (walshPackedRowWidth k), tally (walshPackedRowWidth k)))

/-- **The exact row/shift ABI.**  The generated bank is literally the per-degree
coefficient matrix the stored-slice sweep consumes: same rows (moment degrees, in
sweep order), same columns (packed shift tags, in shift order), same cells, each
cell the generated dyadic weight at the scale `walshScaledScale k l`. -/
theorem walshPerDegreeGenerated_eq (k : ℕ) :
    walshPerDegreeGenerated k = List.ofFn (fun l : Fin (walshRepairChecks k) =>
      List.ofFn (fun j : Fin (walshShiftCount k) =>
        walshEmittedScaledCoeff (walshScaledScale k l.val) l j)) := by
  simp only [walshPerDegreeGenerated, walshPerDegreeScaledWeights, tallyRange_eq, tally_length,
    scalingRunWords, momentClock_size, List.map_map, Function.comp_def]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp [walshPerDegreeRow]
    · intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, walshPerDegreeRow,
        walshPerDegreeCell, walshEmittedScaledCoeff]
      rw [walshDyadicMomentWeight_length (s' := tally (walshScaledScale k i))
        (by rw [tally_length]; exact walshScaleAt_tally k i)]
      rfl

/-! ## The bank is a polynomial tape function -/

/-- One step of the scale chain, as a tape function: the shared block is
appended to the running unary word. -/
private theorem walshScaleGrow_poly :
    Poly (fun q : Tally × Tally => q.2 ++ q.1) := by fun_prop

/-- **The scale chain is a bounded fold.**  Each row appends one block to the
running word, so the state grows by one block per step and the iteration is
polynomial (`Poly.bounder`).  This is a *polynomiality* statement about the fold
function; it is not a claim about how often the tape recomputes the chain when
the bank is built (see the note below). -/
theorem walshScaleAt_poly : Poly (fun p : Tally × Tally => walshScaleAt p.2 p.1) := by
  have grow := Poly.bounder (f := fun q : Tally × Tally => q.2 ++ q.1) walshScaleGrow_poly 1 (by
    intro x y
    have h := size_append_right y x
    change size (y ++ x) ≤ 1 * size x + size y
    omega)
  have constOne : Poly (fun _ : Tally × Tally => tally 1) :=
    Code.Poly.const (X := Tally × Tally) (tally 1)
  have start : Poly (fun p : Tally × Tally => p.2 ++ tally 1) :=
    Poly.app (f := fun p : Tally × Tally => p.2) (g := fun _ : Tally × Tally => tally 1)
      (by fun_prop) constOne
  have pre : Poly (fun p : Tally × Tally => (p.1, (p.2, p.2 ++ tally 1))) := by fun_prop
  exact pre.compose grow

/-- A cell is the generated dyadic weight at the scale chain of its row. -/
theorem walshPerDegreeCell_poly :
    Poly (fun r : (Tally × Tally) × Word => walshPerDegreeCell r.1.1 r.1.2 r.2) := by
  have sc : Poly (fun r : (Tally × Tally) × Word => walshScaleAt r.1.1 r.1.2) := by
    have pre : Poly (fun r : (Tally × Tally) × Word => (r.1.2, r.1.1)) := by fun_prop
    exact pre.compose walshScaleAt_poly
  have pre : Poly (fun r : (Tally × Tally) × Word =>
      (walshScaleAt r.1.1 r.1.2, (r.1.2, r.2))) := by fun_prop
  exact pre.compose walshDyadicMomentWeight_poly

/-- The shift tags through the cell map: `Poly.push` at the cell. -/
theorem walshPerDegreeCells_poly :
    Poly (fun p : (Tally × Tally) × List Word =>
      p.2.map (fun w => walshPerDegreeCell p.1.1 p.1.2 w)) :=
  Poly.push (tally 0, tally 0) ([] : Word)
    (f := fun r : (Tally × Tally) × Word => walshPerDegreeCell r.1.1 r.1.2 r.2)
    walshPerDegreeCell_poly

/-- A row is the row degree beside its block and its tag list, mapped through the
cells: `Poly.push` at the row. -/
theorem walshPerDegreeRow_poly :
    Poly (fun q : (Tally × List Word) × Tally => walshPerDegreeRow q.1.1 q.1.2 q.2) := by
  have pre : Poly (fun q : (Tally × List Word) × Tally => ((q.1.1, q.2), q.1.2)) := by fun_prop
  exact pre.compose walshPerDegreeCells_poly

/-- **The whole bank**: the row map over the row counters, with the compact code
`(rows, (tags, block))` in front.  Two nested maps around the scale chain, and no
matrix is supplied. -/
theorem walshPerDegreeScaledWeights_poly : Poly walshPerDegreeScaledWeights := by
  have rows : Poly (fun p : Tally × (List Word × Tally) => tallyRange p.1) :=
    (by fun_prop : Poly (fun p : Tally × (List Word × Tally) => p.1)).compose tallyRange_poly
  have key : Poly (fun p : Tally × (List Word × Tally) => (p.2.2, p.2.1)) := by fun_prop
  exact (Poly.pair key rows).compose (Poly.push (tally 0, []) (tally 0)
    (f := fun q : (Tally × List Word) × Tally => walshPerDegreeRow q.1.1 q.1.2 q.2)
    walshPerDegreeRow_poly)

/-! ## Compact polynomial setup from the unary width counter -/

/-- The compact code of the per-degree bank: row count, tag schedule and the
block of the scale chain.  All three come from `tally k`. -/
private def perDegreeCode (k : ℕ) : Tally × (List Word × Tally) :=
  (tally (walshRepairChecks k),
    (scalingRunWords (walshPackedRowWidth k), tally (walshPackedRowWidth k)))

/-- **The generated per-degree bank, from the unary width counter.**  The
repair-header counters supply the row width and the row count, the scaling-run
schedule supplies the tags, and each cell evaluates the scale chain through the
polynomial fold `walshScaleAt_poly`; the bank itself is the nested map of
`walshPerDegreeScaledWeights`.  No coefficient bank is supplied. -/
theorem walshPerDegreeScale_task :
    Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (walshPerDegreeGenerated k)) := by
  let ctr (k : ℕ) := (tally (walshPackedRowWidth k), tally (walshRepairChecks k))
  let tags (k : ℕ) := scalingRunWords (walshPackedRowWidth k)
  let coded (k : ℕ) := perDegreeCode k
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have select : Easy (fun p : Tally × Tally × Tally × Tally × Tally × Tally × Tally =>
      ((p.2.2.2.2.1,p.2.2.2.2.2.2),p.2.2.2.2.1)) := by fun_prop
  -- the counters, with a copy of the row-width block beside them
  have counts : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (ctr k, (ctr k).1)) := by
    obtain ⟨T,ht,run⟩ := repairCounters_task
    have sz := repairCounters_task.length data
    exact ⟨_,ht.add sz,run.compose (select.on repairCounters)⟩
  -- the shift-tag schedule on the packed row width, beside the counters
  have enumerate : Task (fun k => size (ctr k) + 12 * (walshPackedRowWidth k + 1) * walshShiftCount k)
      (fun k => send (ctr k, (ctr k).1)) (fun k => send (ctr k, tags k)) :=
    ((scalingRunWords_task.on (fun k : ℕ => (ctr k).1)).right (fun k => send (ctr k))).conform
      (fun k => by simp only [ctr,tally_length,momentClock_size,size])
      (fun k => by simp only [ctr]; rfl)
      (fun k => by simp only [ctr,tags,tally_length]; rfl)
  have enumBound : Dom walshWireScale
      (fun k => size (ctr k) + 12 * (walshPackedRowWidth k + 1) * walshShiftCount k) := by
    have base : Dom walshWireScale (fun k => size (ctr k)) :=
      (counts.length data).mono (fun k => by
        change _ ≤ size (ctr k, (ctr k).1)
        simp only [ctr,size_prod,size_tally,tally_length]; omega)
    have w : Dom walshWireScale (fun k => walshPackedRowWidth k + 1) := base.mono (fun k => by
      simp only [ctr,size_prod,size_tally,tally_length]; omega)
    have r : Dom walshWireScale walshShiftCount := (Dom.base _).mono (fun k =>
      (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
    exact base.add (((Dom.const _ 12).mul w).mul r)
  have prepared : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (ctr k, tags k)) := by
    obtain ⟨T,hT,run⟩ := counts
    exact ⟨_,hT.add enumBound,run.compose enumerate⟩
  -- reshape to the compact code of the bank
  have arrange : Easy (fun p : (Tally × Tally) × List Word => (p.1.2, (p.2, p.1.1))) := by
    fun_prop
  have preparedSize := prepared.length data
  obtain ⟨u,hu,run⟩ := prepared
  have arranged : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (coded k)) :=
    ⟨_,hu.add preparedSize,run.compose (arrange.on (fun k => (ctr k, tags k)))⟩
  have arrangedSize := arranged.length data
  obtain ⟨w,hw,run'⟩ := arranged
  obtain ⟨v,hv,matrix⟩ := walshPerDegreeScaledWeights_poly
  exact ⟨_,hw.add ((hv.map coded).sub arrangedSize),run'.compose (matrix.on coded)⟩

/-- **The generated per-degree bank with the physical payload parked.**  The setup
is a compact polynomial task in the wire scale; the record tree is untouched and
its size is charged to space only. -/
theorem walshPerDegreeScale_bounded {I : Type} (k : I → ℕ) (records : I → Tree) :
    ∃ C d : ℕ,
      let budget (i : I) := C * (walshWireScale (k i) + 1)^d
      BoundedTask budget (fun i => budget i + (records i).count)
        (fun i => .fork (send (tally (k i))) (records i))
        (fun i => .fork (send (walshPerDegreeGenerated (k i))) (records i)) := by
  obtain ⟨T,hT,run⟩ := walshPerDegreeScale_task
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  obtain ⟨d,C,cap⟩ := data.add hT
  have base := (BoundedTask.of_time (run.on k)).left records
  refine ⟨C,d,base.mono ?_ ?_⟩
  · intro i
    have h := cap (k i)
    change size (tally (k i)) + T (k i) ≤ _ at h
    omega
  · intro i
    exact Nat.add_le_add_right (cap (k i)) _

/-! ## The per-degree cell fits the wire-scale budget, and the composed sweep -/

/-- **The per-degree cell width, under the width criterion.**  The scale of row
`l` is six `deg ^ 2` bits below the width, so the per-degree scaled cell fits the
same uniform `D * (walshWireScale + 1) ^ e` budget the uniform-scale bank uses. -/
theorem walshEmittedScaledCoeff_cellWidth_perDegree :
    ∃ C e : ℕ, ∀ (k : ℕ),
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 + 6 * walshShiftDegree k ^ 2 ≤ k →
        ∀ (l : Fin (walshRepairChecks k)) (j : Fin (walshShiftCount k)),
          short (walshEmittedScaledCoeff (walshScaledScale k l.val) l j) ≤
            C * (walshWireScale k + 1)^e := by
  obtain ⟨C,e,h⟩ := walshEmittedScaledCoeff_cellWidth
  refine ⟨C+1, e+2, fun k hcrit l j => ?_⟩
  have hd : 1 ≤ 6 * walshShiftDegree k ^ 2 := by
    have h := two_le_shiftDegree k
    nlinarith
  have hsmall : walshScaledScale k l.val + 1 ≤ k := by
    have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
      Nat.mul_le_mul_left _ l.isLt
    have h : walshScaledScale k l.val + 1 ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 + 6 * walshShiftDegree k ^ 2 := by
      unfold walshScaledScale
      omega
    exact h.trans hcrit
  have hpow : walshScaledScale k l.val + 1 ≤ (walshWireScale k + 1)^(e+2) := by
    have hws : k + 1 ≤ walshWireScale k + 1 := by
      unfold walshWireScale
      omega
    have h2 : k + 1 ≤ (walshWireScale k + 1)^2 := by
      have h1 : k + 1 ≤ (k + 1) * (walshWireScale k + 1) :=
        Nat.le_mul_of_pos_right (k + 1) (by omega)
      have h2' : (k + 1) * (walshWireScale k + 1) ≤
          (walshWireScale k + 1) * (walshWireScale k + 1) :=
        Nat.mul_le_mul_right _ hws
      calc k + 1 ≤ (k + 1) * (walshWireScale k + 1) := h1
        _ ≤ (walshWireScale k + 1) * (walshWireScale k + 1) := h2'
        _ = (walshWireScale k + 1)^2 := (pow_two _).symm
    have h3 : k + 1 ≤ (walshWireScale k + 1)^(e + 2) := h2.trans
      (Nat.pow_le_pow_right (show 1 ≤ walshWireScale k + 1 by omega)
        (show 2 ≤ e + 2 by omega))
    exact hsmall.trans ((Nat.le_succ k).trans h3)
  have hscale : (walshWireScale k + 1)^e ≤ (walshWireScale k + 1)^(e+2) :=
    Nat.pow_le_pow_right (show 1 ≤ walshWireScale k + 1 by omega) (show e ≤ e + 2 by omega)
  calc short (walshEmittedScaledCoeff (walshScaledScale k l.val) l j)
      ≤ C * (walshWireScale k + 1)^e + walshScaledScale k l.val + 1 := h k _ l j
    _ ≤ C * (walshWireScale k + 1)^e + (walshWireScale k + 1)^(e+2) :=
        Nat.add_le_add_left hpow _
    _ ≤ C * (walshWireScale k + 1)^(e+2) + (walshWireScale k + 1)^(e+2) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C hscale) _
    _ = (C+1) * (walshWireScale k + 1)^(e+2) := by ring

/-- **Generate the per-degree coefficients on tape and run the moment sweep.**
The composed pipeline consumes the unary header counter beside the live packed
source bank and the generated zero seed and emits the marked per-degree rows.
There is no coefficient matrix in the source tree: the bank is produced by the
compact setup of `walshPerDegreeScale_task` and consumed by the stored-slice
iterator `walshMomentSweep_bounded` at the per-degree cells, under the width
criterion that keeps each per-degree scale inside the wire-scale cell budget. -/
theorem walshPerDegreeScaleSweep_bounded {I : Type} (k m : I → ℕ)
    (hcrit : ∀ i, 6 * walshShiftDegree (k i) ^ 2 * walshRepairChecks (k i) + 1 +
      6 * walshShiftDegree (k i) ^ 2 ≤ k i)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let n (i : I) := walshRepairChecks (k i)
      let b (i : I) := D*(walshWireScale (k i)+1)^e
      let g (i : I) : SweepShape := (k i,m i,b i,walshShiftCount (k i),n i)
      let setup (i : I) := C*(walshWireScale (k i)+1)^d
      let src (i : I) := (packedBank (x i),
        markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
      let Q (i : I) := walshPerDegreeGenerated (k i)
      let out (i : I) := List.ofFn (fun l : Fin (n i) => markSlice (momentRow
        (fun j => walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j) (x i) (fun _ => 0)))
      BoundedTask (fun i => setup i + ((shTime (g i)+1)*n i + 2*size (Q i) + 4*shState (g i)))
        (fun i => max (setup i + size (src i)) (shRoom (g i) + 2*size (Q i) + 4*shState (g i)))
        (fun i => send (tally (k i),src i)) (fun i => send (out i)) := by
  obtain ⟨D,e,hw⟩ := walshEmittedScaledCoeff_cellWidth_perDegree
  let src (i : I) := (packedBank (x i),
    markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
  obtain ⟨C,d,gen⟩ := walshPerDegreeScale_bounded k (fun i => send (src i))
  let q (i : I) (l : Fin (walshRepairChecks (k i))) (j : Fin (walshShiftCount (k i))) :=
    walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j
  have eq (i : I) : walshPerDegreeGenerated (k i) = List.ofFn (fun l => List.ofFn (q i l)) :=
    walshPerDegreeGenerated_eq (k i)
  have sweep := walshMomentSweep_bounded k m (fun i => D*(walshWireScale (k i)+1)^e)
    (fun i => walshShiftCount (k i)) (fun i => walshRepairChecks (k i)) q x
    (fun i => (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
    (fun i l j => hw (k i) (hcrit i) l j)
  refine ⟨C,d,D,e,gen.compose (sweep.conform ?_ ?_ ?_ (fun _ => rfl))⟩
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]; exact send_prod _

/-- **The exact row/shift shape.**  One row per repair check (moment degree) and
one cell per shift tag in every row: the dimensions of the bank are the ABI's,
not supplied. -/
theorem walshPerDegreeGenerated_shape (k : ℕ) :
    (walshPerDegreeGenerated k).length = walshRepairChecks k ∧
      ∀ row ∈ walshPerDegreeGenerated k, row.length = walshShiftCount k := by
  rw [walshPerDegreeGenerated_eq]
  refine ⟨by simp, ?_⟩
  intro row hrow
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hrow
  simp

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshPackedRowWidth_eq
#print axioms AdaptiveTape.walshScaleAt_length
#print axioms AdaptiveTape.walshScaleAt_tally
#print axioms AdaptiveTape.walshDyadicMomentWeight_length
#print axioms AdaptiveTape.walshPerDegreeGenerated_eq
#print axioms AdaptiveTape.walshPerDegreeGenerated_shape
#print axioms AdaptiveTape.walshScaleAt_poly
#print axioms AdaptiveTape.walshPerDegreeCell_poly
#print axioms AdaptiveTape.walshPerDegreeCells_poly
#print axioms AdaptiveTape.walshPerDegreeRow_poly
#print axioms AdaptiveTape.walshPerDegreeScaledWeights_poly
#print axioms AdaptiveTape.walshPerDegreeScale_task
#print axioms AdaptiveTape.walshPerDegreeScale_bounded
#print axioms AdaptiveTape.walshEmittedScaledCoeff_cellWidth_perDegree
#print axioms AdaptiveTape.walshPerDegreeScaleSweep_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
