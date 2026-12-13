/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartPrepare
import OAI.Computability.IntegerMultiplication.Code.Fold

/-!
# Native pivot-catalog chart coefficient scheduling

`AdaptiveNativeChartPrepare.ChartCoefficientSchedule` is
`List (ChartFraction × Tally)`: a list of signed odd-denominator rational
coefficients, each tagged with a *bit offset* into the row ordinal.  The chart
header `chartHeader sched s` hands this list to `ChartUnits.chartOrdinalShift`,
which reads entry `k` as

`residue_k * (ordinal / 2 ^ offset_k.length % 2 ^ width)`,

so entry `k` reads a shifted suffix reduced modulo the output width, not
necessarily an isolated window of its catalog entry's width. This module
verifies a cumulative-offset schedule for a serialized catalog. Identifying
that catalog with the live pivot producer is a separate obligation:

* `PivotCatalog` is the serialized pivot-catalog representation: a list of
  `ChartFraction × Tally` cells whose second component is the bit *width* of the
  chart window the cell controls (`PivotCatalogEntry`).
* `alignCatalog` is the executable scheduling pass: it keeps the catalog order
  and replaces every window width by the cumulative offset of all preceding
  widths (`alignCatalog_getElem`), so the `k`-th emitted coefficient is the
  `k`-th serialized catalog cell and its offset is the concatenation of the
  first `k` widths (`alignCatalog_offset_length`).  `alignCatalogFrom` is the
  same pass with an explicit offset prefix (`alignCatalogFrom_eq_map`,
  `alignCatalog_eq_alignCatalogFrom`).
* `alignCatalog_offset_succ` / `alignCatalog_offset_strictMono` show the emitted
  windows are consecutive, disjoint and non-degenerate.
* `catalogWindowSum` is the digit sum the consecutive offsets read:
  `window_step` is the one-window split, `windowOffsetSum_scale` identifies the
  offset-indexed digit sum with the shrunken catalog digit sum,
  `catalogWindowSum_spec` shows the windows tile the low bits of the row ordinal
  and `catalogWindows_reconstruct` shows they recover it exactly when the total
  width covers the ordinal.
* `alignCatalog_shift_entries` expands the shift actually read by the chart into
  the ordered sum over the catalog cells, with the exact offset of every cell,
  and `pivotCatalogShift_value` is that statement for
  `ChartUnits.chartOrdinalShift` itself.
* `pivotCatalogOfSlots` / `pivotCatalogSchedule` are the bridge from the pivot
  stage's odd-denominator rationals (`PivotOddFraction`), through
  `oddFractionToChartFraction`, into the aligned schedule;
  `pivotCatalogOfSlots_spec` proves the producer condition `PivotCatalogSpec`
  (certified odd denominators, non-degenerate windows) for that bridge.

## Residual producer dependency (not closable at this layer)

What remains is *not* a scheduling question but a data question, and it is now
stated precisely rather than left implicit:

1. The producer step is not yet wired.  `pivotCatalogOfSlots_spec` discharges
   the producer condition `PivotCatalogSpec` for any `PivotCatalogSlots` list
   whose widths are nonzero, but nobody yet *produces* that list: the rational
   coefficient catalog of `generateStageData` (`reduceAddress` /
   `coefficientTable` / `catalogCoefficientStream`) is a `List ℚ`, so the bridge
   must (a) identify those coefficients, in `catalogCoefficientStream` order,
   with the pivot stage's `PivotOddFraction` list (the odd-denominator witnesses
   come from the saturated-basis representation, not from the raw stream), and
   (b) supply one window width per entry — the digit extents of the
   `coefficientRadix` cells.  Neither (a) nor (b) is part of this module.
2. The interface mismatch that forces (1) to be threaded through the *bank*:
   `nativeAttachChartHeader_task`'s producer reads only
   `fork (regime.header i) (childHeader i)`, two fixed headers, so no genuinely
   pivot-dependent schedule can be produced from that bank alone.  A
   pivot-dependent schedule has to be parked in the live bank (as the pivot
   stage already parks the coefficient tree), and the producer has to read it
   from there.
-/

namespace AdaptiveTape.InterchangeNativePivotCatalog

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeNativeChartRegroup
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangePivotHeader

variable {cutoff parameter : ℕ}

/-! ## 1. The serialized pivot catalog -/

/-- One serialized pivot-catalog cell: the chart coefficient words of a pivot
rational (sign bit, numerator word, odd denominator word) together with the bit
width of the chart window that the coefficient controls. -/
abbrev PivotCatalogEntry : Type := ChartFraction × Tally

/-- A serialized pivot catalog, in catalog order. -/
abbrev PivotCatalog : Type := List PivotCatalogEntry

/-- The window widths of a serialized catalog, in catalog order. -/
def catalogWidths (cat : PivotCatalog) : List Tally := cat.map Prod.snd

@[simp] theorem catalogWidths_length (cat : PivotCatalog) :
    (catalogWidths cat).length = cat.length := by
  simp [catalogWidths]

/-- **The scheduling pass**: the coefficients of a serialized pivot catalog, in
catalog order, each tagged with the cumulative offset of all preceding window
widths.  Entry `k` therefore reads the bits `[offset_k, offset_k + width_k)` of
the row ordinal, with `offset_0 = 0`. -/
def alignCatalog : PivotCatalog → ChartCoefficientSchedule
  | [] => []
  | e :: rest => (e.1, []) :: (alignCatalog rest).map (fun r => (r.1, e.2 ++ r.2))

@[simp] theorem alignCatalog_nil : alignCatalog [] = [] := rfl

theorem alignCatalog_cons (e : PivotCatalogEntry) (rest : PivotCatalog) :
    alignCatalog (e :: rest) =
      (e.1, []) :: (alignCatalog rest).map (fun r => (r.1, e.2 ++ r.2)) := rfl

private def alignCatalogStep (p : PivotCatalogEntry × ChartCoefficientSchedule) :
    ChartCoefficientSchedule :=
  (p.1.1, []) :: polyPush (fun (t, r) => (r.1, t ++ r.2)) (p.1.2,p.2)

private theorem alignCatalogStep_poly : Poly alignCatalogStep := by
  have setup : Easy (fun p : PivotCatalogEntry × ChartCoefficientSchedule => (p.1.2,p.2)) := by
    fun_prop
  have emit : Easy (fun p : Tally × PivotCatalogEntry => (p.2.1, p.1 ++ p.2.2)) := by fun_prop
  have spread := Poly.push ([] : Tally) (((false,[],[true]),[]) : PivotCatalogEntry) emit.poly
  have head : Easy (fun p : PivotCatalogEntry × ChartCoefficientSchedule => (p.1.1, ([] : Tally))) := by
    fun_prop
  exact ((head.poly.pair (setup.poly.compose spread)).compose Easy.cons.poly)

private theorem alignCatalog_length_aux (cat : PivotCatalog) :
    (alignCatalog cat).length = cat.length := by
  induction cat with
  | nil => rfl
  | cons e rest ih => simp [alignCatalog_cons, ih]

private theorem alignCatalog_length_le_size (cat : PivotCatalog) : cat.length ≤ size cat := by
  induction cat with
  | nil => simp
  | cons e rest ih => simp only [List.length_cons, size_cons]; omega

private theorem alignCatalog_lift_size (t : Tally) (l : ChartCoefficientSchedule) :
    size (l.map (fun r => (r.1, t ++ r.2))) ≤ size l + l.length * size t := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, size_cons, size_prod, List.length_cons, Nat.succ_mul]
    have h := size_append_right t e.2
    omega

private theorem alignCatalog_size_le (cat : PivotCatalog) :
    size (alignCatalog cat) ≤ (cat.length + 1) * size cat := by
  induction cat with
  | nil => simp
  | cons e rest ih =>
    have h := alignCatalog_lift_size e.2 (alignCatalog rest)
    rw [alignCatalog_length_aux] at h
    simp only [alignCatalog_cons, List.length_cons, size_cons, size_prod, size_nil,
      Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
    omega

private theorem catalogFoldCost_le (a : PivotCatalogEntry → PivotCatalog → ℕ)
    (cat : PivotCatalog) (M E : ℕ)
    (h : ∀ e l, size (e :: l) ≤ M → a e l ≤ E) (hm : size cat ≤ M) :
    Task.foldCost a cat ≤ cat.length * (E + 1) + 1 := by
  induction cat with
  | nil => simp [Task.foldCost]
  | cons e l ih =>
    have he := h e l hm
    have hl := ih (by simp only [size_cons] at hm; omega)
    simp only [Task.foldCost, List.length_cons, Nat.succ_mul]
    omega

/-- The tape fold has a uniform polynomial budget in the serialized catalog
size, including all intermediate schedules, not just its output. -/
theorem alignCatalog_poly : Poly alignCatalog := by
  obtain ⟨stepCost, ⟨d,C,hcost⟩, step⟩ := alignCatalogStep_poly
  let item (_ : Unit) (e : PivotCatalogEntry) := send e
  let state (l : PivotCatalog) (_ : Unit) := send (alignCatalog l)
  let seed (_ : Unit) := send ([] : ChartCoefficientSchedule)
  let a (e : PivotCatalogEntry) (l : PivotCatalog) (_ : Unit) := stepCost (e,alignCatalog l)
  have base : Task (fun _ : {u : Unit // True} => 0) (fun u => seed u.val)
      (fun u => state [] u.val) := Task.self
  have advance : Task (fun p : {s : PivotCatalogEntry × PivotCatalog × Unit // True} =>
      a p.val.1 p.val.2.1 p.val.2.2)
      (fun p => .fork (item p.val.2.2 p.val.1) (state p.val.2.1 p.val.2.2))
      (fun p => state (p.val.1 :: p.val.2.1) p.val.2.2) := by
    refine (step.on (fun p : {s : PivotCatalogEntry × PivotCatalog × Unit // True} =>
      (p.val.1,alignCatalog p.val.2.1))).conform (fun _ => rfl) (fun _ => rfl) ?_
    intro p
    simp only [alignCatalogStep, polyPush, alignCatalog_cons, state]
  have fold := Task.foldRight (p := item) (f := state) (seed := seed)
    (D := fun _ _ => True) (b := fun _ => 0) (a := a) (fun _ _ _ _ => trivial) base advance
  have run := fold.on (fun cat : PivotCatalog => (⟨(cat,()), trivial⟩ : {s : PivotCatalog × Unit // True}))
  have setup := (Task.supply (seed ()) (send : PivotCatalog → Tree)).compose
    (Task.exchange (fun _ : PivotCatalog => seed ()) (send : PivotCatalog → Tree))
  have exec := setup.compose (run.conform (fun _ => rfl)
    (fun cat => by simp only [item,Task.forest_send]) (fun _ => rfl))
  refine ⟨_, ?_, exec⟩
  let U (cat : PivotCatalog) := size cat + (size cat + 1) * size cat + 1
  let E (cat : PivotCatalog) := C * (U cat + 1)^d + size cat
  have ds : Dom (size : PivotCatalog → ℕ) size := Dom.base _
  have du : Dom (size : PivotCatalog → ℕ) U :=
    (ds.add ((ds.add (Dom.const _ 1)).mul ds)).add (Dom.const _ 1)
  have de : Dom (size : PivotCatalog → ℕ) E :=
    ((Dom.const _ C).mul ((du.add (Dom.const _ 1)).pow d)).add ds
  refine ((ds.add (Dom.const _ 1)).add ((ds.mul (de.add (Dom.const _ 1))).add
    (Dom.const _ 1))).mono (fun cat => ?_)
  change 0 + (size (seed ()) + size cat) + (0 + Task.foldCost
    (fun e l => stepCost (e,alignCatalog l) + (send e).count) cat) ≤ _
  have hf := catalogFoldCost_le _ cat (size cat) (E cat) (fun e l h => by
    have hs : size l ≤ size cat := by simp only [size_cons] at h; omega
    have he : size e ≤ size cat := by simp only [size_cons] at h; omega
    have hn := (alignCatalog_length_le_size l).trans hs
    have hb := (alignCatalog_size_le l).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1) hs)
    have hu : size (e,alignCatalog l) ≤ U cat := by
      change size e + size (alignCatalog l) + 1 ≤ U cat
      unfold U
      omega
    change stepCost (e,alignCatalog l) + size e ≤ E cat
    exact Nat.add_le_add ((hcost _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) _))) he) (Nat.le_refl _)
  change Task.foldCost (fun e l => stepCost (e,alignCatalog l) + (send e).count) cat ≤ _ at hf
  have ht := Nat.mul_le_mul_right (E cat+1) (alignCatalog_length_le_size cat)
  have hseed : size (seed ()) = 1 := rfl
  rw [hseed]
  omega

/-- The polynomial aligner as a bounded tape task, with workspace accounting. -/
theorem alignCatalog_bounded : ∃ T : PivotCatalog → ℕ, Dom size T ∧
    BoundedTask T (fun cat => size cat + T cat) send (fun cat => send (alignCatalog cat)) := by
  obtain ⟨T,dom,run⟩ := alignCatalog_poly
  exact ⟨T,dom,BoundedTask.of_time run⟩

@[simp] theorem alignCatalog_length (cat : PivotCatalog) :
    (alignCatalog cat).length = cat.length := alignCatalog_length_aux cat

/-- Membership form of the scheduling pass: the `k`-th emitted entry is the `k`-th
catalog coefficient, tagged with the concatenation of the window widths of the
first `k` catalog cells. -/
theorem alignCatalog_getElem? (cat : PivotCatalog) (k : ℕ) :
    (alignCatalog cat)[k]? =
      (cat[k]?).map (fun e => (e.1, ((catalogWidths cat).take k).flatten)) := by
  induction cat generalizing k with
  | nil => simp [alignCatalog]
  | cons e rest ih =>
    cases k with
    | zero => simp [alignCatalog, catalogWidths]
    | succ j =>
      rw [alignCatalog_cons]
      simp only [List.getElem?_cons_succ, List.getElem?_map]
      rw [ih j]
      simp only [catalogWidths, List.map_cons, List.take_succ_cons, List.flatten_cons]
      cases h : rest[j]? with
      | none => simp
      | some a => simp

/-- **Exact order and offset semantics of the scheduling pass**: the `k`-th
emitted entry is the `k`-th catalog coefficient, and its offset is the
concatenation of the window widths of the first `k` catalog cells. -/
theorem alignCatalog_getElem (cat : PivotCatalog) (k : ℕ) (hk : k < cat.length)
    (h : k < (alignCatalog cat).length) :
    (alignCatalog cat)[k]'h =
      ((cat[k]'hk).1, ((catalogWidths cat).take k).flatten) := by
  have h1 := alignCatalog_getElem? cat k
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hk] at h1
  exact Option.some.inj h1

/-- The offset of entry `k` of the aligned schedule is as long as the sum of the
first `k` window widths: the offsets are the prefix sums of the widths. -/
theorem alignCatalog_offset_length (cat : PivotCatalog) (k : ℕ) (hk : k < cat.length)
    (h : k < (alignCatalog cat).length) :
    ((alignCatalog cat)[k]'h).2.length =
      ((cat.map (fun e => e.2.length)).take k).sum := by
  rw [alignCatalog_getElem cat k hk h]
  simp [catalogWidths, List.length_flatten, List.map_map, Function.comp_def]

/-- The offsets of consecutive entries are nested: the offset of entry `k + 1` is
the offset of entry `k` followed by the window width of cell `k`. -/
theorem alignCatalog_offset_succ (cat : PivotCatalog) (k : ℕ) (hk : k + 1 < cat.length) :
    ((alignCatalog cat)[k + 1]'(by rw [alignCatalog_length]; exact hk)).2 =
      ((alignCatalog cat)[k]'(by rw [alignCatalog_length]; omega)).2 ++ (cat[k]'(by omega)).2 := by
  rw [alignCatalog_getElem cat (k + 1) hk, alignCatalog_getElem cat k (by omega)]
  rw [List.take_succ_eq_append_getElem (l := catalogWidths cat) (i := k)
    (by rw [catalogWidths_length]; omega)]
  simp [catalogWidths]

/-- Windows are non-degenerate: a nonzero cell width makes the offsets strictly
increase, so no two chart windows start at the same bit. -/
theorem alignCatalog_offset_strictMono (cat : PivotCatalog)
    (hw : ∀ e ∈ cat, 0 < e.2.length) (k : ℕ) (hk : k + 1 < cat.length) :
    ((alignCatalog cat)[k]'(by rw [alignCatalog_length]; omega)).2.length <
      ((alignCatalog cat)[k + 1]'(by rw [alignCatalog_length]; exact hk)).2.length := by
  rw [alignCatalog_offset_succ cat k hk, List.length_append]
  have hpos : 0 < (cat[k]'(by omega)).2.length := hw _ (List.getElem_mem (by omega))
  omega

/-! ## 2. Alignment from an offset prefix -/

/-- The scheduling pass with an initial offset prefix (the windows already
emitted before the current catalog). -/
def alignCatalogFrom (pre : Tally) : PivotCatalog → ChartCoefficientSchedule
  | [] => []
  | e :: rest => (e.1, pre) :: alignCatalogFrom (pre ++ e.2) rest

/-- Aligning a catalog from a prefix is aligning it from scratch and then
prepending the prefix to every offset. -/
theorem alignCatalogFrom_eq_map (pre : Tally) (cat : PivotCatalog) :
    alignCatalogFrom pre cat = (alignCatalog cat).map (fun r => (r.1, pre ++ r.2)) := by
  induction cat generalizing pre with
  | nil => rfl
  | cons e rest ih =>
    simp only [alignCatalogFrom, alignCatalog_cons, ih (pre ++ e.2), List.map_cons, List.map_map,
      Function.comp_def, List.append_assoc, List.append_nil]

/-- The scheduling pass of a catalog starts its first window at bit `0`. -/
theorem alignCatalog_eq_alignCatalogFrom (cat : PivotCatalog) :
    alignCatalog cat = alignCatalogFrom [] cat := by
  rw [alignCatalogFrom_eq_map]
  simp

/-! ## 3. The chart windows of the serialized catalog -/

/-- The window step: one window of width `b` at bit offset `b`-aligned splits the
row ordinal in two, so the low window plus the scaled high part is the ordinal
modulo `2 ^ (b + s)`. -/
theorem window_step (n b s : ℕ) :
    n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ s) = n % 2 ^ (b + s) := by
  have hb : 0 < 2 ^ b := Nat.two_pow_pos b
  have hs : 0 < 2 ^ s := Nat.two_pow_pos s
  have h1 : 2 ^ b * (n / 2 ^ b) + n % 2 ^ b = n := Nat.div_add_mod n (2 ^ b)
  have h2 : 2 ^ s * (n / 2 ^ b / 2 ^ s) + n / 2 ^ b % 2 ^ s = n / 2 ^ b :=
    Nat.div_add_mod (n / 2 ^ b) (2 ^ s)
  have hsmall : n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ s) < 2 ^ (b + s) := by
    have hm : n % 2 ^ b + 1 ≤ 2 ^ b := Nat.succ_le_of_lt (Nat.mod_lt n hb)
    have hr : n / 2 ^ b % 2 ^ s + 1 ≤ 2 ^ s := Nat.succ_le_of_lt (Nat.mod_lt _ hs)
    rw [pow_add]
    nlinarith
  have key : n = 2 ^ (b + s) * (n / 2 ^ b / 2 ^ s) +
      (n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ s)) := by
    rw [pow_add]; nlinarith
  have step : (2 ^ (b + s) * (n / 2 ^ b / 2 ^ s) +
      (n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ s))) % 2 ^ (b + s) = n % 2 ^ (b + s) := by
    rw [← key]
  rw [← step, Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall]

/-- Window digit sum of a serialized catalog: the pieces of the row ordinal that
the catalog windows expose, in catalog order.  Cell `k` of width `b` reads the
window `[b_k, b_k + w_k)` of the remaining ordinal. -/
def catalogWindowSum : PivotCatalog → ℕ → ℕ
  | [], _ => 0
  | e :: rest, n =>
      n % 2 ^ e.2.length + 2 ^ e.2.length * catalogWindowSum rest (n / 2 ^ e.2.length)

/-- The window digit sum with the offsets of the cells already emitted carried as
an explicit prefix tally. -/
def windowOffsetSum (pre : Tally) : PivotCatalog → ℕ → ℕ
  | [], _ => 0
  | e :: rest, n =>
      (n / 2 ^ pre.length % 2 ^ e.2.length) * 2 ^ pre.length +
        windowOffsetSum (pre ++ e.2) rest n

/-- **The windows of the catalog are the windows of the aligned schedule**: the
digit sum read off the consecutive offsets is the same object, scaled by the
offset prefix. -/
theorem windowOffsetSum_scale (pre : Tally) (cat : PivotCatalog) (n : ℕ) :
    windowOffsetSum pre cat n =
      2 ^ pre.length * catalogWindowSum cat (n / 2 ^ pre.length) := by
  induction cat generalizing pre n with
  | nil => simp [windowOffsetSum, catalogWindowSum]
  | cons e rest ih =>
    simp only [windowOffsetSum, catalogWindowSum, ih (pre ++ e.2) n, List.length_append, pow_add,
      Nat.div_div_eq_div_mul, Nat.mul_add]
    ring

/-- **The catalog windows tile the low bits of the row ordinal**: their digit sum
is the ordinal truncated to the total window width. -/
theorem catalogWindowSum_spec (cat : PivotCatalog) (n : ℕ) :
    catalogWindowSum cat n = n % 2 ^ (cat.map (fun e => e.2.length)).sum := by
  induction cat generalizing n with
  | nil => simp [catalogWindowSum, Nat.mod_one]
  | cons e rest ih =>
    rw [catalogWindowSum, ih (n / 2 ^ e.2.length), List.map_cons, List.sum_cons]
    exact window_step n e.2.length ((rest.map (fun e => e.2.length)).sum)

/-- The catalog windows plus the leftover high part reconstruct the row ordinal
exactly: no bit of the ordinal is dropped or counted twice. -/
theorem catalogWindows_tile (cat : PivotCatalog) (n : ℕ) :
    catalogWindowSum cat n +
        (n / 2 ^ (cat.map (fun e => e.2.length)).sum) *
          2 ^ (cat.map (fun e => e.2.length)).sum = n := by
  rw [catalogWindowSum_spec, Nat.mul_comm]
  exact Nat.mod_add_div n _

/-- If the total window width covers the ordinal, the catalog windows recover the
ordinal exactly. -/
theorem catalogWindows_reconstruct (cat : PivotCatalog) (n : ℕ)
    (hn : n < 2 ^ (cat.map (fun e => e.2.length)).sum) :
    catalogWindowSum cat n = n := by
  rw [catalogWindowSum_spec, Nat.mod_eq_of_lt hn]

/-! ## 4. The ordered shift entries read by the chart -/

/-- **Exact order/offset expansion of the chart shift**: entry `k` of the aligned
schedule is the `k`-th catalog coefficient, and the chart reads it against the
window that starts at the cumulative offset `offset_k.length`, i.e. at
`((catalogWidths cat).take k).flatten.length`. -/
theorem alignCatalog_shift_entries (w : Tally) (ordinal : Word) (cat : PivotCatalog) :
    (alignCatalog cat).map (fun p : ChartFraction × Tally =>
        value (chartFractionResidue (w, p.1)) *
          (value ordinal / 2 ^ p.2.length % 2 ^ w.length)) =
      List.ofFn (fun k : Fin cat.length =>
        value (chartFractionResidue (w, (cat[k]).1)) *
          (value ordinal / 2 ^ (((catalogWidths cat).take k.val).flatten).length %
            2 ^ w.length)) := by
  refine List.ext_getElem? (fun k => ?_)
  rw [List.getElem?_map, List.getElem?_ofFn, alignCatalog_getElem? cat k]
  cases hk : cat[k]? with
  | none =>
    have hge : ¬ k < cat.length := by
      rw [List.getElem?_eq_none_iff] at hk; omega
    rw [dite_eq_right hge]
    simp only [Option.map_none]
  | some e =>
    obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hk
    have hget : cat[(⟨k, hlt⟩ : Fin cat.length)] = e := by
      simpa using hval
    rw [dite_eq_left hlt, hget]
    simp only [Option.map_some]

/-- **The chart shift of a serialized pivot catalog**, exactly: the signed
rational residues of the catalog cells, in catalog order, each weighted by the
catalog window of the row ordinal that its offset selects. -/
theorem pivotCatalogShift_value (w : Tally) (ordinal : Word) (cat : PivotCatalog) :
    value (chartOrdinalShift (w, ordinal, alignCatalog cat)) =
      (List.ofFn (fun k : Fin cat.length =>
        value (chartFractionResidue (w, (cat[k]).1)) *
          (value ordinal / 2 ^ (((catalogWidths cat).take k.val).flatten).length %
            2 ^ w.length))).sum % 2 ^ w.length := by
  rw [chartOrdinalShift_value, alignCatalog_shift_entries]

/-! ## 5. The bridge from the pivot stage's odd rationals -/

/-- **The producer payload**: the pivot stage's rational coefficients, in order,
each paired with the bit width of the chart window it controls. -/
abbrev PivotCatalogSlots : Type := List (PivotOddFraction × Tally)

/-- The serialized catalog of a pivot slot list: each odd-denominator rational
becomes a certified `ChartFraction` word triple, keeping the order. -/
def pivotCatalogOfSlots (slots : PivotCatalogSlots) : PivotCatalog :=
  slots.map (fun p => (oddFractionToChartFraction p.1, p.2))

@[simp] theorem pivotCatalogOfSlots_length (slots : PivotCatalogSlots) :
    (pivotCatalogOfSlots slots).length = slots.length := by
  simp [pivotCatalogOfSlots]

/-- The producer condition on a serialized catalog: every cell has a certified
odd denominator and a nonzero window width, so `chartFractionResidue` recovers
each coefficient modulo its window and the chart windows are consecutive and
non-degenerate. -/
def PivotCatalogSpec (cat : PivotCatalog) : Prop :=
  (∀ e ∈ cat, value e.1.2.2 % 2 = 1) ∧ ∀ e ∈ cat, 0 < e.2.length

/-- The bridge satisfies the producer condition as soon as the pivot stage emits
one nonzero width per rational. -/
theorem pivotCatalogOfSlots_spec (slots : PivotCatalogSlots)
    (hw : ∀ p ∈ slots, 0 < p.2.length) : PivotCatalogSpec (pivotCatalogOfSlots slots) := by
  constructor
  · intro e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
    exact oddFractionToChartFraction_odd q.1
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hw q hq

/-- The aligned chart coefficient schedule produced from the pivot stage's odd
rationals: catalog order preserved, offsets cumulative. -/
def pivotCatalogSchedule (slots : PivotCatalogSlots) : ChartCoefficientSchedule :=
  alignCatalog (pivotCatalogOfSlots slots)

/-- The windows of the schedule of a pivot slot list are strictly increasing
whenever the emitted widths are nonzero. -/
theorem pivotCatalogSchedule_offsets_strictMono (slots : PivotCatalogSlots)
    (hw : ∀ p ∈ slots, 0 < p.2.length) (k : ℕ)
    (hk : k + 1 < (pivotCatalogSchedule slots).length) :
    ((pivotCatalogSchedule slots)[k]'(by omega)).2.length <
      ((pivotCatalogSchedule slots)[k + 1]'(by omega)).2.length := by
  refine alignCatalog_offset_strictMono (pivotCatalogOfSlots slots) ?_ k ?_
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hw q hq
  · simpa [pivotCatalogSchedule] using hk


end AdaptiveTape.InterchangeNativePivotCatalog

#print axioms AdaptiveTape.InterchangeNativePivotCatalog.alignCatalog_bounded
#print axioms AdaptiveTape.InterchangeNativePivotCatalog.pivotCatalogShift_value
#print axioms AdaptiveTape.InterchangeNativePivotCatalog.alignCatalog_getElem
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
