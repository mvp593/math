/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeWalk
import AdaptiveNativeStrokeEmit
import AdaptiveNativeAstraGatesOrdinal

/-! # Actual `StrokeScript.compile` flattened over `Slice.listing`

For arbitrary `p k n m f`, prime fact, `hp : 2 < p`, program types and
replacement emitter `emitBy`, the flattened replacement gate script
`flattenBy emitBy t = (listing t).flatMap (fun op => emitBy op)` satisfies

* `(flattenBy emitBy t).length ≤ limit * (listing t).length` whenever every
  letter code length is `≤ limit`;
* its exact trace length equals `∑ op ∈ listing t, (Gate.trace (emitBy op)).length`,
  hence `≤ cap * ∑ op ∈ listing t, quote op` under the per-letter cap, and
  the same with `StageScript.cost quote t` after identifying the summed
  quote with that cost (proved here as `sum_quote_listing_eq_cost`);
* its trace (as a list) is exactly
  `(listing t).flatMap (fun op => Gate.trace (emitBy op))`, the
  replacement-emitter analogue of `listing_order` for `Pin.schedule`
  (the latter is deliberately not duplicated; compare `scheduleBy_le`
  for `Pin.schedule` in `slim17/charge`, which charges only that
  `Pin.schedule` traversal).

Instantiating `emitBy` with the actual
`fun op => (StrokeScript.compile hp f op).code` gives, for every op,
`code.length ≤ StrokeScript.limit p k` (the `size` field of `Script`)
and `(Gate.trace code).length ≤ Compiles.cap p k * quote op` (the
`tariff` field), so the flattened actual compiled script over
`Slice.listing t` has length `≤ limit * (listing t).length` and
exact trace tariff `≤ cap * (summed quote)`.

Finally, relating this to the actual record
`Slice.record H i h t X`: each entry of the record is a singleton
(`Singles`, hence `ops = [letter]`), so
`(record …).2.length = ((record …).2.flatMap EntryRow.ops).length`
(`record_entries_length`, via the general `singles_length_eq`).
For arbitrary replacement emit `emitBy` satisfying the per-letter cap,
`flattenBy_tariff_le_cost` bounds the flattened trace by
`cap * cost quote t` with no reference to `Pin.emit`/`Pin.schedule`.
At the actual record, `record_entries_length` identifies the entries length with the
flatMap `ops` length, to which the general arbitrary-emit bounds apply.
All parameters vary; nothing is specialised to a particular `m` or `p`. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeOpFlatten
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout AstraPivot.Physical
open NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Layout
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open OAI.Computability.NearSquareRoot.Interchange.StageScript
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {p k n m f : ℕ} [Fact p.Prime] {E A D : Type}

/-- Flatten a replacement emitter over the literal listing of a program:
concatenate `emitBy op` for every listed op, in listing order.  This is
the general replacement-emit flattening; `Pin.emit` is the instance
recovered by `Slice.order`, not used in the general theorems. -/
def flattenBy (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    List (AstraPivot.Gate p k n m) :=
  (Slice.listing t).flatMap emitBy

theorem length_flattenBy (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (flattenBy emitBy t).length =
      ((Slice.listing t).map (fun op => (emitBy op).length)).sum := by
  simp [flattenBy, List.length_flatMap]

/-- **General replacement-emit length flattening.**  If every letter code
has length `≤ L`, the flattened script over the listing has length
`≤ L * (listing t).length`, for arbitrary program `t`. -/
theorem flattenBy_length_le (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    {L : ℕ} (hL : ∀ op, (emitBy op).length ≤ L)
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (flattenBy emitBy t).length ≤ L * (Slice.listing t).length := by
  rw [length_flattenBy]
  calc ((Slice.listing t).map (fun op => (emitBy op).length)).sum
      ≤ ((Slice.listing t).map (fun _ => L)).sum :=
        List.sum_le_sum (fun op _ => hL op)
    _ = L * (Slice.listing t).length := by
        simp [smul_eq_mul, mul_comm]

/-- Exact trace of a flattened replacement script, as a list. -/
theorem trace_flattenBy (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    AstraPivot.Gate.trace (flattenBy emitBy t) =
      (Slice.listing t).flatMap (fun op => AstraPivot.Gate.trace (emitBy op)) := by
  simp only [flattenBy, AstraPivot.Gate.trace]
  rw [List.flatMap_assoc]

theorem trace_flattenBy_length (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (AstraPivot.Gate.trace (flattenBy emitBy t)).length =
      ((Slice.listing t).map (fun op => (AstraPivot.Gate.trace (emitBy op)).length)).sum := by
  rw [trace_flattenBy, List.length_flatMap]

/-- **General replacement-emit tariff flattening.**  Under the per-letter
cap `trace length ≤ C * quote op`, the exact trace tariff of the
flattened script is `≤ C * (summed quote over the listing)`. -/
theorem flattenBy_tariff_le (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    {C : ℕ} (hcap : ∀ op, (AstraPivot.Gate.trace (emitBy op)).length ≤
      C * AstraPivot.quote op)
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (AstraPivot.Gate.trace (flattenBy emitBy t)).length ≤
      C * ((Slice.listing t).map AstraPivot.quote).sum := by
  rw [trace_flattenBy_length]
  have hmul : C * ((Slice.listing t).map AstraPivot.quote).sum =
      ((Slice.listing t).map (fun op => C * AstraPivot.quote op)).sum := by
    induction (Slice.listing t) with
    | nil => simp
    | cons op l ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [hmul]
  exact List.sum_le_sum (fun op _ => hcap op)

/-- Summed quote over the listing equals the stage-script cost of `t`
(priced by `quote`), by induction on the (table/route/seq) program tree.
This identifies the summed quote in `flattenBy_tariff_le` with
`StageScript.cost AstraPivot.quote t`. -/
theorem sum_quote_listing_eq_cost
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    ((Slice.listing t).map AstraPivot.quote).sum =
      StageScript.cost AstraPivot.quote t := by
  induction t with
  | table => rfl
  | route src move =>
    rw [Slice.listing, List.map_map]
    simp [StageScript.cost_route, Finset.sum_map_toList]
  | seq s1 s2 ih1 ih2 =>
    rw [Slice.listing, List.map_append, List.sum_append, ih1, ih2,
      StageScript.cost_seq]

/-- Tariff of the flattened replacement script bounded by `C` times the
stage-script `cost quote t` — the exact analogue, for the flattened
listing script, of the `Pin.schedule` charge (compare `scheduleBy_le`,
which charges `Pin.schedule`-shaped traversals only). -/
theorem flattenBy_tariff_le_cost
    (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k n m))
    {C : ℕ} (hcap : ∀ op, (AstraPivot.Gate.trace (emitBy op)).length ≤
      C * AstraPivot.quote op)
    (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (AstraPivot.Gate.trace (flattenBy emitBy t)).length ≤
      C * StageScript.cost AstraPivot.quote t := by
  rw [← sum_quote_listing_eq_cost t]
  exact flattenBy_tariff_le emitBy hcap t

section ActualCompile
variable (hp : 2 < p) (ff : ℕ)

/-- The actual compiled code of one op, via `StrokeScript.compile`. -/
def actualCode (op : AstraPivot.Op p k m) : List (AstraPivot.Gate p k (2 ^ ff) m) :=
  (StrokeScript.compile hp ff op).code

theorem actualCode_length_le (op : AstraPivot.Op p k m) :
    (actualCode hp ff op).length ≤ StrokeScript.limit p k :=
  (StrokeScript.compile hp ff op).size

theorem actualCode_tariff_le (op : AstraPivot.Op p k m) :
    (AstraPivot.Gate.trace (actualCode hp ff op)).length ≤
      AstraPivot.Compiles.cap p k * AstraPivot.quote op :=
  (StrokeScript.compile hp ff op).tariff

/-- **Actual compiled flattening over `Slice.listing`.**  The
`StrokeScript.compile` codes flattened over `listing t` have length
`≤ limit p k * (listing t).length`. -/
theorem actual_flatten_length_le (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (flattenBy (actualCode hp ff) t).length ≤
      StrokeScript.limit p k * (Slice.listing t).length :=
  flattenBy_length_le _ (actualCode_length_le hp ff) t

/-- **Actual compiled trace tariff.**  Its exact trace length is
`≤ cap p k * (summed quote over listing t) = cap * cost quote t`. -/
theorem actual_flatten_tariff_le (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (AstraPivot.Gate.trace (flattenBy (actualCode hp ff) t)).length ≤
      AstraPivot.Compiles.cap p k * StageScript.cost AstraPivot.quote t :=
  flattenBy_tariff_le_cost _ (actualCode_tariff_le hp ff) t

theorem actual_flatten_tariff_le_sum (t : StageScript.Program (AstraPivot.Op p k m) E A D) :
    (AstraPivot.Gate.trace (flattenBy (actualCode hp ff) t)).length ≤
      AstraPivot.Compiles.cap p k * ((Slice.listing t).map AstraPivot.quote).sum :=
  flattenBy_tariff_le _ (actualCode_tariff_le hp ff) t

end ActualCompile

section GatesRecord
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
  (i : WidePacket cutoff)
local instance : Fact (NativeFourier.Batch.modulus parameter i).Prime := ⟨(modulus_spec parameter i).1⟩

/-- Length of any `Singles` entry list equals the length of its flatMap
`ops`: each entry is a singleton.  This is the `entries`-length
identity on an actual record, via `Singles`. -/
theorem singles_length_eq (l : List (EntryRow H i)) (hs : Singles H i l) :
    l.length = (l.flatMap EntryRow.ops).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨q, hq⟩ := hs d (List.mem_cons_self ..)
    have hx : d.ops = [q] := congrArg EntryRow.ops hq
    rw [List.flatMap_cons, hx, List.singleton_append, List.length_cons,
      List.length_cons]
    exact congrArg Nat.succ
      (ih (fun a h => hs a (List.mem_cons_of_mem _ h)))

/-- On the actual `Slice.record`, `entries` length equals the flatMap
`ops` length, since the record entries are `Singles`. -/
theorem record_entries_length (h : Handler H i E)
    (t : StageScript.Program (Instr H i) E A D) (X : A → Cell H i) :
    (Slice.record H i h t X).2.length =
      ((Slice.record H i h t X).2.flatMap EntryRow.ops).length :=
  singles_length_eq H i _ (Slice.singles_record H i h t X)

end GatesRecord

#print axioms flattenBy_length_le
#print axioms flattenBy_tariff_le
#print axioms sum_quote_listing_eq_cost
#print axioms flattenBy_tariff_le_cost
#print axioms actual_flatten_length_le
#print axioms actual_flatten_tariff_le
#print axioms singles_length_eq
#print axioms record_entries_length
end
end AdaptiveTape.NativeSite.AstraMint.StrokeOpFlatten
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
