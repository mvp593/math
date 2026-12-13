/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFrame
import ChartBatch

/-!
# The exact spectator-keyed slot chart of the native source-chart stage

`AdaptiveNativeFrame.lean` leaves the front sub-stage
`NativeFrontStages.sourceChart` as data, and `AdaptiveInterchangeFrameExec.lean`
calls it "source chart preparation". This module fixes the *exact shape* of that
chart for one live wide frame and proves the layout facts the stage needs, without
inventing a schedule, without a dyadic count hypothesis, and without dropping any
live geometry.

## The chart shape

* The mathematical chart (`InterchangeCompiledAtlas.Chart`) is indexed by the stage
  label (`Bool × Fin m`) together with the physical description; its *rows* are
  `ChartBatch.ChartRow D A = (Tally × D) × List A`, i.e. one descriptor per row and
  one list of fiber entries per row.
* Physically, the live bank of the slotted child packet is the `Strip` series
  `stock 2 before gap suffix width` of `Loom.Priority`: the five segments `before`,
  `gap`, `suffix` and the two *active* wings `line 2 width` of
  `AdaptivePacketSlice.Slice`. The active (chart) axes are exactly the two wings;
  everything else is the spectator key.

So the slot chart of one live frame is keyed by

`SlotKey s = (Pin s.before × Pin s.gap) × Pin s.suffix`

(`chartAddress`/`chartEquiv` below reassociate a live slot address
`PacketAddress s.child` into `(spectator key, destination wing, source wing)`,
bijectively), one chart *row* per spectator key and destination wing, and the row's
*entries* are the live records at the same spectator key over all source wings.

## What is proved

* `slotChart_factor`: the **exact** row-count factor
  `child.rows.count = spectator.count * (2 ^ width * 2 ^ width)`. The spectator count
  is `room before * room gap * room suffix` (`spectator_count`), so the factor is the
  honest product of the outside strips, not a dyadic coincidence.
* `chart_tab`: the chart enumerates the live bank exactly once, spectator-block by
  spectator-block (`chartRows`), and `chart_live_length` shows the flattened chart
  has precisely as many entries as the live bank.
* `keyBank_complete`: **per spectator key** the chart bank is a *complete* ordinal
  chart bank (`2 ^ width` rows), so `ChartBatch`'s row machinery applies verbatim —
  the dyadic hypothesis of `SourceChartSpec` is discharged here with no assumption.
* `keyBank_admissible` + `nativeChart_ordinal_bounded`: one fixed `ChartBatch`
  program (ordinal row labels carrying the common coefficient schedule, then the
  ordinal row pass) runs per spectator key with explicit work/space, on the live
  records of that key.
* `chartHeader_axes`: the chart's cell width is literally the ninth generated
  `slotWidth` parameter of the **preserved stage header**, and the active bank is
  that cell width times the `reserve + main + reserve` slot count. No live geometry
  and none of the nine stage parameters is dropped: the whole `StageHeader` stays
  parked above the bank (`layoutStageHeader_eq`).
* The coefficient schedule is an input of the chart header (`chartHeader`'s third
  field), supplied by the pivot stage; it is never invented here.
-/

namespace AdaptiveTape.InterchangeNativeChartLayout

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Adic
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptivePacketSlice
open AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

noncomputable section

/-! ## 1. The spectator key and the chart address reassociation -/

/-- The spectator key of a slot chart entry: the three outside strips of the live
bank (`before`, `gap`, `suffix`), in that order. -/
abbrev SlotKey (s : Slice) := (Pin s.before × Pin s.gap) × Pin s.suffix

/-- One active wing of the live bank: the native residue block of an active slot. -/
abbrev Wing (s : Slice) := Block 2 s.width

/-- Reassociate a live slot address `(before, destination, gap, source, suffix)`
into `(spectator key, destination wing, source wing)`. -/
def chartAddress (s : Slice) (x : SlotKey s × (Wing s × Wing s)) : PacketAddress s.child :=
  (x.1.1.1, (x.2.1, (x.1.1.2, (x.2.2, x.1.2))))

/-- The inverse reassociation. -/
def chartAddressInv (s : Slice) (y : PacketAddress s.child) :
    SlotKey s × (Wing s × Wing s) :=
  (((y.1, y.2.2.1), y.2.2.2.2), (y.2.1, y.2.2.2.1))

theorem chartAddress_left_inv (s : Slice) :
    Function.LeftInverse (chartAddressInv s) (chartAddress s) := by
  rintro ⟨⟨⟨b, g⟩, z⟩, ⟨l, r⟩⟩
  rfl

theorem chartAddress_right_inv (s : Slice) :
    Function.RightInverse (chartAddressInv s) (chartAddress s) := by
  rintro ⟨b, l, g, r, z⟩
  rfl

/-- The chart address reassociation is a bijection of the live bank: every chart
cell is exactly one live slot record. This is a pure reassociation of the physical
address, with no data and no order assumption. -/
def chartEquiv (s : Slice) : SlotKey s × (Wing s × Wing s) ≃ PacketAddress s.child :=
  Equiv.ofBijective (chartAddress s)
    ⟨(chartAddress_left_inv s).injective, (chartAddress_right_inv s).surjective⟩

/-! ## 2. The chart series and the exact row-count factor -/

/-- The live spectator series: the three outside strips of the bank. -/
def spectator (s : Slice) : Series (SlotKey s) :=
  ((layout s.before).cart (layout s.gap)).cart (layout s.suffix)

/-- The two active wings of the bank, i.e. the two chart axes. -/
def wings (s : Slice) : Series (Wing s × Wing s) :=
  (Adic.line 2 s.width).cart (Adic.line 2 s.width)

/-- **The chart enumeration of the live slot bank.** Its index type is the
spectator key together with the destination and source wing, and its order is
spectator-major, so the chart bank is one `2 ^ width × 2 ^ width` block per
spectator key. -/
def chart (s : Slice) : Series (SlotKey s × (Wing s × Wing s)) :=
  (spectator s).cart (wings s)

@[simp] theorem room_field (p j : ℕ) : room (field p j) = p ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show field p (j + 1) = p :: field p j from rfl, room_cons, ih, pow_succ, Nat.mul_comm]

/-- One active wing bank has exactly `2 ^ width` records. -/
theorem line_count (w : ℕ) : (Adic.line 2 w).count = 2 ^ w := by
  rw [Adic.line, Dims.space, room_field]

/-- The live child bank, written out in its five segments. -/
theorem rows_count_nested (s : Slice) :
    s.child.rows.count =
      room s.before * (2 ^ s.width * (room s.gap * (2 ^ s.width * room s.suffix))) := by
  show ((layout s.before).cart ((Adic.line 2 s.width).cart
    ((layout s.gap).cart ((Adic.line 2 s.width).cart (layout s.suffix))))).count = _
  simp only [Adic.line, Series.count_cart, Dims.space, room_field]

/-- The spectator series has one entry per choice of outside strips. -/
@[simp] theorem spectator_count (s : Slice) :
    (spectator s).count = (room s.before * room s.gap) * room s.suffix := by
  simp [spectator]

/-- The two chart axes carry `2 ^ width * 2 ^ width` cells. -/
@[simp] theorem wings_count (s : Slice) :
    (wings s).count = 2 ^ s.width * 2 ^ s.width := by
  simp only [wings, Series.count_cart, line_count]

/-- **The exact row-count factor of the source chart.** The live bank has exactly
one record per spectator key and per pair of active wing values. No dyadic
hypothesis is used; the identity is the product formula for the five segments. -/
theorem slotChart_factor (s : Slice) :
    s.child.rows.count = (spectator s).count * (2 ^ s.width * 2 ^ s.width) := by
  rw [rows_count_nested, spectator_count]
  ring

/-- The chart enumerates exactly the live child bank. -/
theorem slotChart_count (s : Slice) : (chart s).count = s.child.rows.count := by
  rw [show (chart s).count = (spectator s).count * (wings s).count from
      Series.count_cart _ _, wings_count, slotChart_factor]

/-! ## 3. The chart rows of one spectator key -/

/-- The chart *entries* of the row labelled by a spectator key and a destination
wing: the live record at every choice of the source wing. -/
def chartEntry {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) (l : Wing s) : List A :=
  (Adic.line 2 s.width).tab (fun r : Wing s => w (chartAddress s (key, (l, r))))

/-- The `2 ^ width` chart rows of one spectator key, one per destination wing. -/
def chartRows {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) : List (List A) :=
  (Adic.line 2 s.width).tab (fun l : Wing s => chartEntry s w key l)

theorem chartEntry_length {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) (l : Wing s) : (chartEntry s w key l).length = 2 ^ s.width := by
  rw [chartEntry, Series.card, line_count]

theorem chartRows_length {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) : (chartRows s w key).length = 2 ^ s.width := by
  rw [chartRows, Series.card, line_count]

/-- Every chart row of a spectator key has exactly `2 ^ width` entries. -/
theorem chartRows_rows {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) : ∀ row ∈ chartRows s w key, row.length = 2 ^ s.width := by
  intro row hrow
  obtain ⟨l, rfl⟩ := (Series.elements (Adic.line 2 s.width)
    (fun l : Wing s => chartEntry s w key l) row).mp hrow
  exact chartEntry_length s w key l

private theorem length_flatten_of_const {A : Type} (l : List (List A)) (n : ℕ)
    (h : ∀ row ∈ l, row.length = n) : l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self,
      ih (fun row hrow => h row (List.mem_cons_of_mem _ hrow))]
    ring

/-- One spectator block of the chart is exactly a `2 ^ width × 2 ^ width`
rectangle of live records. -/
theorem chartBlock_length {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) :
    (chartRows s w key).flatten.length = 2 ^ s.width * 2 ^ s.width := by
  rw [length_flatten_of_const _ _ (chartRows_rows s w key), chartRows_length]

/-- **The chart enumerates the live bank exactly once**, spectator-block by
spectator-block: the flat chart is the concatenation of the per-key blocks. -/
theorem chart_tab {A : Type} (s : Slice) (w : PacketAddress s.child → A) :
    (chart s).tab (fun x => w (chartAddress s x)) =
      ((spectator s).tab (fun key => (chartRows s w key).flatten)).flatten := by
  have hfun : (fun key => (wings s).tab (fun b => w (chartAddress s (key, b))))
      = (fun key => (chartRows s w key).flatten) := by
    funext key
    show ((Adic.line 2 s.width).cart (Adic.line 2 s.width)).tab
        (fun b => w (chartAddress s (key, b))) = (chartRows s w key).flatten
    rw [Series.grouped]
    rfl
  show ((spectator s).cart (wings s)).tab (fun x => w (chartAddress s x)) = _
  rw [Series.grouped]
  exact congrArg List.flatten (congrArg ((spectator s).tab) (funext fun key => congrFun hfun key))

/-- The live slot content of the child bank: each record's native residue row. -/
def nativeResidues (s : Slice) : PacketAddress s.child → List Tally :=
  fun x => (s.child.bits x).map bitTally

/-- The live payload is exactly the residue bank, read through `nativeResidues`. -/
theorem payload_eq_stripe (s : Slice) :
    AdaptivePacketNative.payload s.child =
      stripe s.child.rows (fun x => send (nativeResidues s x)) :=
  AdaptivePacketNative.payload_stripe s.child

/-- The chart carries one live record per live slot: the flattened chart has the
child bank count as its entry count. -/
theorem chart_live_length (s : Slice) :
    ((chart s).tab (fun x => nativeResidues s (chartAddress s x))).length =
      s.child.rows.count := by
  rw [Series.card]
  exact slotChart_count s

/-! ## 4. The complete ordinal chart bank of one spectator key -/

variable (sched : List (ChartFraction × Tally))

/-- The ordinal chart header of a slot: the row ordinals and the width are the
active bank width, and the coefficient schedule is the one supplied by the pivot
stage. -/
def chartHeader (s : Slice) : OrdinalChartHeader :=
  (tally s.width, tally s.width, sched)

@[simp] theorem chartHeader_rowOrdinal (s : Slice) :
    (chartHeader sched s).1.length = s.width := by
  simp [chartHeader]

@[simp] theorem chartHeader_width (s : Slice) :
    (chartHeader sched s).2.1.length = s.width := by
  simp [chartHeader]

/-- **The complete ordinal chart bank of one spectator key**: the common chart
header over the `2 ^ width` chart rows of that key. -/
def keyBank {A : Type} (s : Slice) (w : PacketAddress s.child → A) (key : SlotKey s) :
    OrdinalChartBank A :=
  (chartHeader sched s, chartRows s w key)

/-- **Per spectator key the chart bank is complete**, with no dyadic hypothesis:
the rows of a key are exactly the `2 ^ width` ordinal rows. -/
theorem keyBank_complete {A : Type} (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) :
    (keyBank sched s w key).2.length = 2 ^ (keyBank sched s w key).1.1.length := by
  show (chartRows s w key).length = 2 ^ (chartHeader sched s).1.length
  rw [chartHeader_rowOrdinal, chartRows_length]

/-- The complete-bank index of one spectator key. -/
def keyChart {A : Type} (s : Slice) (w : PacketAddress s.child → A) (key : SlotKey s) :
    {p : OrdinalChartBank A // p.2.length = 2 ^ p.1.1.length} :=
  ⟨keyBank sched s w key, keyBank_complete sched s w key⟩

/-- Declared local work/space of the row-label preparation pass of one key: the
key bank volume plus the row-label budget. -/
def chartPrep {A : Type} [Codec A] (s : Slice) (w : PacketAddress s.child → A)
    (key : SlotKey s) : ℕ :=
  size (keyBank sched s w key) + rowInputBudget Prod.fst (chartHeader sched s)

/-- Declared local work/space of the ordinal row pass of one key. -/
def chartPass {A : Type} [Codec A] (degree : ℕ) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) : ℕ :=
  ((2 * (size (chartHeader sched s) + 1)) ^ degree * (degree.factorial * 2 ^ degree) + 3) *
    size (prepareOrdinalRows (keyBank sched s w key))

/-- The row-label preparation pass (`ChartBatch.prepareOrdinalRows_bounded`) runs
verbatim on one spectator key of the chart. -/
theorem keyBank_prepare_bounded {A : Type} [Codec A] (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    BoundedTask (fun _ : Unit => chartPrep sched s w key)
      (fun _ : Unit => chartPrep sched s w key)
      (fun _ => send (keyBank sched s w key))
      (fun _ => send (prepareOrdinalRows (keyBank sched s w key))) :=
  (prepareOrdinalRows_bounded (A := A)).on (fun _ => keyChart sched s w key)

/-- The chart header of a key fits the declared row shape `2 * (size header + 1)`. -/
theorem keyBank_shape {A : Type} [Codec A] (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    size (keyBank sched s w key).1 + 1 ≤
      (size (chartHeader sched s) + 1) * ((keyBank sched s w key).1.2.1.length + 1) := by
  show size (chartHeader sched s) + 1 ≤
    (size (chartHeader sched s) + 1) * ((chartHeader sched s).2.1.length + 1)
  rw [chartHeader_width, Nat.mul_add, Nat.mul_one]
  exact Nat.le_add_left _ _

/-- Every row of a key bank is dense: it has `2 ^ width` entries. -/
theorem keyBank_dense {A : Type} [Codec A] (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    ∀ row ∈ (keyBank sched s w key).2,
      2 ^ (keyBank sched s w key).1.2.1.length ≤ row.length := by
  intro row hrow
  show 2 ^ (chartHeader sched s).2.1.length ≤ row.length
  rw [chartHeader_width]
  exact (chartRows_rows s w key row hrow).ge

/-- The prepared chart rows of one key are admissible for `ChartBatch`'s ordinal
row pass: every entry row is dense (`2 ^ width ≤ length`) and the row descriptors
fit the declared shape `2 * (size header + 1)`. Proven, not assumed. -/
theorem keyBank_admissible {A : Type} [Codec A] (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    ∀ r ∈ prepareOrdinalRows (keyBank sched s w key),
      2 ^ r.1.1.length ≤ r.2.length ∧
        size r.1 + 1 ≤ (2 * (size (chartHeader sched s) + 1)) * (r.1.1.length + 1) :=
  prepareOrdinalRows_admissible (keyBank sched s w key) _
    (keyBank_shape sched s w key) (keyBank_dense sched s w key)

/-- **One fixed program per spectator key performs the whole source chart**: it
generates the ordinal row labels carrying the common coefficient schedule and
applies the ordinal shift to every row, with the explicit declared work and space
of `chartPrep` and `chartPass`. -/
theorem nativeChart_ordinal_bounded {A : Type} [Codec A] :
    ∃ degree : ℕ, ∀ (s : Slice) (w : PacketAddress s.child → A) (key : SlotKey s),
      BoundedTask (fun _ : Unit => chartPrep sched s w key + chartPass sched degree s w key)
        (fun _ : Unit => max (chartPrep sched s w key) (chartPass sched degree s w key))
        (fun _ => send (keyBank sched s w key))
        (fun _ => send ((prepareOrdinalRows (keyBank sched s w key)).map
          (ChartRow.translate chartOrdinalShift))) := by
  obtain ⟨degree, hdegree⟩ := ordinalChartBank_bounded (A := A)
  refine ⟨degree, fun s w key => ?_⟩
  refine hdegree.on (fun _ : Unit =>
    (⟨⟨keyBank sched s w key, 2 * (size (chartHeader sched s) + 1)⟩,
      keyBank_complete sched s w key, keyBank_admissible sched s w key⟩))

/-! ## 5. The chart axes are the preserved stage header -/

variable {cutoff parameter : ℕ}

/-- The ninth generated stage parameter of a `StageHeader`: the `slotWidth` cell
width. No other part of the header is dropped; the whole header stays parked above
the bank. -/
def stageSlotWidth (H : StageHeader) : Tally := H.2.2.2.2.2.2.2.2.2

theorem stageSlotWidth_mk (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    stageSlotWidth (mkStageHeader parameter G.fragment i) =
      tally (slotWidth i.1.n (G.fragment i) (stageReserve parameter i.1.n)
        (stageArity parameter i.1.n)) := rfl

/-- The active-bank width of the slot view is the generated `slotWidth` cell width
multiplied by the three strips. -/
theorem interchangeSlotView_width (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    (interchangeSlotView parameter p fragment reserve fits).width =
      (reserve + interchangeArity parameter p.n + reserve) *
        slotWidth p.n fragment reserve (interchangeArity parameter p.n) := rfl

theorem slot_width_eq (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    (G.slot i).width =
      (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
        slotWidth i.1.n (G.fragment i) (stageReserve parameter i.1.n) (stageArity parameter i.1.n) :=
  interchangeSlotView_width parameter i.1 (G.fragment i) (stageReserve parameter i.1.n) (G.fits i)

/-- The chart axis length is the generated `slotWidth` cell width times the
`reserve + main + reserve` slot count. -/
theorem chartHeader_length_axis (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    (chartHeader sched (G.slot i)).1.length =
      (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
        (stageSlotWidth (mkStageHeader parameter G.fragment i)).length := by
  rw [chartHeader_rowOrdinal, stageSlotWidth_mk, tally_length]
  exact slot_width_eq G i

/-- **The chart axes are the preserved stage header.** The chart's cell width is
literally the ninth generated `slotWidth` parameter, and the active bank width is
that cell width times the `reserve + main + reserve` slot count; the coefficient
schedule is the third field of the chart header, supplied by the pivot stage. -/
theorem chartHeader_axes (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    (stageSlotWidth (mkStageHeader parameter G.fragment i)).length =
        slotWidth i.1.n (G.fragment i) (stageReserve parameter i.1.n)
          (stageArity parameter i.1.n) ∧
      (chartHeader sched (G.slot i)).1.length =
        (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
          (stageSlotWidth (mkStageHeader parameter G.fragment i)).length :=
  ⟨by rw [stageSlotWidth_mk, tally_length], chartHeader_length_axis sched G i⟩

/-- The parked stage header of the live bank is the generated `mkStageHeader`,
unchanged: the chart sub-stage preserves it. -/
def layoutStageHeader (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : Tree :=
  (G.regime).header i

theorem layoutStageHeader_eq (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    layoutStageHeader G i = send (mkStageHeader parameter G.fragment i) := rfl

/-! ## 6. The source-chart layout of one live frame -/

/-- **The source-chart layout of one live wide frame.** The chart is keyed by the
three outside strips with an exact row-count factor; per spectator key it is a
complete `2 ^ width × 2 ^ width` block of live records; the flat chart carries
exactly one record per live slot; and its axes are the generated `slotWidth`
parameter of the preserved stage header. -/
theorem nativeChart_layout (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    -- exact row-count factor with spectators
    (G.slot i).child.rows.count =
        (spectator (G.slot i)).count * (2 ^ (G.slot i).width * 2 ^ (G.slot i).width) ∧
      -- the spectator count is the product of the three outside strips
      (spectator (G.slot i)).count =
        (room (G.slot i).before * room (G.slot i).gap) * room (G.slot i).suffix ∧
      -- every spectator key is a complete dyadic block of rows and entries
      (∀ key : SlotKey (G.slot i),
        (chartRows (G.slot i) (nativeResidues (G.slot i)) key).length =
            2 ^ (G.slot i).width ∧
          ∀ row ∈ chartRows (G.slot i) (nativeResidues (G.slot i)) key,
            row.length = 2 ^ (G.slot i).width) ∧
      -- the chart carries exactly one live record per live slot
      ((chart (G.slot i)).tab
          (fun x => nativeResidues (G.slot i) (chartAddress (G.slot i) x))).length =
        (G.slot i).child.rows.count ∧
      -- the live payload is the residue bank of the same addresses
      AdaptivePacketNative.payload (G.slot i).child =
        stripe (G.slot i).child.rows
          (fun x => send (nativeResidues (G.slot i) x)) ∧
      -- the axis is the generated slot width of the preserved stage header
      (chartHeader sched (G.slot i)).1.length =
        (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
          (stageSlotWidth (mkStageHeader parameter G.fragment i)).length :=
  ⟨slotChart_factor (G.slot i),
    spectator_count (G.slot i),
    fun _ => ⟨chartRows_length _ _ _, chartRows_rows _ _ _⟩,
    chart_live_length (G.slot i),
    payload_eq_stripe (G.slot i),
    chartHeader_length_axis sched G i⟩

end

end AdaptiveTape.InterchangeNativeChartLayout
/-! ## Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeChartLayout.chartEquiv
#print axioms AdaptiveTape.InterchangeNativeChartLayout.slotChart_factor
#print axioms AdaptiveTape.InterchangeNativeChartLayout.spectator_count
#print axioms AdaptiveTape.InterchangeNativeChartLayout.slotChart_count
#print axioms AdaptiveTape.InterchangeNativeChartLayout.chartBlock_length
#print axioms AdaptiveTape.InterchangeNativeChartLayout.chart_tab
#print axioms AdaptiveTape.InterchangeNativeChartLayout.chart_live_length
#print axioms AdaptiveTape.InterchangeNativeChartLayout.keyBank_complete
#print axioms AdaptiveTape.InterchangeNativeChartLayout.keyBank_prepare_bounded
#print axioms AdaptiveTape.InterchangeNativeChartLayout.keyBank_admissible
#print axioms AdaptiveTape.InterchangeNativeChartLayout.nativeChart_ordinal_bounded
#print axioms AdaptiveTape.InterchangeNativeChartLayout.chartHeader_length_axis
#print axioms AdaptiveTape.InterchangeNativeChartLayout.chartHeader_axes
#print axioms AdaptiveTape.InterchangeNativeChartLayout.layoutStageHeader_eq
#print axioms AdaptiveTape.InterchangeNativeChartLayout.nativeChart_layout
#print axioms AdaptiveTape.InterchangeNativeChartLayout.payload_eq_stripe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
