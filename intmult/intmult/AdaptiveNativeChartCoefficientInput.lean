/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartFront
import AdaptiveNativeMaskLiveCatalogSeam

/-! Read a single row-clear coefficient schedule from the native headers and an
addressed mask record. The record and its active-key tally are additional input
wires: this is not a header-only `CoefficientProducer`. -/

namespace AdaptiveTape.InterchangeNativeChartCoefficientInput

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeMaskLiveClearBatch
open AdaptiveTape.InterchangeNativeMaskLiveClearWords
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam
open AdaptiveTape.InterchangeNativePivotCatalog
open AdaptiveTape.InterchangeNativeChartRegroup

/-- The two live headers, active key count, and one mask record. -/
abbrev Input := (StageHeader × Header) × (Tally × List Bool)

/-- Read the chart modulus from the child, label count from the parent, and
active key count and mask from the addressed record. -/
def prepare (x : Input) : Tally × ClearBatchInput :=
  (x.1.2.1, ((x.1.1.2.2.2.2.2.2.1, x.2.1), x.2.2))

theorem prepare_easy : Easy prepare := by
  unfold prepare
  fun_prop

/-- Pack the physical headers over the actual addressed record; no coefficients
are present in this encoding. -/
def liveInput {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (keys : Tally) (mask : List Bool) : Input :=
  ((mkStageHeader parameter G.fragment i,
    (tally (G.slot i).width, shape (G.slot i).before, shape (G.slot i).gap,
      shape (G.slot i).suffix)), (keys, mask))

theorem liveInput_wire {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (keys : Tally) (mask : List Bool) :
    send (liveInput G i keys mask) =
      .fork (.fork (G.regime.header i) (G.childHeader i)) (send (keys, mask)) := rfl

theorem prepare_liveInput {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (keys : Tally) (mask : List Bool) :
    prepare (liveInput G i keys mask) =
      (tally (G.slot i).width, ((tally (stageLabelCount parameter i.1.n), keys), mask)) := rfl

/-- Serialize the row half of a clear batch; keep the variable modulus on tape. -/
def rowChart (p : Tally × (ClearBatchOut × ClearBatchOut)) : Tally × ChartBatch :=
  (p.1, chartOfBatch p.2.1)

theorem rowChart_poly : Poly rowChart := by
  unfold rowChart
  have h : Easy (fun p : Tally × (ClearBatchOut × ClearBatchOut) => p.2.1) := by fun_prop
  exact Easy.fst.poly.pair (h.poly.compose chartOfBatch_poly)

/-- Unlike the fixed-modulus catalog task, this catalog serializer reads the
modulus supplied by the preceding child-header read. -/
def readCatalog (p : Tally × ChartBatch) : PivotCatalog := catalogOfChart p.1 p.2

theorem readCatalog_poly : Poly readCatalog := by
  have prep : Easy (fun p : Tally × ChartBatch => (p.2.2.2, p.1)) := by fun_prop
  have args : Poly (fun p : Tally × ChartBatch => ((p.2.2.2, p.1), pairOfChart p.2)) :=
    prep.poly.pair (Easy.snd.poly.compose pairOfChart_poly)
  have cat := args.compose
    (Poly.push (([] : List Bool), ([] : Tally)) (false, ([] : List Bool)) chartCell_poly)
  have eq (w : Tally) : chartCellWidth w = w := by
    change tally w.length = w
    exact (InterchangeNativeMaskLiveFused.tally_length_eq w)
  convert cat using 1
  funext p
  simp only [readCatalog, catalogOfChart, eq]

/-- A single row-clear schedule, not the complete frame pivot schedule. -/
def rowSchedule (x : Input) : ChartCoefficientSchedule :=
  scheduleOfChart (prepare x).1 (chartOfBatch (clearWordPairStaged (prepare x).2).1)

/-- One command composes the header adapter, shared scan/pivot/key clear pass,
row conversion, variable-modulus catalog serialization and offset alignment. -/
theorem rowSchedule_bounded : ∃ t u : Input → ℕ,
    BoundedTask t u send (send ∘ rowSchedule) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, clear⟩ := clearWordPairStaged_composed
  obtain ⟨_, _, chart⟩ := poly_bounded rowChart_poly
  obtain ⟨_, _, catalog⟩ := poly_bounded readCatalog_poly
  obtain ⟨_, _, align⟩ := alignCatalog_bounded
  let batch (x : Input) := ((prepare x).1, clearWordPairStaged (prepare x).2)
  have start := BoundedTask.of_time prepare_easy
  have clear' := (clear.on (fun x : Input => (prepare x).2)).right (fun x => send (prepare x).1)
  have finish := (((start.compose clear').compose (chart.on batch)).compose
    (catalog.on (rowChart ∘ batch))).compose (align.on (readCatalog ∘ rowChart ∘ batch))
  exact ⟨_, _, finish⟩

/-- The scan and clear commands receive the existing live batch input if the
stage's matrix dimension agrees with the label tally. This is separate from
identifying which addressed record and key count belong to the chart. -/
theorem prepare_batchLive {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (a : PacketAddress (G.slot i).child) (r k : ℕ)
    (labels : stageLabelCount parameter i.1.n = r + 1) :
    prepare (liveInput G i (tally k) ((G.slot i).child.bits a)) =
      (tally (G.slot i).width, batchLive (G.slot i).child a r k) := by
  rw [prepare_liveInput, labels]
  rfl

/-- The schedule contains the previously audited `clearRowWords` coefficients,
not caller-supplied fractions. The window allocation is the catalog seam's
child-modulus allocation, not an identification with the frame pivot stream. -/
theorem rowSchedule_batchLive {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (a : PacketAddress (G.slot i).child) (r k : ℕ)
    (labels : stageLabelCount parameter i.1.n = r + 1) :
    rowSchedule (liveInput G i (tally k) ((G.slot i).child.bits a)) =
      scheduleOfChart (tally (G.slot i).width)
        (chartOfBatch (clearRowWords (batchLive (G.slot i).child a r k))) := by
  unfold rowSchedule
  rw [prepare_batchLive G i a r k labels, clearWordPairStaged_fst]

/-- Physical adapter theorem on addressed child records. The additional record
wire is explicit in the input; no packet mask is reconstructed from metadata. -/
theorem liveRowSchedule_bounded {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    let I := (i : WidePacket cutoff) × (Tally × PacketAddress (G.slot i).child)
    ∃ t u : I → ℕ, BoundedTask t u
      (fun p => .fork (.fork (G.regime.header p.1) (G.childHeader p.1))
        (send (p.2.1, (G.slot p.1).child.bits p.2.2)))
      (fun p => send (rowSchedule (liveInput G p.1 p.2.1 ((G.slot p.1).child.bits p.2.2)))) := by
  intro I
  obtain ⟨t, u, run⟩ := rowSchedule_bounded
  let x (p : I) := liveInput G p.1 p.2.1 ((G.slot p.1).child.bits p.2.2)
  exact ⟨t ∘ x, u ∘ x, (run.on x).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => liveInput_wire G p.1 p.2.1 ((G.slot p.1).child.bits p.2.2)) (fun _ => rfl)⟩

end AdaptiveTape.InterchangeNativeChartCoefficientInput

#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.prepare_easy
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.liveInput_wire
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.prepare_liveInput
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.readCatalog_poly
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.rowSchedule_bounded
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.prepare_batchLive
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.liveRowSchedule_bounded
#print axioms AdaptiveTape.InterchangeNativeChartCoefficientInput.rowSchedule_batchLive
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
