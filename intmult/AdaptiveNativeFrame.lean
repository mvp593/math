/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeFrameExec
import AdaptiveInterchangePivotHeader

/-!
# Concrete native wide frame: physical bank split and the compiled child list

`AdaptiveInterchangeFrameExec.lean` compiles the five-stage main-slot pipeline into
one fixed `Cmd` body as soon as the stage data `WideStageData` is supplied, and
`AdaptiveInterchangePivotHeader.lean` supplies the concrete stage header
(`packetHeader`, `stageRegime`, `prepareHeader`), the concrete pivot star batch with
coefficient-table delivery (`buildPivotStage`) and the concrete destination-chart
undo / main-slot restore (`buildDestChartRestore`). This module closes the gap that
can be closed from those two files alone.

* `NativeGeometry` bundles the per-frame slot geometry: the fragment length, its
  `Staff.Realizes` certificate in the packet-description regime, and the fit proof
  against the packet width. From it we derive the concrete stage regime, the reserve
  length `stageReserve`, the slot view, the slot-view input, the slot-view child
  header and row bank, and hence the exact `WideStageData`
  header/layout/geometry/`prepareHeader` fields.
* `NativeGeometry.bankSplit` is the **physical bank split**: a genuine
  `BoundedTask` - an `Easy`-costed reassociation of the parked header pair over the
  row bank - whose input is exactly the slot-view output
  `.fork header (AdaptivePacketNative.input child)` and whose output is the live
  main-slot bank `.fork (.fork header childHeader) rows`. It emits no recursive
  calls, so `WideStageData.bankSplit` is discharged with no data assumption.
* `NativeFrame` assembles this with `buildPivotStage` / `buildDestChartRestore`
  (via the two connect equations those need) into a `WideStageData`, hence into a
  `CompiledWideFrame` **with an actual emitted child list**. The exact child list,
  its strict width descent, and the resulting `AdaptiveTape.InterchangeFrameExec.PacketFrames` recursion contract of
  `AdaptiveInterchangeFrameExec.lean` are proven here.

Residual (not closable at this layer, and not interface slack): the two front
sub-stages `sourceChart` and `predictorRepair` (`NativeFrontStages`), and the two
data specifications `PivotBatchSpec` / `DestChartSpec`, whose chart fibers,
rectangle sums, predictor tables and spectral-repair masks are the mathematical
content of the interchange carried by the companion chart / predictor modules.
-/

namespace AdaptiveTape.InterchangeNativeFrame

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader

noncomputable section

/-! ## 1. The physical reassociation `header (child rows) ↦ (header child) rows` -/

/-- Reassociate `header (childHeader rows)` into the parked pair
`(header childHeader) rows`. -/
def assocTriple (x : Tree × (Tree × Tree)) : (Tree × Tree) × Tree :=
  ((x.1, x.2.1), x.2.2)

/-- The reassociation is a linear-time (hence `Easy`) physical procedure. -/
theorem assocTriple_easy : Easy assocTriple := by
  have hfst : Easy (fun x : Tree × (Tree × Tree) => x.1) :=
    Easy.fst (X := Tree) (Y := Tree × Tree)
  have hsnd : Easy (fun x : Tree × (Tree × Tree) => x.2) :=
    Easy.snd (X := Tree) (Y := Tree × Tree)
  have h21 : Easy (fun x : Tree × (Tree × Tree) => x.2.1) :=
    hsnd.compose (Easy.fst (X := Tree) (Y := Tree))
  have h22 : Easy (fun x : Tree × (Tree × Tree) => x.2.2) :=
    hsnd.compose (Easy.snd (X := Tree) (Y := Tree))
  have hA : Easy (fun x : Tree × (Tree × Tree) => (x.1, x.2.1)) := Easy.pair hfst h21
  have hB : Easy (fun x : Tree × (Tree × Tree) => ((x.1, x.2.1), x.2.2)) := Easy.pair hA h22
  exact hB

/-! ## 2. Concrete slot geometry of one wide-width frame -/

/-- Per-frame slot geometry: the fragment length together with its realizability in
the packet-description regime and its fit proof against the packet width. -/
structure NativeGeometry (cutoff parameter : ℕ) where
  /-- Fragment (front block) length of the slot view. -/
  fragment : WidePacket cutoff → ℕ
  /-- The fragment length is computed from the packet description. -/
  realizes : Staff.Realizes (descRegime cutoff) fragment
  /-- The fragment fits inside the packet. -/
  fits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n

namespace NativeGeometry

variable {cutoff parameter : ℕ}

/-- A fragment-free slot layout. The remainder after the whole slots is still
handled by the physical direct edge stage. -/
def zeroFragment (cutoff parameter : ℕ) : NativeGeometry cutoff parameter where
  fragment := fun _ => 0
  realizes := Staff.Realizes.fix 0
  fits := fun i => Nat.zero_le i.1.n

/-- The concrete stage regime of the frame. -/
def regime (G : NativeGeometry cutoff parameter) : Strip.Regime (WidePacket cutoff) :=
  stageRegime cutoff parameter G.fragment G.realizes

/-- The concrete reserve length of the frame. -/
def reserve (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : ℕ :=
  stageReserve parameter i.1.n

/-- The main-slot slice view of the packet. -/
def slot (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    AdaptivePacketSlice.Slice :=
  slotSlice parameter i.1 (G.fragment i) (reserve G i) (G.fits i)

/-- Binary description of the slotted child packet. -/
def childHeader (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : Tree :=
  (slot G i).child.description

/-- Native residue row bank of the slotted child packet. -/
def rows (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : Tree :=
  AdaptivePacketNative.payload (slot G i).child

/-- The slot-view output: the stage header parked over the native child input. -/
def slotInput (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : Tree :=
  .fork ((regime G).header i) (AdaptivePacketNative.input (slot G i).child)

/-- The live main-slot bank: the stage header and the child header parked above the
native residue row bank. -/
def bankInit (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) : Tree :=
  .fork (.fork ((regime G).header i) (childHeader G i)) (rows G i)

/-- The split triple `(header, child header, row bank)` of the slot view. -/
def splitTriple (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    Tree × (Tree × Tree) :=
  ((regime G).header i, (childHeader G i, rows G i))

/-- The slot-view output is literally the encoding of the split triple. -/
theorem slotInput_eq (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    slotInput G i = send (splitTriple G i) := rfl

/-- The live bank is literally the reassociated split triple. -/
theorem bankInit_eq (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff) :
    bankInit G i = send (assocTriple (splitTriple G i)) := rfl

/-! ## 3. The physical bank split -/

/-- The physical bank split as a bounded task: it costs the size of the split triple
and returns the reassociated live bank. -/
theorem bankSplit_task (G : NativeGeometry cutoff parameter) :
    BoundedTask (fun i : WidePacket cutoff => size (splitTriple G i))
      (fun i : WidePacket cutoff => (send (splitTriple G i)).count + size (splitTriple G i))
      (fun i => send (splitTriple G i))
      (fun i => send (assocTriple (splitTriple G i))) :=
  (BoundedTask.of_time assocTriple_easy).on (splitTriple G)

/-- The physical bank split stage: from the slot-view output to the live main-slot
bank. It emits no recursive calls. -/
def bankSplit (G : NativeGeometry cutoff parameter) :
    FrameStage (WidePacket cutoff) (fun i => slotInput G i) (fun i => bankInit G i) :=
  FrameStage.castOutput (fun i => (bankInit_eq G i).symm)
    (FrameStage.castInput (fun i => slotInput_eq G i)
      (FrameStage.ofBoundedTask (bankSplit_task G)))

/-- The bank split emits no recursive calls. -/
theorem bankSplit_calls (G : NativeGeometry cutoff parameter) :
    (bankSplit G).calls = fun _ => [] := rfl

end NativeGeometry

/-! ## 4. The front (chart / predictor) sub-stages, as data -/

/-- The source-chart and predictor/repair sub-stages of the main-slot pipeline,
starting from the live bank. These carry the physical chart preparation and the
pencil/Hermite predictor with spectral repair; their mathematical content (chart
fibers, rectangle sums, predictor tables, repair masks) is not determined by the
checked stage generator, so they enter as data. -/
structure NativeFrontStages {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) where
  afterSourceChart : WidePacket cutoff → Tree
  afterPredictorRepair : WidePacket cutoff → Tree
  /-- Sub-stage 2: source chart preparation. -/
  sourceChart : FrameStage (WidePacket cutoff) (fun i => G.bankInit i) afterSourceChart
  /-- Sub-stage 3: pencil / Hermite predictor and spectral repair. -/
  predictorRepair : FrameStage (WidePacket cutoff) afterSourceChart afterPredictorRepair

/-! ## 5. Assembly into a `WideStageData` and into a compiled frame -/

/-- Complete data of one concrete wide-width native frame. -/
structure NativeFrame where
  cutoff : ℕ
  parameter : ℕ
  geometry : NativeGeometry cutoff parameter
  front : NativeFrontStages geometry
  pivotSpec : PivotBatchSpec cutoff parameter geometry.fragment geometry.realizes
  destSpec : DestChartSpec cutoff parameter geometry.fragment geometry.fits
  /-- The predictor/repair output is the pivot source, header parked on stack 1. -/
  connect : front.afterPredictorRepair =
    fun i => .fork (geometry.regime.header i) (pivotSpec.source i)
  /-- The pivot delivery output is the destination-chart input pair. -/
  deliver : ∀ i : WidePacket cutoff,
    pivotSpec.afterPivotDelivery i = send (destSpec.fibers i, destSpec.zeroQuery i)

namespace NativeFrame

variable (F : NativeFrame)

/-- The concrete `WideStageData` of one wide-width native frame: stage regime, stage
header, layout/geometry data, the stage-header generator, the physical bank split and
the pivot/restore wiring are all concrete. -/
def base : WideStageData where
  cutoff := F.cutoff
  parameter := F.parameter
  regime := F.geometry.regime
  header := packetHeader
  layout := fun _ => rfl
  fragment := F.geometry.fragment
  reserve := fun i => F.geometry.reserve i
  fragmentFits := F.geometry.fits
  geometry := stageRegime_geometry F.cutoff F.parameter F.geometry.fragment F.geometry.realizes
  headerWork := stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes
  headerSpace := stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes
  prepareHeader := prepareHeader F.cutoff F.parameter F.geometry.fragment F.geometry.realizes
  bankInit := fun i => F.geometry.bankInit i
  afterSourceChart := F.front.afterSourceChart
  afterPredictorRepair := F.front.afterPredictorRepair
  afterPivotDelivery := F.pivotSpec.afterPivotDelivery
  bankSplit := F.geometry.bankSplit
  sourceChart := F.front.sourceChart
  predictorRepair := F.front.predictorRepair
  pivotStage := FrameStage.castInput (fun i => congrFun F.connect i)
    (buildPivotStage F.pivotSpec)
  destChartRestore := FrameStage.castInput F.deliver (buildDestChartRestore F.destSpec)
  rectP := 3
  rectPrime := by norm_num
  rectCoefficients := fun _ => ((false, [true]), (false, [true]), (false, [false, true]),
      [(false, [true]), (false, [true])], [(false, [true])])
  rectCoefficientsWork := fun i => (i.1.description).count
  rectCoefficientsSpace := fun i => (i.1.description).count + (i.1.description).count
  rectCoefficientsBounded := BoundedTask.of_time (Task.const _ _)
  rectShiftsPositive := fun _ => by decide
  rectClocksPositive := fun _ => by decide
  rectParams := fun i => mkStageParams F.parameter i.1.n (F.geometry.fragment i)
  rectLabelsPositive := fun i => by
    show 0 < (mkStageParams F.parameter i.1.n (F.geometry.fragment i)).2.2.2.2.2.1.length
    simp only [mkStageParams, tally_length]
    show 0 < stageLabelCount _ _
    unfold stageLabelCount stageAlphabet
    positivity
  rectRoot := fun _ => by decide
  rectPrimitive := fun _ j hj1 hj2 => by
    have hj : j = 1 := by
      have h2 : j < 2 := hj2
      omega
    subst hj
    decide

/-- The compiled wide-width native frame, with its exact emitted child list. -/
def compiled : CompiledWideFrame F.cutoff := compileWideFrame F.base

/-! ### 5.1 Exact child list of each assembled stage -/

/-- The bank split contributes no child calls. -/
theorem base_bankSplit_calls : F.base.bankSplit.calls = fun _ => [] := rfl

theorem base_sourceChart_calls : F.base.sourceChart.calls = F.front.sourceChart.calls := rfl

theorem base_predictorRepair_calls :
    F.base.predictorRepair.calls = F.front.predictorRepair.calls := rfl

theorem base_destChartRestore_calls : F.base.destChartRestore.calls = fun _ => [] := rfl

/-- The pivot stage emits exactly the pivot-star batch. -/
theorem base_pivotStage_calls : F.base.pivotStage.calls = F.pivotSpec.uses := by
  have h : F.base.pivotStage.calls = (buildPivotStage F.pivotSpec).calls := rfl
  rw [h]
  exact buildPivotStage_calls F.pivotSpec

/-! ### 5.2 The emitted child list of the compiled frame -/

/-- The emitted child list of the compiled frame: source chart, predictor/repair and
the pivot star batch, followed by the `2 * reserve` reserve calls. -/
theorem compiled_calls (p : Packet) (hp : F.cutoff < p.n) :
    F.compiled.calls p =
      (F.front.sourceChart.calls ⟨p, hp⟩ ++
          (F.front.predictorRepair.calls ⟨p, hp⟩ ++ F.pivotSpec.uses ⟨p, hp⟩)) ++
        reserveCalls F.base ⟨p, hp⟩ := by
  have h := compileWideFrame_calls_eq F.base p hp
  rw [base_bankSplit_calls F, base_sourceChart_calls F, base_predictorRepair_calls F,
    base_pivotStage_calls F, base_destChartRestore_calls F] at h
  simp only [List.nil_append, List.append_nil] at h
  exact h

/-- The pivot contribution to the emitted main list contracts by the full slot
arity, not merely by a strict width decrease. -/
theorem pivotUses_contract (i : WidePacket F.cutoff) :
    ∀ q ∈ F.pivotSpec.uses i, q.n * interchangeArity F.parameter i.1.n ≤ i.1.n := by
  intro q hq
  apply buildPivotStage_calls_contract F.pivotSpec i q
  rwa [buildPivotStage_calls]

/-- Only the two front stages need separate contraction certificates; the
bank split and restoration emit no children, and the pivot batch contracts
by construction. -/
theorem compiled_main_contract (i : WidePacket F.cutoff)
    (hSource : ∀ q ∈ F.front.sourceChart.calls i,
      q.n * interchangeArity F.parameter i.1.n ≤ i.1.n)
    (hPred : ∀ q ∈ F.front.predictorRepair.calls i,
      q.n * interchangeArity F.parameter i.1.n ≤ i.1.n) :
    ∀ q ∈ F.front.sourceChart.calls i ++
      (F.front.predictorRepair.calls i ++ F.pivotSpec.uses i),
      q.n * interchangeArity F.parameter i.1.n ≤ i.1.n := by
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with h | h | h
  · exact hSource q h
  · exact hPred q h
  · exact F.pivotUses_contract i q h

/-- Strict width descent of every emitted child above the adaptive cutoff. -/
theorem compiled_smaller (hcut : adaptiveCutoffAt F.parameter ≤ F.cutoff + 1)
    (hSource : ∀ i : WidePacket F.cutoff,
      ∀ q ∈ F.front.sourceChart.calls i, q.n < i.1.n)
    (hPred : ∀ i : WidePacket F.cutoff,
      ∀ q ∈ F.front.predictorRepair.calls i, q.n < i.1.n) :
    ∀ p, F.cutoff < p.n → ∀ q ∈ F.compiled.calls p, q.n < p.n := by
  refine compileWideFrame_smaller F.base ?_ ?_ ?_ ?_ ?_
  · intro i q hq
    rw [base_bankSplit_calls F] at hq
    simp at hq
  · intro i q hq
    rw [base_sourceChart_calls F] at hq
    exact hSource i q hq
  · intro i q hq
    rw [base_predictorRepair_calls F] at hq
    exact hPred i q hq
  · intro i q hq
    apply buildPivotStage_calls_smaller hcut F.pivotSpec i q
    rw [buildPivotStage_calls]
    rwa [base_pivotStage_calls F] at hq
  · intro i q hq
    rw [base_destChartRestore_calls F] at hq
    simp at hq

/-- The compiled frame is a recursive `AdaptiveTape.InterchangeFrameExec.PacketFrames` family: uniform local-cost
constant, explicit ledger functions, and child peaks. -/
theorem compiled_toPacketFrames (hcut : adaptiveCutoffAt F.parameter ≤ F.cutoff + 1)
    (hSource : ∀ i : WidePacket F.cutoff,
      ∀ q ∈ F.front.sourceChart.calls i, q.n < i.1.n)
    (hPred : ∀ i : WidePacket F.cutoff,
      ∀ q ∈ F.front.predictorRepair.calls i, q.n < i.1.n) :
    ∃ (A : ℕ) (f : AdaptiveTape.InterchangeFrameExec.PacketFrames),
      f.calls = (fun p => if F.cutoff < p.n then F.compiled.calls p else []) ∧
      (∀ p, f.time p ≤
        A * (AdaptivePacketDirect.volume p + 1) +
          (if F.cutoff < p.n then F.compiled.work p else 0) +
          ((f.calls p).map f.time).sum) ∧
      (∀ p, AdaptiveTape.InterchangeFrameExec.PacketFrames.arena f p ≤
        A * (AdaptivePacketDirect.volume p + 1) +
          (if F.cutoff < p.n then
            max (F.compiled.cells p) (F.compiled.stack p) else 0) +
          InterchangeSpace.childPeak (AdaptiveTape.InterchangeFrameExec.PacketFrames.arena f) (f.calls p)) :=
  CompiledWideFrame.toPacketFrames F.compiled (compiled_smaller F hcut hSource hPred)

/-! ### 5.3 The reserve child list -/

/-- The reserve child list: exactly `2 * reserve` calls, all of width `slotWidth`. -/
theorem base_reserveCalls_length_width (i : WidePacket F.cutoff) :
    (reserveCalls F.base i).length = 2 * F.geometry.reserve i ∧
      ∀ q ∈ reserveCalls F.base i,
        q.n = slotWidth i.1.n (F.geometry.fragment i) (F.geometry.reserve i)
          (interchangeArity F.parameter i.1.n) :=
  reserveCalls_length_width F.base i

/-- Every reserve child is strictly narrower than its parent. -/
theorem base_reserveCalls_smaller (i : WidePacket F.cutoff) (hPos : 0 < i.1.n) :
    ∀ q ∈ reserveCalls F.base i, q.n < i.1.n :=
  reserveCalls_smaller F.base i hPos

/-- Every reserve child has volume bounded by a uniform multiple of the parent. -/
theorem base_reserveCalls_volume :
    ∃ C : ℕ, ∀ (i : WidePacket F.cutoff), ∀ q ∈ reserveCalls F.base i,
      AdaptivePacketDirect.volume q + 1 ≤
        C * (AdaptivePacketDirect.volume i.1 + 1) :=
  reserveCalls_volume F.base

end NativeFrame

/-! ## 6. Fragment choice on the sharp path

The fragment (leading block of the slot view) is deliberately left as data in
`NativeGeometry`. The fragment-free instance `NativeGeometry.zeroFragment`
leaves just the trailing remainder to the direct edge stage. Its costs still
need to be included in the frame's ordinary-work certificate. -/

#print axioms assocTriple_easy
#print axioms NativeGeometry.bankSplit_task
#print axioms NativeGeometry.bankSplit
#print axioms NativeGeometry.bankSplit_calls
#print axioms NativeFrame.compiled
#print axioms NativeFrame.compiled_calls
#print axioms NativeGeometry.zeroFragment
#print axioms NativeFrame.compiled_main_contract
#print axioms NativeFrame.compiled_smaller
#print axioms NativeFrame.compiled_toPacketFrames
#print axioms NativeFrame.base

end

end AdaptiveTape.InterchangeNativeFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
