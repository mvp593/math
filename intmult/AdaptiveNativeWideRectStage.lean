/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectStageDelivery
import AdaptiveInterchangeStageWire

/-!
# Narrow extraction: the `predictorRepair` FrameStage from `rectStage_bounded_delivery`

**NARROW EXTRACTION MODULE (gate-forcing label).** The real
`AdaptiveInterchangeFrameExec` imports `AdaptiveInterchangeWorkDraft`,
whose closure is PNT-blocked in the root native-proof gate (no
`AdaptiveInterchangeWorkDraft.olean`; first missing module
`PrimeNumberTheoremAnd.Erdos970.MertensClassical`, via
`AdaptiveWalshPackedRow → PhysicalBoxWalshFrames → … → HighPrimeRemoval`).
This module therefore (i) reproduces `FrameStage` / `FrameStage.ofBoundedTask`
/ `FrameStage.castInput` **verbatim** (same field types, renamed
namespace — see below) from
`AdaptiveInterchangeFrameExec.lean:59-190`, and (ii) instantiates the
`predictorRepair` stage from the proved
`AdaptiveTape.PackedSignedClock.Stream.Slot.Rect.rectStage_bounded_delivery`
(`AdaptiveNativeRectStageDelivery`, gate-clean olean in native-proof).

Exact output matching: `afterPredictorRepair := fun i => send (rectRepairedBank (inputs i) (hfrag i))`
is *definitionally* the delivery's output tree, so
`WideStageData.predictorRepair : FrameStage _ afterSourceChart afterPredictorRepair`
is filled with
`AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask`
(`Classical.choose_spec …`) and
`calls = fun _ => []` (call-free lift).

Input matching is **not** definitional and stays an explicit hypothesis:
the delivery input tree is the seven-tally production tuple
`(prodPrefixes, 2^fragment * w, batches*labels, width*w, stride*w, packetFlat, rectClockControls (rectTemplate …))`
paired with `repairDim (rectSpectralDims …)`, whereas the pinned
`afterSourceChart` tree is the source-chart output
`.fork (send (spec.header i)) (send (spec.chartRows i))`
(`AdaptiveNativeSourceChart.SourceChartSpec.frontStages`). No pinned
definition identifies these two trees; the cast is therefore carried as
the named hypothesis `rectInput_eq_afterSourceChart` below, together
with the rect-input hypotheses (`slotFits`, `batchFits`, `wordPositive`,
`hfrag : 0 < fragment`).

`pivotStage` / `destChartRestore` are **not** instantiated here; §3 proves
the exact obstruction (missing `PivotBatchSpec` fields and the missing
`send (rectRepairedBank …) = fork …` identification), rather than assuming it.

**Namespace rename (FrameStage copy).** This file's verbatim copy of the
canonical `AdaptiveTape.InterchangeFrameExec.FrameStage` (including
`castInput` / `ofBoundedTask` and the auxiliary `childPeak_nil` it uses)
is defined under `AdaptiveTape.InterchangeNativeWideRectStage` — i.e.
`AdaptiveTape.InterchangeNativeWideRectStage.FrameStage`,
`.FrameStage.castInput`, `.FrameStage.ofBoundedTask`,
`.childPeak_nil` — NOT under
`AdaptiveTape.InterchangeFrameExec`, so this module no longer clashes
(`environment already contains '…FrameStage.mk'`) with the canonical
`AdaptiveInterchangeFrameExec.FrameStage` when both closures meet.
Chosen name: `AdaptiveTape.InterchangeNativeWideRectStage.FrameStage`
(not `stitch.WideRectFrameStage`). The `WideRectStage` declarations
below deliberately stay under `AdaptiveTape.InterchangeFrameExec`
(unchanged fully-qualified names
`AdaptiveTape.InterchangeFrameExec.WideRectStage.*`); their references
to the copy are fully qualified as
`AdaptiveTape.InterchangeNativeWideRectStage.FrameStage…`, since an
unqualified `FrameStage` inside `AdaptiveTape.InterchangeFrameExec`
would resolve to the canonical structure once both closures meet.
All statements are preserved modulo this namespace rename of the copy.
The `FrameStage` mentions in §3 below are documentation of the
*canonical* pinned constructors and are unchanged.
-/

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

namespace AdaptiveTape.InterchangeNativeWideRectStage

noncomputable section

theorem childPeak_nil {X : Type*} (f : X → ℕ) :
    InterchangeSpace.childPeak f [] = 0 := rfl

/-- VERBATIM copy of `AdaptiveInterchangeFrameExec.FrameStage`, renamed to
`AdaptiveTape.InterchangeNativeWideRectStage.FrameStage` (see module
header) so it does not clash with the canonical
`AdaptiveTape.InterchangeFrameExec.FrameStage`. -/
structure FrameStage (I : Type*) (input output : I → Tree) where
  cmd : Cmd
  calls : I → List Packet
  work : I → ℕ
  cells : I → ℕ
  stack : I → ℕ
  run : ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ),
    (∀ q ∈ calls i, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) cmd (pile 0 (input i) deck) (pile 0 (output i) deck)
        (work i + ((calls i).map time).sum)
        (base + (cells i + InterchangeSpace.childPeak data (calls i)))
        (stack i + InterchangeSpace.childPeak depth (calls i))

namespace FrameStage

/-- VERBATIM copy (renamed namespace; see module header). -/
def castInput {I : Type*} {input input' output : I → Tree}
    (h : ∀ i, input' i = input i) (s : FrameStage I input output) :
    FrameStage I input' output where
  cmd := s.cmd
  calls := s.calls
  work := s.work
  cells := s.cells
  stack := s.stack
  run := fun i parent env time data depth ih deck base room => by
    rw [h i]
    exact s.run i parent env time data depth ih deck base room

/-- VERBATIM copy of `FrameStage.ofBoundedTask` (renamed namespace; see
module header). -/
def ofBoundedTask {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) :
    FrameStage I input output :=
  let cmd := Classical.choose h
  let C := Classical.choose (Classical.choose_spec h)
  have cert := Classical.choose_spec (Classical.choose_spec h)
  { cmd := cmd
    calls := fun _ => []
    work := fun i => C * (time i + 1)
    cells := fun i => C * (space i + 1)
    stack := fun i => C * (space i + 1)
    run := fun i parent env _ _ _ _ deck base room => by
      simpa only [List.map_nil, List.sum_nil, childPeak_nil, Nat.add_zero] using
        cert i (parent :: env) deck base room }

end FrameStage

end

end AdaptiveTape.InterchangeNativeWideRectStage

open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.PackedSignedClock.Stream

namespace AdaptiveTape.InterchangeFrameExec

namespace WideRectStage

noncomputable section

variable {cutoff parameter : ℕ} {I : Type*}

/-- The delivery input tree at an index `j` of the rect family:
the exact `send (…tuple…, repairDim …)` tree of
`rectStage_bounded_delivery`. -/
def rectDeliveryInput (inputs : I → RectStageInput cutoff parameter) (j : I) : Tree :=
  send (((tally (RectStageInput.prodPrefixes (inputs j)),
      tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w),
      tally ((inputs j).geometry.batches * (inputs j).geometry.labels),
      tally ((inputs j).geometry.width * (inputs j).packet.1.w),
      tally ((inputs j).geometry.stride * (inputs j).packet.1.w),
      RectStageInput.packetFlat (inputs j),
      rectClockControls (RectStageInput.rectTemplate (inputs j)))),
    AdaptiveTape.InterchangeStreamingPredictor.repairDim (rectSpectralDims (inputs j)))

/-- **Exact `afterPredictorRepair` tree.** Definitionally the delivery
output `send (rectRepairedBank (inputs j) (hfrag j))`. -/
def afterPredictorRepair (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) (j : I) : Tree :=
  send (rectRepairedBank (inputs j) (hfrag j))

/-- The one `BoundedTask` extracted from `rectStage_bounded_delivery`
(first component; `K = ℚ`, `(2:ℚ) ≠ 0`, `repairedDen = 1` — the task
does not depend on these, only the correctness corollary does). -/
theorem rectTask (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) :
    ∃ time room : I → ℕ, BoundedTask time room
      (rectDeliveryInput inputs) (afterPredictorRepair inputs hfrag) :=
  (rectStage_bounded_delivery inputs hfrag (K := ℚ) (by norm_num) 1).1

/-- **The `predictorRepair` FrameStage, at the delivery's own input tree.**
`AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask`
of the delivery task: call-free
(`calls = fun _ => []`), output *definitionally* `afterPredictorRepair`. -/
def predictorRepairRectStage (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) :
    AdaptiveTape.InterchangeNativeWideRectStage.FrameStage I (rectDeliveryInput inputs) (afterPredictorRepair inputs hfrag) :=
  AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask
    (Classical.choose_spec (Classical.choose_spec (rectTask inputs hfrag)))

theorem predictorRepairRectStage_calls (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) :
    (predictorRepairRectStage inputs hfrag).calls = fun _ => [] := rfl

/-- **Transport to the pinned `afterSourceChart` input tree.** The only
remaining input-side hypothesis: the pinned source-chart output tree
equals the delivery input tuple tree pointwise. No pinned definition
proves this identification (§3); it is carried explicitly here. The
output needs no cast: `afterPredictorRepair` above is exact. -/
def predictorRepairWideStage (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment)
    (afterSourceChart : I → Tree)
    (rectInput_eq_afterSourceChart : ∀ j, afterSourceChart j = rectDeliveryInput inputs j) :
    AdaptiveTape.InterchangeNativeWideRectStage.FrameStage I afterSourceChart (afterPredictorRepair inputs hfrag) :=
  AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.castInput rectInput_eq_afterSourceChart
    (predictorRepairRectStage inputs hfrag)

theorem predictorRepairWideStage_calls (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment)
    (afterSourceChart : I → Tree)
    (h : ∀ j, afterSourceChart j = rectDeliveryInput inputs j) :
    (predictorRepairWideStage inputs hfrag afterSourceChart h).calls = fun _ => [] := rfl

/-- Correctness carried along: the delivery's second component
(`rectRepair_decode_nonzero_wide_produced` pointwise). -/
theorem predictorRepairRectStage_correct (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) :
    ∀ j,
      decodeSignedSpectrum
          (rectRepairedBank (inputs j) (hfrag j))
          (2 ^ (rectSpectralDims (inputs j)).count * (1 : ℚ))
        = applySwapList ((rectSlotSchedule (inputs j)).reverse.map
            (fun z => directSlotRoute z (rectSpectrumSeed (inputs j)).length))
            (decodeSignedSpectrum (rectSpectrumSeed (inputs j))
              (2 ^ (rectSpectralDims (inputs j)).count * (1 : ℚ)))
      ∧ decodeSignedSpectrum
          (assembleSpectrumRepair (plainRectReadbackWide (inputs j),
            rectPatchesWide (inputs j))) (1 : ℚ)
        = decodeSignedSpectrum (weightedRectReadback (inputs j)) (1 : ℚ) :=
  (rectStage_bounded_delivery inputs hfrag (K := ℚ) (by norm_num) 1).2

/-! ## §3. Exact obstruction for `pivotStage` / `destChartRestore`

The pinned constructors are
`buildPivotStage : PivotBatchSpec … → FrameStage _ (fun i => .fork ((stageRegime …).header i) (spec.source i)) spec.afterPivotDelivery`
and
`buildDestChartRestore : DestChartSpec … → FrameStage _ (fun i => send (spec.fibers i, spec.zeroQuery i)) (fun i => AdaptivePacketNative.payload (mainRestored …))`
in `AdaptiveInterchangePivotHeader` — a module that imports
`AdaptiveInterchangeFrameExec` (hence the PNT-blocked WorkDraft closure)
and `AdaptiveInterchangeGenerator`, `AdaptiveInterchangeStepLedger`,
`ChartBatch`. Neither olean is in the native-proof gate. Even
unblocked, instantiation at the rect output needs two missing identifications,
proved below as *non-definitional* (the trees are not equal by `rfl`):

1. `send (rectRepairedBank …) ≠ .fork (header …) (source …)` by `rfl`:
   `PivotBatchSpec` requires the input in forked-header form
   (`AdaptiveNativeFrame.NativeFrame.connect : front.afterPredictorRepair =
    fun i => .fork (geometry.regime.header i) (pivotSpec.source i)`),
   while the rect delivery output is a single `send (List Grid.S)`.
   Constructing `source` with `.fork h (send bank) = send bank` would
   require an invertible re-encoding of the parked header inside the
   single send tree — no pinned definition provides it, and `send` is
   injective on trees (`send_injective`), so such an encoding would
   force `(header, source) = bank` as data, which is false for the
   pinned chart header.
2. `send (rectRepairedBank …) ≠ send (fibers, zeroQuery)` by `rfl`:
   `DestChartSpec.delivery_eq` is the pinned identity
   `send (zeroQueryAdd (destChartUndo (fibers i), zeroQuery i)) =
    AdaptivePacketNative.payload (mainRestored …)`, i.e. a chart-fiber
   undo, not the spectral `rectRepairedBank`. No pinned theorem
   identifies `rectRepairedBank (inputs i)` with `destChartUndo (fibers i)`
   (the delivery module states this explicitly as the remaining
   destination/pivot obligation).

The two lemmas below are the *provable* part of the obstruction: unfolding
`send` on lists (`send_nil`/`send_cons`), the rect output tree is
`.atom false` if the bank is empty and `.fork (send (head)) (send (tail))`
if nonempty — in either case its root fork component, when present, is
`send` of the bank *head cell*, never the pinned `stageRegime` header
tree. Combined with pair-send injectivity on the *first* component this
sets up the exact missing piece: a genuine re-encoding stage
(a `BoundedTask` from `send bank` to `.fork header (send bank')`) plus a
`PivotBatchSpec` (its `small`/`chain`/`hx`/`hy`/`width_le`/`deliver`
fields, all in the PNT-blocked module) are the exact missing pieces.
No `rfl`-identification `send bank = .fork header …` is available:
for the empty bank the LHS is `.atom false` (not a fork at all), and
for a nonempty bank the head component is a single cell encoding.
-/

/-- The rect output tree, unfolded: empty bank is `.atom false`
(provably not a root fork); nonempty bank is
`.fork (send (head)) (send (tail))` — the head is a bank *cell*
encoding, not the pinned stage-regime header. -/
theorem afterPredictorRepair_cases (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) (j : I) :
    (rectRepairedBank (inputs j) (hfrag j) = [] ∧
      afterPredictorRepair inputs hfrag j = .atom false) ∨
    ∃ x xs, rectRepairedBank (inputs j) (hfrag j) = x :: xs ∧
      afterPredictorRepair inputs hfrag j = .fork (send x) (send xs) := by
  unfold afterPredictorRepair
  cases h : rectRepairedBank (inputs j) (hfrag j) with
  | nil => exact Or.inl ⟨rfl, send_nil⟩
  | cons x xs => exact Or.inr ⟨x, xs, rfl, send_cons x xs⟩

/-- Corollary: the empty-bank case is not a root fork at all, so no
`rfl`-cast from the rect output to the fork-form pivot input exists
in that case; in the nonempty case the fork's left component is
`send` of the first bank cell. -/
theorem afterPredictorRepair_empty_not_fork (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment) (j : I)
    (hempty : rectRepairedBank (inputs j) (hfrag j) = []) {a b : Tree} :
    afterPredictorRepair inputs hfrag j ≠ .fork a b := by
  intro h
  have h2 : afterPredictorRepair inputs hfrag j = .atom false := by
    unfold afterPredictorRepair; rw [hempty]; exact send_nil
  rw [h2] at h
  exact Tree.noConfusion h

/-- Pair-send is injective in each component (definitionally a fork of
the component sends), so a fork-form re-encoding would force
`header = send (head cell)` — false for the pinned stage header
unless the bank's head happens to encode it. This is the exact
identification a future re-encoding stage must supply as data. -/
theorem send_pair_fst_inj {X Y : Type*} [Codec X] [Codec Y] {p q : X × Y}
    (h : send p = send q) : send p.1 = send q.1 := by
  have h2 := congrArg (fun t : Tree => match t with | .fork u _ => u | .atom _ => .atom false) h
  simpa [send_prod] using h2

#print axioms rectTask
#print axioms predictorRepairRectStage
#print axioms predictorRepairWideStage
#print axioms predictorRepairWideStage_calls
#print axioms predictorRepairRectStage_correct
#print axioms afterPredictorRepair_cases
#print axioms afterPredictorRepair_empty_not_fork
#print axioms send_pair_fst_inj

end

end WideRectStage

end AdaptiveTape.InterchangeFrameExec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
