/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSharedDenominator
import AdaptiveWalshPerDegreeGenerated
import AdaptiveWalshPacketAdapter
import AdaptiveWalshPredictorMomentSplit

/-! # The combined live weighted moment: one program, one denominator

`AdaptiveWalshSharedDenominator` closed the centered sparse fold (`hrow` discharged, the
common denominator generated) but its program was a *plain* composition of two cells: the
gather was only bounded as a `BoundedTask` on its own input type, and the fold was only a
`Poly` cell.  This file does three things.

## 1. The composition, explicitly, with named phase budgets

`walshCombinedFold_bounded` composes

* **phase 1** — generate the compact shift bank and park the payload, the *compact plan*
  and the live bank (`walshCombinedGatherPhase`, which keeps `walshRepairBankScale` in it,
  exactly as `AdaptiveWalshSparseCompose.walshSparseGather_bounded` charges it), and
* **phase 2** — the merged scan plus the centered fold cell
  (`walshCombinedFoldPhase`, polynomial in the *actual* extent handed to the fold, i.e.
  the parked plan plus the emitted triples),

into one `BoundedTask` whose budget is the **sum of the two named phases**.  No single
global `Poly walshSparseGather` and no `Dom size`-in-`size`-alone claim is needed:
`BoundedTask.compose` only wants the two phases, and the intermediate output (the emitted
triples) is bounded *separately* by `taskOutputDom` on the phase-1 output.  The compact
plan parked on the tape is `walshCombinedPlan p = (p.1, p.2.1)` — the per-degree tallies
and the gather counters, nothing else.

## 2. The per-degree plan is generated from `tally k` and the degree ordinal

`walshPerDegreePlan_task` produces the whole plan `((d, l), (deg, prec))` from
`send (tally k, tally l)` using the *established* counters: `walshCheckCounters_task`
(`tally (fractionBits k)`, `tally (walshPackedRowWidth k)`) and the per-degree scale chain
`walshScaleAt` of `AdaptiveWalshPerDegreeGenerated`, plus the window tally that the scan
payload already carries.  `walshPerDegreePlan_lengths` pins the four lengths to
`walshScaledScale k l`, `l`, `walshWindowDegree k`, `fractionBits k`.

## 3. Base plus correction at *one* denominator

`walshDenseBaseRow` is the dense base's per-row integer numerator on the shared
denominator: `degree ! * tag ^ l * num`, i.e. two integer word multiplications
(`hermiteSignedMul`) and no denominator word at all.  `walshDenseBaseRow_hrow` discharges
the per-row arithmetic **from the live data**: for any stored row whose sample denominator
is `2 ^ precision` (`hsmp`), the accumulated numerator is exactly
`2 ^ d * degree ! * 2 ^ precision` times the row's dyadic weighted sample.  The `degree !`
factor is what lifts `2 ^ d * 2 ^ precision` to the shared denominator; nothing is divided
out and no denominator product is formed.

`walshCombinedNumerator` then adds the signed dense base numerator to the centered sparse
numerator with a single `Grid.plus`: the denominator is **not** multiplied, so nothing is
inflated per addition.  `walshCombinedCorrection_value_of_terms` reads the sum at that one
denominator as `Z * ∑_rows tag ^ l / 2 ^ d * w + ∑_triples tag ^ l / 2 ^ d * (p - Z) * w`,
and `walshCombined_value_eq_weighted` identifies that with the intended weighted moment
`∑_j j ^ l * (p_j * w_j)` using `walshPredictorMoment_split` and `walshPredictorSupport`
(the emitted predictor *is* `querySign` off the scan's own exceptional rows).  No `p`-bank,
no supplied weight bank and no extra moment bank appear.

## Exact versus rounded dense base

The base used here is the **exact** rational dense moment: the stored live samples are
exact fractions over `2 ^ precision` (`walshSparseGather_sample_den`), and the emitted
predictor is an exact integer (`generatedWalshRepairPredictorAt_value_int`), so
`walshCombinedCorrection` is exact.  The *rounded* variant — reading the base from the
converted fixed-point packet, where each component is rounded into `FixedPoint.Record k` —
is a different object: it needs a rounding-error and headroom proof before anything is
claimed about `yPx`, and **none is claimed here**.  `walshDenseBase_rounded_deviation` is
the only rounding statement: if each rounded dense row is within `ε` of its exact term, the
dense base is within `rows.length * ε` of the exact one, at the *same* denominator.

## What is not claimed

* **The combined cell is not yet wired into the phase-2 composition of §1.**  Phase 2
  currently runs `walshCenteredFoldCell`, whose input carries only the emitted triples;
  feeding `walshCombinedCorrection` needs the paired rows parked as well (they are
  computed inside `walshSparseGatherCore` and discarded there).  `walshCombinedCorrection`
  and its value theorems are cells/values, not the composed program.
* `walshCombinedCorrection_value_of_terms`' sparse obligation `hrowS` is a hypothesis; for
  the actual gathered rows it is `walshSparseCenteredGather_hrow` (with the centering bit,
  i.e. `tag b = -Z`, so the **base** bit is `!b` — `grid_tag_not`).
* `walshCombined_value_eq_weighted` takes the two bridge facts (`hdense`, `hsparse`) that
  the two halves really are the `Fin (walshShiftCount k)` sums of the split.  The bridge
  from the parked row list / emitted triples to those `Fin`-indexed sums (a tag = index
  correspondence) is **not** proved here.
* No fit of the exact numerator into `componentBits k`; no `Record` encode/round; no
  `yPx`.
* No repair accuracy, no repair-chain error, no spare margin.
* The header tree remains an input (as in this whole lane); no endpoint, runner, arena
  ledger, packet payload or shared cache is touched.

## Missing guards, stated honestly

The prep and packet-budget side is unchanged from `03fb2f1`: the plan tallies are still
caller-supplied *lengths* (`tally (walshWindowDegree k)`, `tally (fractionBits k)`), and
the accumulator's numerator length is linear in the emitted triples (representation bound
only, not a fit guard).
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint

open private repairScanPayload walshRepairBankHeader_dom walshPackedRowWidth
  from AdaptiveWalshTapeRepairRows
open private querySign from AdaptiveWalshHermite
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow

/-! ## 1. The two phases and their composition -/

/-- The input of the combined program: the plan tallies, then the gather input. -/
abbrev WalshCombinedInput := WalshCenteredFoldInput

/-- The generator's key: the numeral as the tally's length, and the sign word. -/
def walshCombinedKey (p : WalshCombinedInput) : ℕ × Word := (p.2.1.1.length, p.2.1.2)

/-- **The parked compact plan**: the per-degree tallies and the gather counters.  This is
all that is carried from phase 1 to phase 2 besides the emitted triples. -/
def walshCombinedPlan (p : WalshCombinedInput) : WalshCenteredPlan × (Tally × Word) :=
  (p.1, p.2.1)

/-- Phase 1's payload: the generated row words with the scan header. -/
def walshCombinedTagBank (p : WalshCombinedInput) :
    List (Word × Word) × WalshSparseScan :=
  (taggedGeneratedShiftBank (walshCombinedKey p).1, repairScanPayload (walshCombinedKey p))

/-- The paired state phase 1 hands to phase 2: the payload, then the parked plan. -/
abbrev WalshCombinedPaired :=
  (List (Word × Word) × WalshSparseScan) × (WalshCenteredPlan × (Tally × Word))

/-- Phase 1's state: the paired rows beside the live bank. -/
def walshCombinedReady (p : WalshCombinedInput) : WalshCombinedPaired × WalshSampleBank :=
  ((walshCombinedTagBank p, walshCombinedPlan p), p.2.2)

/-- The combined program's input tree: the compact header tree of the lane (bank header and
scan payload), the parked plan, and the live bank.  It contains no numeral type. -/
def walshCombinedHeader (p : WalshCombinedInput) :=
  generatedWalshRepairHeader (walshCombinedKey p)

/-- The gather-plus-park cell: keep the parked plan and run the merged scan on the paired
rows.  One `Poly` cell. -/
def walshCombinedGatherCell (q : WalshCombinedPaired × WalshSampleBank) :
    WalshCenteredCellInput :=
  (q.1.2.1, (q.1.2.2, walshSparseGatherCore (q.1.1, q.2)))

theorem walshCombinedGatherCell_poly : Poly walshCombinedGatherCell := by
  have scan : Poly (fun q : WalshCombinedPaired × WalshSampleBank =>
      walshSparseGatherCore (q.1.1, q.2)) :=
    (by fun_prop : Poly (fun q : WalshCombinedPaired × WalshSampleBank => (q.1.1, q.2))).compose
      walshSparseGatherCore_poly
  exact ((by fun_prop : Poly (fun q : WalshCombinedPaired × WalshSampleBank => q.1.2.1)).pair
    ((by fun_prop : Poly (fun q : WalshCombinedPaired × WalshSampleBank => q.1.2.2)).pair scan))

/-- **The combined program**: generate and park, then scan and fold. -/
def walshCombinedFold (p : WalshCombinedInput) : HermiteFraction :=
  walshCenteredFoldCell (walshCombinedGatherCell (walshCombinedReady p))

/-- The combined program computes the composed fold of
`AdaptiveWalshSharedDenominator`. -/
theorem walshCombinedFold_eq (p : WalshCombinedInput) :
    walshCombinedFold p = walshCenteredFold p := rfl

/-- The combined program's value lemma, inherited from the composed fold. -/
theorem walshCombinedFold_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) :
    hermiteFractionValue
        (walshCombinedFold (((tally d, tally l),
          (tally (walshWindowDegree k), tally (fractionBits k))),
          (tally k, walshSignWord sign), bank)) =
      ((walshSparseGather ((tally k, walshSignWord sign), bank)).map
        (fun q => walshCenteredRowTerm (tally d, tally l) (querySign sign : ℚ) q)).sum := by
  rw [walshCombinedFold_eq]
  exact walshCenteredFold_value sign bank hb hsmp d l

/-! ### The two named phase budgets -/

/-- **Phase 1's budget**: the generator's own charge (`walshRepairBankScale`, the honest
sub-polynomial-in-`k` term), the scan payload, the live bank and the parked plan. -/
def walshCombinedGatherPhase (p : WalshCombinedInput) : ℕ :=
  walshRepairBankScale (walshCombinedKey p).1 + size (repairScanPayload (walshCombinedKey p)) +
    size p.2.2 + size (walshCombinedPlan p)

/-- **Phase 2's budget**: the scan-and-fold phase.  It contains phase 1's scale and adds
the parked plan and the counters the emitted triples are addressed by, so it is polynomial
in the *actual* extent handed to the fold. -/
def walshCombinedFoldPhase (p : WalshCombinedInput) : ℕ :=
  walshCombinedGatherPhase p + size (walshCombinedPlan p) + size p.2.1 + 1

theorem walshCombinedGatherPhase_le_foldPhase (p : WalshCombinedInput) :
    walshCombinedGatherPhase p ≤ walshCombinedFoldPhase p := by
  simp only [walshCombinedFoldPhase]
  omega

/-- **The combined program is bounded, with the two phases charged separately.**  Phase 1
carries `walshRepairBankScale`; phase 2 is polynomial in the emitted extent.  The
intermediate output (the paired rows and the emitted triples) is bounded by
`taskOutputDom`, not assumed, and no global `Poly` or `Dom`-in-size claim is needed. -/
theorem walshCombinedFold_bounded :
    ∃ CG eG CF eF : ℕ,
      let budget (p : WalshCombinedInput) :=
        CG * (walshCombinedGatherPhase p + 1) ^ eG +
          CF * (walshCombinedFoldPhase p + 1) ^ eF
      BoundedTask budget
        (fun p => size ((walshCombinedHeader p, walshCombinedPlan p), p.2.2) + budget p)
        (fun p => send ((walshCombinedHeader p, walshCombinedPlan p), p.2.2))
        (fun p => send (walshCombinedFold p)) := by
  let I := WalshCombinedInput
  let key := walshCombinedKey
  let pl := fun p : I => repairScanPayload (walshCombinedKey p)
  let plan := walshCombinedPlan
  let tagBank := walshCombinedTagBank
  let ready := walshCombinedReady
  let scale : I → ℕ := walshCombinedGatherPhase
  let foldIn : I → WalshCenteredCellInput := fun p => walshCombinedGatherCell (ready p)
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have bankT : Task (s ∘ fun p : I => (key p).1)
      (fun p => send (generatedWalshRepairHeader (key p))) (fun p => send (tagBank p)) :=
    ((generate.on (fun p : I => (key p).1)).left (fun p => send (pl p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- park the compact plan, then the live bank
  have setup : Task (s ∘ fun p : I => (key p).1)
      (fun p => send ((generatedWalshRepairHeader (key p), plan p), p.2.2))
      (fun p => send (ready p)) :=
    ((bankT.left (fun p => send (plan p))).left (fun p => send p.2.2)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨tg, htg, runG⟩ := walshCombinedGatherCell_poly
  obtain ⟨tf, htf, runF⟩ := walshCenteredFoldCell_poly
  have bankDom : Dom scale (walshRepairBankScale ∘ fun p : I => (key p).1) :=
    (Dom.base scale).mono (fun p => by
      simp only [Function.comp_apply, scale, walshCombinedGatherPhase, key]; omega)
  have payloadDom : Dom scale (fun p : I => size (pl p)) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshCombinedGatherPhase, pl]; omega)
  have dataDom : Dom scale (fun p : I => size p.2.2) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshCombinedGatherPhase]; omega)
  have planDom : Dom scale (fun p : I => size (plan p)) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshCombinedGatherPhase, plan]; omega)
  have headerDom := (walshRepairBankHeader_dom.map (fun p : I => (key p).1)).sub bankDom
  have headerSize : Dom scale (fun p : I => size (generatedWalshRepairHeader (key p))) := by
    simpa only [generatedWalshRepairHeader, size_prod] using
      (headerDom.add payloadDom).add (Dom.const scale 1)
  have setupDom := (hs.map (fun p : I => (key p).1)).sub bankDom
  have inputDom : Dom scale (fun p : I =>
      size ((generatedWalshRepairHeader (key p), plan p), p.2.2)) := by
    have h : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (key p)) + size (plan p) + size p.2.2 + 2) := by
      simpa only [add_assoc] using ((headerSize.add planDom).add dataDom).add (Dom.const scale 2)
    exact h.mono (fun p => by simp only [size_prod]; omega)
  have readySize : Dom scale (fun p : I => size (ready p)) :=
    taskOutputDom setup inputDom setupDom
  have gatherDom : Dom scale (fun p : I => tg (ready p)) := (htg.map ready).sub readySize
  have gatherOutSize : Dom scale (fun p : I => size (foldIn p)) :=
    taskOutputDom (runG.on ready) readySize gatherDom
  have foldDom : Dom scale (fun p : I => tf (foldIn p)) := (htf.map foldIn).sub gatherOutSize
  obtain ⟨nG, CG, chargeG⟩ := setupDom
  obtain ⟨nF, CF, chargeF⟩ := gatherDom.add foldDom
  have comp : Task (fun p : I => s (key p).1 + (tg (ready p) + tf (foldIn p)))
      (fun p => send ((generatedWalshRepairHeader (key p), plan p), p.2.2))
      (fun p => send (walshCombinedFold p)) :=
    setup.compose ((runG.on ready).compose (runF.on foldIn))
  refine ⟨CG, nG, CF, nF, ?_⟩
  dsimp only
  refine (BoundedTask.of_time comp).mono ?_ ?_
  · intro p
    have h1 : s (key p).1 ≤ CG * (walshCombinedGatherPhase p + 1) ^ nG := by
      have := chargeG p
      simpa only [scale] using this
    have h2 : tg (ready p) + tf (foldIn p) ≤ CF * (walshCombinedFoldPhase p + 1) ^ nF := by
      have h2' := chargeF p
      have hle : CF * (scale p + 1) ^ nF ≤ CF * (walshCombinedFoldPhase p + 1) ^ nF := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ nF)
        have := walshCombinedGatherPhase_le_foldPhase p
        simp only [scale]
        omega
      exact h2'.trans hle
    omega
  · intro p
    show size ((generatedWalshRepairHeader (key p), plan p), p.2.2) +
        (s (key p).1 + (tg (ready p) + tf (foldIn p))) ≤
      size ((walshCombinedHeader p, plan p), p.2.2) +
        (CG * (walshCombinedGatherPhase p + 1) ^ nG +
          CF * (walshCombinedFoldPhase p + 1) ^ nF)
    have h1 : s (key p).1 ≤ CG * (walshCombinedGatherPhase p + 1) ^ nG := by
      have := chargeG p
      simpa only [scale] using this
    have h2 : tg (ready p) + tf (foldIn p) ≤ CF * (walshCombinedFoldPhase p + 1) ^ nF := by
      have h2' := chargeF p
      have hle : CF * (scale p + 1) ^ nF ≤ CF * (walshCombinedFoldPhase p + 1) ^ nF := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ nF)
        have := walshCombinedGatherPhase_le_foldPhase p
        simp only [scale]
        omega
      exact h2'.trans hle
    have hsize : size ((generatedWalshRepairHeader (key p), plan p), p.2.2) =
        size ((walshCombinedHeader p, plan p), p.2.2) := rfl
    omega


/-! ## 2. The per-degree plan, generated from `tally k` and the degree ordinal -/

/-- **The per-degree plan** of `k` at moment degree `l`: the scale tally is the scale chain
`walshScaleAt` at the packed row width, the window tally is the window degree, and the
precision tally is the fixed-point tally. -/
def walshPerDegreePlan (k l : ℕ) : WalshCenteredPlan :=
  ((walshScaleAt (tally (walshPackedRowWidth k)) (tally l), tally l),
    (tally (walshWindowDegree k), tally (fractionBits k)))

/-- The plan assembled from the established counters and the scan payload. -/
def walshPlanCell (q : (WalshCheckCounters × (Tally × Word)) × Tally) : WalshCenteredPlan :=
  ((walshScaleAt q.1.1.1.2 q.2, q.2), (q.1.2.1, q.1.1.1.1))

theorem walshPlanCell_poly : Poly walshPlanCell := by
  have scale : Poly (fun q : (WalshCheckCounters × (Tally × Word)) × Tally =>
      walshScaleAt q.1.1.1.2 q.2) :=
    (by fun_prop : Poly (fun q : (WalshCheckCounters × (Tally × Word)) × Tally =>
      (q.2, q.1.1.1.2))).compose walshScaleAt_poly
  exact ((scale.pair (by fun_prop : Poly (fun q : (WalshCheckCounters ×
      (Tally × Word)) × Tally => q.2))).pair
    ((by fun_prop : Poly (fun q : (WalshCheckCounters × (Tally × Word)) × Tally =>
      q.1.2.1)).pair
      (by fun_prop : Poly (fun q : (WalshCheckCounters × (Tally × Word)) × Tally =>
        q.1.1.1.1))))

/-- The cell reads the established counters; at the actual counters and payload it is the
per-degree plan of `k` at degree `l`. -/
theorem walshPlanCell_eq (k l : ℕ) (w : Word) :
    walshPlanCell ((walshCheckCounters k, repairScanPayload (k, w)), tally l) =
      walshPerDegreePlan k l := by
  unfold walshPlanCell walshPerDegreePlan walshCheckCounters repairScanPayload
    walshWindowDegree
  rfl

/-- **The four lengths of the generated plan** are exactly the scale, the degree, the
window degree and the fixed-point precision. -/
theorem walshPerDegreePlan_lengths (k l : ℕ) :
    (walshPerDegreePlan k l).1.1.length = walshScaledScale k l ∧
      (walshPerDegreePlan k l).1.2.length = l ∧
      (walshPerDegreePlan k l).2.1.length = walshWindowDegree k ∧
      (walshPerDegreePlan k l).2.2.length = fractionBits k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact walshScaleAt_tally k l
  · simp [walshPerDegreePlan]
  · simp [walshPerDegreePlan, walshWindowDegree]
  · simp [walshPerDegreePlan]

/-! ### The plan generator as a bounded program -/

/-- The plan generator's key: the numeral and the sign word, plus the degree ordinal. -/
abbrev WalshPlanKey := ℕ × Word × ℕ

/-- The plan generator's scale: the wire scale, the scan payload and the degree tally. -/
def walshPlanScale (p : WalshPlanKey) : ℕ :=
  walshWireScale p.1 + size (tally p.1) + size (repairScanPayload (p.1, p.2.1)) +
    size (tally p.2.2)

/-- **The plan is generated on tape from `tally k` and the degree ordinal**, through the
established counters `walshCheckCounters_task` (fixed-point tally and row width) and the
scan payload's window tally.  No numeral, no word and no tally is supplied: the source is
`send (tally k, (payload, tally l))`, which is exactly what the composed header carries. -/
theorem walshPerDegreePlan_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshPlanKey) := C * (walshPlanScale p + 1) ^ e
      BoundedTask budget
        (fun p => size ((tally p.1, repairScanPayload (p.1, p.2.1)), tally p.2.2) + budget p)
        (fun p => send ((tally p.1, repairScanPayload (p.1, p.2.1)), tally p.2.2))
        (fun p => send (walshPerDegreePlan p.1 p.2.2)) := by
  let I := WalshPlanKey
  let ctr : I → WalshCheckCounters := fun p => walshCheckCounters p.1
  let pay : I → Tally × Word := fun p => repairScanPayload (p.1, p.2.1)
  let deg : I → Tally := fun p => tally p.2.2
  let scale : I → ℕ := walshPlanScale
  have hctr0 : Task.BT (fun p : I => walshWireScale p.1) (fun p : I => send (tally p.1))
      (fun p : I => send (ctr p)) := walshCheckCounters_task.map Prod.fst
  have wireDom : Dom scale (fun p : I => walshWireScale p.1) :=
    (Dom.base scale).mono (fun p => by simp only [scale, walshPlanScale]; omega)
  have hctr : Task.BT scale (fun p : I => send (tally p.1)) (fun p : I => send (ctr p)) :=
    hctr0.mono wireDom
  obtain ⟨tc, hc, runC⟩ := hctr
  -- park the payload and the degree tally beside the counters
  have park : Task tc (fun p : I => send ((tally p.1, pay p), deg p))
      (fun p : I => send ((ctr p, pay p), deg p)) :=
    ((runC.left (fun p : I => send (pay p))).left (fun p : I => send (deg p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨tp, hp, runP⟩ := walshPlanCell_poly
  -- the scale facts
  have hdata : Dom scale (fun p : I => size (tally p.1)) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshPlanScale, size_tally, tally_length]; omega)
  have hpay : Dom scale (fun p : I => size (pay p)) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshPlanScale, pay]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hdeg : Dom scale (fun p : I => size (deg p)) :=
    (Dom.base scale).mono (fun p => by
      simp only [scale, walshPlanScale, deg, size_tally, tally_length]; omega)
  have hinput : Dom scale (fun p : I => size ((tally p.1, pay p), deg p)) := by
    have h : Dom scale (fun p : I => size (tally p.1) + (size (pay p) + size (deg p)) + 2) :=
      ((hdata.add (hpay.add hdeg)).add (Dom.const scale 2))
    exact h.mono (fun p => by simp only [size_prod]; omega)
  have hrunDom : Dom scale (fun p : I => tc p) := hc
  have hcellIn : Dom scale (fun p : I => size ((ctr p, pay p), deg p)) :=
    taskOutputDom park hinput hc
  have hcellDom : Dom scale (fun p : I => tp ((ctr p, pay p), deg p)) :=
    (hp.map (fun p : I => ((ctr p, pay p), deg p))).sub hcellIn
  obtain ⟨e, C, charge⟩ := hrunDom.add hcellDom
  refine ⟨C, e, ?_⟩
  have comp : Task (fun p : I => tc p + tp ((ctr p, pay p), deg p))
      (fun p : I => send ((tally p.1, pay p), deg p))
      (fun p => send (walshPerDegreePlan p.1 p.2.2)) :=
    park.compose ((runP.on (fun p : I => ((ctr p, pay p), deg p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun p => by
        apply congrArg send
        simpa only [ctr, pay, deg] using walshPlanCell_eq p.1 p.2.2 p.2.1))
  refine (BoundedTask.of_time comp).mono ?_ ?_
  · intro p
    have := charge p
    simpa only [scale] using this
  · intro p
    have := charge p
    simp only [scale] at this
    show size ((tally p.1, pay p), deg p) + (tc p + tp ((ctr p, pay p), deg p)) ≤
      size ((tally p.1, pay p), deg p) + C * (walshPlanScale p + 1) ^ e
    omega

/-! ## 3. Base plus correction at *one* denominator -/

/-! ### 3.1 The dense signed base at the same scale -/

/-- The dense base's per-row integer numerator, **already on the shared denominator**:
`degree! * tag ^ l * num`, where `num` is the stored sample's numerator.  The two multiplications
are integer word multiplications (`hermiteSignedMul`); no denominator word is ever formed, so
nothing is inflated and no rounding happens. -/
def walshDenseBaseRow (p : ((Tally × Tally) × Tally) × WalshSparseRow) : Grid.S :=
  hermiteSignedMul ((false, walshPredictorDenWord p.1.2),
    hermiteSignedMul ((walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1.1)).1, p.2.2.1))

theorem walshDenseBaseRow_poly : Poly walshDenseBaseRow := by
  have deg : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow =>
      ((false, walshPredictorDenWord p.1.2) : Grid.S)) := by
    have w : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow =>
        walshPredictorDenWord p.1.2) :=
      (by fun_prop : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow =>
        p.1.2)).compose walshPredictorDenWord_poly
    exact (Easy.const false).poly.pair w
  have weight : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow =>
      (walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1.1)).1) := by
    have pre : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow =>
        (p.1.1.1, (p.1.1.2, p.2.1.1))) := by fun_prop
    exact (pre.compose walshDyadicMomentWeight_poly).fstCompose
  have sample : Poly (fun p : ((Tally × Tally) × Tally) × WalshSparseRow => p.2.2.1) := by fun_prop
  exact (deg.pair ((weight.pair sample).compose hermiteSignedMul_poly)).compose
    hermiteSignedMul_poly

/-- The dense base row's integer value: `degree !` times the row's integer weighted sample
numerator. -/
theorem walshDenseBaseRow_whole (p : ((Tally × Tally) × Tally) × WalshSparseRow) :
    Grid.whole (walshDenseBaseRow p) =
      (Bits.value (walshPredictorDenWord p.1.2) : ℤ) *
        (Grid.whole (walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1.1)).1 *
          Grid.whole p.2.2.1) := by
  unfold walshDenseBaseRow
  rw [hermiteSignedMul_value, hermiteSignedMul_value]
  have h : Grid.whole ((false, walshPredictorDenWord p.1.2) : Grid.S) =
      (Bits.value (walshPredictorDenWord p.1.2) : ℤ) := by simp [Grid.whole, Grid.tag]
  rw [h]

/-- One dense numerator per stored row: one visit per row, exactly the step `polyPush`
charges. -/
def walshDenseBaseNumerators
    (p : ((Tally × Tally) × Tally) × List WalshSparseRow) : List Grid.S :=
  polyPush walshDenseBaseRow p

theorem walshDenseBaseNumerators_poly : Poly walshDenseBaseNumerators :=
  Poly.push (((tally 0, tally 0), tally 0)) (default : WalshSparseRow) walshDenseBaseRow_poly

/-- The dense base's accumulated numerator: `Grid.plus` only, one common denominator. -/
def walshDenseBaseSum (p : ((Tally × Tally) × Tally) × List WalshSparseRow) : Grid.S :=
  walshSparseCenteredNumeratorSum (walshDenseBaseNumerators p, ((false, []) : Grid.S))

theorem walshDenseBaseSum_poly : Poly walshDenseBaseSum :=
  (walshDenseBaseNumerators_poly.pair (Easy.const ((false, []) : Grid.S)).poly).compose
    walshSparseCenteredNumeratorSum_poly

theorem walshDenseBaseSum_whole (p : ((Tally × Tally) × Tally) × List WalshSparseRow) :
    Grid.whole (walshDenseBaseSum p) = ((walshDenseBaseNumerators p).map Grid.whole).sum := by
  rw [walshDenseBaseSum, walshSparseCenteredNumeratorSum_whole]

/-- The dense row's value term: `tag ^ l / 2 ^ d` times the stored sample.  This is the
first summand of `walshPredictorMoment_split`'s base. -/
def walshDenseRowTerm (dl : Tally × Tally) (r : WalshSparseRow) : ℚ :=
  ((Bits.value r.1.1 : ℚ) ^ dl.2.length / 2 ^ dl.1.length) * hermiteFractionValue r.2

theorem abs_sum_le_sum_abs_list (l : List ℚ) : |l.sum| ≤ (l.map (fun x => |x|)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      linarith [abs_add_le x xs.sum]

/-- **The dense base at one common denominator**: if every stored row's integer numerator is
the denominator times that row's dyadic weighted sample, the accumulated numerator reads as the
sum of the row terms.  This is the base half of `walshPredictorMoment_split`. -/
theorem walshDenseBaseSum_value_of_terms (dl : Tally × Tally) (deg : Tally) (den : Word)
    (rows : List WalshSparseRow) (hden : (Bits.value den : ℚ) ≠ 0)
    (hrow : ∀ r ∈ rows, (Grid.whole (walshDenseBaseRow ((dl, deg), r)) : ℚ) =
      (Bits.value den : ℚ) * walshDenseRowTerm dl r) :
    hermiteFractionValue (walshDenseBaseSum ((dl, deg), rows), den) =
      (rows.map (fun r => walshDenseRowTerm dl r)).sum := by
  unfold hermiteFractionValue
  rw [walshDenseBaseSum_whole]
  have hmap : (walshDenseBaseNumerators ((dl, deg), rows)).map Grid.whole =
      rows.map (fun r => Grid.whole (walshDenseBaseRow ((dl, deg), r))) := by
    unfold walshDenseBaseNumerators polyPush
    rw [List.map_map]
    rfl
  rw [hmap]
  rw [show (((rows.map (fun r => Grid.whole (walshDenseBaseRow ((dl, deg), r)))).sum : ℤ) : ℚ)
      = ((rows.map (fun r => Grid.whole (walshDenseBaseRow ((dl, deg), r)))).map
          (fun z : ℤ => (z : ℚ))).sum from sum_intCast_sum _]
  rw [List.map_map]
  have key : (rows.map ((fun z : ℤ => (z : ℚ)) ∘
        fun r => Grid.whole (walshDenseBaseRow ((dl, deg), r)))).sum
      = (Bits.value den : ℚ) * (rows.map (fun r => walshDenseRowTerm dl r)).sum := by
    have hpt : ∀ r ∈ rows,
        ((fun z : ℤ => (z : ℚ)) ∘ fun r => Grid.whole (walshDenseBaseRow ((dl, deg), r))) r
          = (Bits.value den : ℚ) * walshDenseRowTerm dl r := fun r hr => hrow r hr
    rw [List.map_congr_left hpt]
    rw [show (fun r => (Bits.value den : ℚ) * walshDenseRowTerm dl r)
        = ((fun x => (Bits.value den : ℚ) * x) ∘ (fun r => walshDenseRowTerm dl r)) from rfl]
    rw [← List.map_map]
    exact sum_map_mul _ _
  rw [key]
  field_simp

/-- **The dense base's per-row arithmetic, from the live data.**  For a stored row whose sample
denominator is `2 ^ prec` on the positional bank, the row's accumulated numerator is exactly the
shared denominator `2 ^ d * degree ! * 2 ^ prec` times the row's dyadic weighted sample: the
`degree !` factor is what lifts `2 ^ d * 2 ^ prec` to the shared denominator. -/
theorem walshDenseBaseRow_hrow (d l degn prec : ℕ) (r : WalshSparseRow)
    (hsmp : Bits.value r.2.2 = 2 ^ prec) :
    (Grid.whole (walshDenseBaseRow (((tally d, tally l), tally degn), r)) : ℚ) =
      (Bits.value (walshCenteredFoldDen ((tally d, tally l), (tally degn, tally prec))) : ℚ) *
        walshDenseRowTerm (tally d, tally l) r := by
  have hZ : Grid.whole (walshDenseBaseRow (((tally d, tally l), tally degn), r)) =
      (degn.factorial : ℤ) * ((Bits.value r.1.1 : ℤ) ^ l * Grid.whole r.2.1) := by
    rw [walshDenseBaseRow_whole, walshPredictorDenWord_value, tally_length]
    have hw : Grid.whole (walshMomentWeight (tally l, r.1.1)).1 = (Bits.value r.1.1 : ℤ) ^ l := by
      have h := walshMomentWeight_whole (tally l) r.1.1
      rwa [tally_length] at h
    simp only [walshDyadicMomentWeight]
    rw [hw]
  have hnum : (Grid.whole (walshDenseBaseRow (((tally d, tally l), tally degn), r)) : ℚ) =
      (degn.factorial : ℚ) * ((Bits.value r.1.1 : ℚ) ^ l * (Grid.whole r.2.1 : ℚ)) := by
    rw [hZ]
    push_cast
    ring
  have hden : (Bits.value (walshCenteredFoldDen ((tally d, tally l), (tally degn, tally prec))) : ℚ)
      = 2 ^ d * (degn.factorial : ℚ) * 2 ^ prec := by
    rw [walshCenteredFoldDen_value]
    push_cast
    ring
  have hval : hermiteFractionValue r.2 = (Grid.whole r.2.1 : ℚ) / 2 ^ prec := by
    unfold hermiteFractionValue
    rw [hsmp]
    push_cast
    ring
  rw [hnum, hden, walshDenseRowTerm, hval, tally_length, tally_length]
  field_simp

/-! ### 3.2 One denominator for base plus correction -/

/-- The signed dense base numerator: the accumulated dense numerator times the sign bit
(`Z = Grid.tag b`), multiplying by the one-word `1`.  A tag, not a denominator. -/
def walshSignedBase (p : Bool × Grid.S) : Grid.S :=
  hermiteSignedMul ((p.1, [true]), p.2)

theorem walshSignedBase_poly : Poly walshSignedBase := by
  have one : Easy (fun p : Bool × Grid.S => ((p.1, [true]) : Grid.S)) := by fun_prop
  exact (one.poly.pair (by fun_prop : Poly (fun p : Bool × Grid.S => p.2))).compose
    hermiteSignedMul_poly

theorem walshSignedBase_whole (b : Bool) (s : Grid.S) :
    Grid.whole (walshSignedBase (b, s)) = (Grid.tag b : ℤ) * Grid.whole s := by
  unfold walshSignedBase
  rw [hermiteSignedMul_value]
  have h : Grid.whole ((b, [true]) : Grid.S) = (Grid.tag b : ℤ) := by
    simp [Grid.whole]
  rw [h]

/-- The base tag bit is the *opposite* of the centering bit: centering uses `tag = -Z`. -/
theorem grid_tag_not (b : Bool) :
    ((Grid.tag (!b) : ℤ) : ℚ) = -((Grid.tag b : ℤ) : ℚ) := by
  cases b <;> norm_num [Grid.tag]

/-- The combined cell's input: the plan, the sign bit, the stored rows at the actual extent
and the emitted exceptional triples. -/
abbrev WalshCombinedCellInput :=
  WalshCenteredPlan × (Bool × (List WalshSparseRow × List WalshSparseTriple))

/-- **The combined numerator**: one `Grid.plus` of the signed dense base and the centered
sparse numerator.  The denominator is untouched, so no denominator is inflated per
addition. -/
def walshCombinedNumerator (p : WalshCombinedCellInput) : Grid.S :=
  Grid.plus (walshSignedBase (p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1)),
    walshCenteredFoldNumeratorSum ((p.1.1, p.2.1), p.2.2.2))

theorem walshCombinedNumerator_poly : Poly walshCombinedNumerator := by
  have base : Poly (fun p : WalshCombinedCellInput =>
      walshSignedBase (p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1))) := by
    have pre : Poly (fun p : WalshCombinedCellInput =>
        (p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1))) :=
      (by fun_prop : Poly (fun p : WalshCombinedCellInput => p.2.1)).pair
        ((by fun_prop : Poly (fun p : WalshCombinedCellInput =>
          ((p.1.1, p.1.2.1), p.2.2.1))).compose walshDenseBaseSum_poly)
    exact pre.compose walshSignedBase_poly
  have sparse : Poly (fun p : WalshCombinedCellInput =>
      walshCenteredFoldNumeratorSum ((p.1.1, p.2.1), p.2.2.2)) :=
    (by fun_prop : Poly (fun p : WalshCombinedCellInput =>
      ((p.1.1, p.2.1), p.2.2.2))).compose walshCenteredFoldNumeratorSum_poly
  exact (base.pair sparse).compose Grid.easy_plus.poly

/-- **The combined correction**: base plus centered sparse correction, read at the one
generated common denominator `2 ^ d * degree ! * 2 ^ precision`. -/
def walshCombinedCorrection (p : WalshCombinedCellInput) : HermiteFraction :=
  (walshCombinedNumerator p, walshCenteredFoldDen p.1)

theorem walshCombinedCorrection_poly : Poly walshCombinedCorrection :=
  walshCombinedNumerator_poly.pair
    ((by fun_prop : Poly (fun p : WalshCombinedCellInput => p.1)).compose
      walshCenteredFoldDen_poly)

/-- The sparse half's accumulated numerator, at the same tagging. -/
theorem walshCenteredFoldNumeratorSum_whole (dl : Tally × Tally) (b : Bool)
    (qs : List WalshSparseTriple) :
    Grid.whole (walshCenteredFoldNumeratorSum ((dl, b), qs)) =
      (qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).sum := by
  rw [walshCenteredFoldNumeratorSum, walshSparseCenteredNumeratorSum_whole]
  unfold walshCenteredFoldNumerators polyPush
  rw [List.map_map]
  rfl

/-- The sparse half at one common denominator reads as the centered sum. -/
theorem walshCenteredFoldNumeratorSum_value_of_terms (dl : Tally × Tally) (b : Bool)
    (den : Word) (qs : List WalshSparseTriple) (Z : ℚ) (hden : (Bits.value den : ℚ) ≠ 0)
    (hrow : ∀ q ∈ qs,
      (Grid.whole (walshSparseCenteredNumerator ((dl, b), q)) : ℚ) =
        (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q) :
    hermiteFractionValue (walshCenteredFoldNumeratorSum ((dl, b), qs), den) =
      (qs.map (fun q => walshCenteredRowTerm dl Z q)).sum := by
  unfold hermiteFractionValue
  rw [walshCenteredFoldNumeratorSum_whole]
  rw [show (((qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).sum : ℤ) : ℚ)
      = ((qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).map
          (fun z : ℤ => (z : ℚ))).sum from sum_intCast_sum _]
  rw [List.map_map]
  have key : (qs.map ((fun z : ℤ => (z : ℚ)) ∘
        fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).sum
      = (Bits.value den : ℚ) * (qs.map (fun q => walshCenteredRowTerm dl Z q)).sum := by
    have hpt : ∀ q ∈ qs,
        ((fun z : ℤ => (z : ℚ)) ∘ fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q))) q
          = (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q := fun q hq => hrow q hq
    rw [List.map_congr_left hpt]
    rw [show (fun q => (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q)
        = ((fun x => (Bits.value den : ℚ) * x) ∘ (fun q => walshCenteredRowTerm dl Z q)) from rfl]
    rw [← List.map_map]
    exact sum_map_mul _ _
  rw [key]
  field_simp

/-- A numerator sum reads at one denominator as the sum of the two numerators' values: no
denominator is multiplied, the values simply add. -/
theorem hermiteFractionValue_plus_num (a b : Grid.S) (den : Word) :
    hermiteFractionValue (Grid.plus (a, b), den) =
      hermiteFractionValue (a, den) + hermiteFractionValue (b, den) := by
  unfold hermiteFractionValue
  rw [Grid.plus_v, Int.cast_add, add_div]

/-- The signed base reads at the shared denominator as `Z` times the dense value: a tag flip,
not a denominator change. -/
theorem walshSignedBase_value (b : Bool) (s : Grid.S) (den : Word) (Z : ℚ)
    (hbit : ((Grid.tag b : ℤ) : ℚ) = Z) :
    hermiteFractionValue (walshSignedBase (b, s), den) = Z * hermiteFractionValue (s, den) := by
  have hnum : hermiteFractionValue (walshSignedBase (b, s), den)
      = (Grid.whole (walshSignedBase (b, s)) : ℚ) / (Bits.value den : ℚ) := rfl
  rw [hnum, walshSignedBase_whole]
  have hval : hermiteFractionValue (s, den) = (Grid.whole s : ℚ) / (Bits.value den : ℚ) := rfl
  rw [hval]
  push_cast
  rw [hbit]
  ring

/-- **The combined value at one denominator**: the signed dense base plus the centered sparse
correction, both exact rationals at the *same* generated denominator — no denominator product,
no rounding.  The two per-row obligations are the only inputs; both are discharged from the
live data (`walshDenseBaseRow_hrow`, `walshSparseCenteredGather_hrow`). -/
theorem walshCombinedCorrection_value_of_terms (plan : WalshCenteredPlan) (b : Bool)
    (rows : List WalshSparseRow) (qs : List WalshSparseTriple) (Z : ℚ)
    (hbit : ((Grid.tag b : ℤ) : ℚ) = Z)
    (hden : (Bits.value (walshCenteredFoldDen plan) : ℚ) ≠ 0)
    (hrowD : ∀ r ∈ rows, (Grid.whole (walshDenseBaseRow ((plan.1, plan.2.1), r)) : ℚ) =
      (Bits.value (walshCenteredFoldDen plan) : ℚ) * walshDenseRowTerm plan.1 r)
    (hrowS : ∀ q ∈ qs, (Grid.whole (walshSparseCenteredNumerator ((plan.1, b), q)) : ℚ) =
      (Bits.value (walshCenteredFoldDen plan) : ℚ) * walshCenteredRowTerm plan.1 Z q) :
    hermiteFractionValue (walshCombinedCorrection (plan, (b, (rows, qs)))) =
      Z * (rows.map (fun r => walshDenseRowTerm plan.1 r)).sum
        + (qs.map (fun q => walshCenteredRowTerm plan.1 Z q)).sum := by
  have hbase := walshDenseBaseSum_value_of_terms plan.1 plan.2.1
    (walshCenteredFoldDen plan) rows hden hrowD
  have hsparse := walshCenteredFoldNumeratorSum_value_of_terms plan.1 b
    (walshCenteredFoldDen plan) qs Z hden hrowS
  -- the two halves are read at the *same* denominator, so the combined value is their sum
  have hsplit : hermiteFractionValue (walshCombinedCorrection (plan, (b, (rows, qs)))) =
      hermiteFractionValue (walshSignedBase (b, walshDenseBaseSum ((plan.1, plan.2.1), rows)),
          walshCenteredFoldDen plan)
        + hermiteFractionValue (walshCenteredFoldNumeratorSum ((plan.1, b), qs),
            walshCenteredFoldDen plan) := by
    unfold walshCombinedCorrection walshCombinedNumerator
    exact hermiteFractionValue_plus_num _ _ _
  rw [hsplit, walshSignedBase_value b _ (walshCenteredFoldDen plan) Z hbit, hbase, hsparse]

/-! ### 3.3 The intended weighted moment -/

/-- **The combined value is the intended weighted moment.**  Given the dense base read as
`∑_j j ^ l * w_j` and the centered sparse half read as the exceptional rows'
`j ^ l * (p_j - z) * w_j`, the combined value is the whole weighted moment
`∑_j j ^ l * (p_j * w_j)` with the *emitted* predictors: the split is closed by
`walshPredictorSupport`, which says the predictor is `z` off the scan's own exceptional rows.
No `p`-bank and no supplied weight is used. -/
theorem walshCombined_value_eq_weighted {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (w : Fin (walshShiftCount k) → ℚ) (l : ℕ) (dense sparse : ℚ)
    (hdense : dense = ∑ j : Fin (walshShiftCount k), ((j.val : ℚ) ^ l) * w j)
    (hsparse : sparse = ∑ i : Fin (walshTapeRepairPositions k sign).length,
      ((((walshTapeRepairEmbedding k sign i).val : ℚ) ^ l) *
        (generatedWalshRepairPredictorValue k sign (walshTapeRepairEmbedding k sign i) -
          (querySign sign : ℚ)) * w (walshTapeRepairEmbedding k sign i))) :
    (querySign sign : ℚ) * dense + sparse
      = ∑ j : Fin (walshShiftCount k),
          ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j * w j) := by
  rw [hdense, hsparse]
  exact (walshPredictorMoment_split (fun j => generatedWalshRepairPredictorValue k sign j) w
    (querySign sign) (walshTapeRepairEmbedding k sign) (walshPredictorSupport k sign) l).symm

/-- **Exact versus rounded dense base.**  If every rounded dense row deviates from the exact
row term by at most `ε`, the rounded dense base deviates from the exact one by at most
`rows.length * ε` — and the combined value, at the same denominator, by the same amount.  This
is the *only* statement made about a rounded base: no `Record` encoding, no fit into
`componentBits k` and no headroom is claimed. -/
theorem walshDenseBase_rounded_deviation (n : ℕ) (exact approx : Fin n → ℚ) (ε : ℚ)
    (h : ∀ i, |approx i - exact i| ≤ ε) :
    |(∑ i, approx i) - ∑ i, exact i| ≤ n * ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ i, |approx i - exact i| ≤ ∑ _i : Fin n, ε :=
    Finset.sum_le_sum (fun i _ => h i)
  refine hle.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
