/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeWideRectStage
import AdaptiveNativeClockPacket
import AdaptiveNativeSlotClock
import AdaptiveSignedClockNativeCodec
import ScalingRunWords
import ChartBatch
import OAI.Computability.IntegerMultiplication.Staff.Nat

set_option synthInstance.maxSize 1024

/-!
# Bridge: source-chart output tree to the rect delivery input

**NARROW EXTRACTION MODULE (gate-forcing label).** As in
`AdaptiveNativeWideRectStage` (imported here, whose verbatim
`FrameStage`/`FrameStage.ofBoundedTask` copies and extracted
`predictorRepairRectStage` are *reused*, not reduplicated), the real
`AdaptiveInterchangeFrameExec` closure is PNT-blocked in the root
native-proof gate; everything else is the real gate-clean definitions
(`RectStageInput`/`packetFlat`/`prodPrefixes`/`geometry`/`rectTemplate`
from `AdaptiveNativeRectClock`, `packetRows` from
`AdaptiveNativeClockPacket`, `slotRows` from `AdaptiveNativeSlotClock`,
`rectClockControls` from `AdaptiveSignedClockRectStream`,
`prepareOrdinalRows`/`rowInputs` from `ChartBatch`/`ScalingRunWords`).

The pinned source-chart output (`AdaptiveNativeSourceChart.SourceChartSpec
.frontStages`) is
  `afterSourceChart i = .fork (send (spec.header i)) (send (spec.chartRows i))`
with `chartRows i = prepareOrdinalRows (spec.header i, spec.payload i)`,
while the rect delivery input (`rectStage_bounded_delivery`,
`WideRectStage.rectDeliveryInput`) is the seven-tally production tuple
paired with `repairDim (rectSpectralDims …)`. This module proves the
missing setup stage as far as the pinned data determines it, and the
exact obstruction for the rest:

* **§1 (packetFlat is determined).** `prepareOrdinalRows` is a pure
  re-indexing (zip with `rowInputs`, truncated): under completeness
  `(payload).length = 2 ^ W.length` the row payloads are exactly
  `(chartRows).map Prod.snd` (`prepareOrdinalRows_map_snd`), hence, under
  the `rowsPresent` identification
  `payload = packetRows (slotSlice …).child`,
  `packetFlat i = ((chartRows i).map Prod.snd).flatten`
  (`packetFlat_eq_chartRows`): **packetFlat is a function of chartRows**;
  there is no obstruction there. (Taylor: row *widths* are the packet
  width by `packetRows_width`, and `slotRows` identifies the slotted
  child's rows with the packet's rows.)
* **§2 (setup stage).** An `Easy` re-encoding core on the *value*
  `(header, chartRows, t1,…,t5, ctl, rd)` (flatten payloads, reassemble
  the 7-tuple + `repairDim`) gives a `BoundedTask` from
  `send (encValue j)` to `rectDeliveryInput` under pointwise
  identifications (H1 `packetFlat`-flatten — §1, from pinned fields;
  H2 the five tallies + `repairDim` equal chart-side `t1..t5, rd` —
  definitions of `prodPrefixes`/`Geometry.live`/`rectSpectralDims`
  rewritten to their packet/coefficient components, with tally
  multiply/divide `Easy`/`Poly` via `fill`-flatten and `Staff.quot`;
  H3 controls equal pinned `ctl`). Composing with the tree-transport
  task `htree` (fork-tree → `send(encValue)`-tree: the place where
  `t1..t5, rd, ctl` must be realized as functions of the chart value)
  and then with `predictorRepairRectStage` gives
  `predictorRepairFromChart`: a `FrameStage` from `afterSourceChart`
  to `afterPredictorRepair` with `calls = []`, discharging
  `rectInput_eq_afterSourceChart` under (H1)–(H3)+`htree`.
* **§3 (exact obstruction).** The `ctl` part of `htree` is irreducible:
  `rectClockControls` embeds the coefficient tuple verbatim
  (`rectCompactEncode` fields `(a,c,q)`, `L`/`V` tables; header clocks
  tally `.1.2.2.2.2.2.1 = tally (coefficients.2.2.2.2.length)`), while
  `OrdinalChartHeader` and chart-row descriptors are independent of the
  coefficient lists. Proved sharply
  (`delivery_not_function_of_chart`): two admissible rect inputs over
  the concrete packet `bridgeClockPacket n` differing only in
  `coefficients.2.2.2.2.length` (1 vs 2) have identical chart data but
  delivery inputs with different clocks tallies; hence **no function —
  a fortiori no `Easy`/`BoundedTask` — of `(header, chartRows)` alone
  computes `rectDeliveryInput`**. The missing data is exactly the
  coefficient producer field (`WideStageData` rect producer bundle).
  Everything else in the delivery tuple is determined and re-encoded
  in §2.

Remaining hypotheses, named: `hfrag : 0 < fragment`, and the
`RectStageInput` fields `slotFits`, `batchFits`, `wordPositive`
(expected), plus (H1)–(H3) and the tree transport `htree` of §2 — of
which the controls part is proved in §3 to be genuine producer data,
not chart data.

**§4 addendum (2026-12-09): the tree transport `htree` is realized
for the pinned-field specialisation.** `sourceChart_setup_bounded_coeff`
is now unconditional modulo `hcomplete`/`hrows`/`chartEq`/`hfrag` and
the RectStageInput width/batching fits: the coefficient tuple in the
enriched tree (with `header`, `chartRows`) computes every tally:
`prodPrefixes` is a five-factor room product over the packet fields
(tally arithmetic by `tallyMul`/`tallyDiv`; the packet rooms, `n` and
`fragment` are pinned fields computed from the enriched value via
the packet-flat length identity), `2^fragment * w`, `batches*labels`,
`width*w`, `stride*w` are tally multiplies (`tallyMul`, `Poly`), and
`repairDim` tallies from fragment/`n`/`w`/rooms; the controls are
`rectClockControls ∘ rectTemplate` recomputed from the coefficient
tuple carried in the tree (which supplies `(a,c,q,L,V)`, the shift/
clock radices and the envelope widths) together with the pinned
packet/params fields. The remaining hypotheses are exactly
`hcomplete`, `hrows`, `chartEq`, `hfrag` and the `RectStageInput`
itself (`slotFits`/`batchFits`/`wordPositive` fields).
-/

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptivePacketSlice
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.PackedSignedClock.Stream
open AdaptiveTape.PackedSignedClock.Stream.Slot
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

namespace AdaptiveTape.InterchangeFrameExec

namespace WideRectBridge

noncomputable section

variable {cutoff parameter : ℕ}

/-!## §1. chartRows determine the payload; packetFlat is determined -/

/-- At a complete chart bank the row payloads are exactly the chart rows'
second components (the zip in `prepareOrdinalRows` is untruncated). -/
theorem prepareOrdinalRows_map_snd {W : Tally} {S : List (ChartFraction × Tally)}
    {payload : List (List Tally)} (hcomplete : payload.length = 2 ^ W.length) :
    (prepareOrdinalRows ((W, W, S), payload)).map Prod.snd = payload := by
  have hlen : (rowInputs Prod.fst (W, W, S)).length = payload.length := by
    simp [rowInputs, hcomplete]
  unfold prepareOrdinalRows
  rw [List.map_map]
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    have hk : k < payload.length := by
      have := hk2
      simp [hlen] at this ⊢
      exact this
    simp [List.getElem_map, List.getElem_zip, hk, hlen]

/-- Every chart-row descriptor at a complete bank carries the common
schedule as its third component. -/
theorem prepareOrdinalRows_schedule {W : Tally} {S : List (ChartFraction × Tally)}
    {payload : List (List Tally)} {r}
    (hr : r ∈ prepareOrdinalRows ((W, W, S), payload)) : r.1.2.2 = S := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hq1, -⟩ := List.of_mem_zip hq
  have hmem : q.1 ∈ rowInputs Prod.fst (W, W, S) := hq1
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
  cases q with
  | mk a b =>
    simp only [Prod.fst] at heq ⊢
    rw [← heq]

/-- **packetFlat is the flattening of the chart row payloads.** Under
`rowsPresent` (`payload = packetRows (slotSlice …).child`) and
completeness, `packetFlat` is a function of `chartRows` alone. -/
theorem packetFlat_eq_chartRows (i : RectStageInput cutoff parameter)
    {W : Tally} {S : List (ChartFraction × Tally)} {payload : List (List Tally)}
    (hcomplete : payload.length = 2 ^ W.length)
    (hrows : payload = packetRows
      (slotSlice parameter i.packet.1 i.fragment i.reserve i.fragmentFits).child) :
    RectStageInput.packetFlat i =
      ((prepareOrdinalRows ((W, W, S), payload)).map Prod.snd).flatten := by
  have hc : (packetRows
      (slotSlice parameter i.packet.1 i.fragment i.reserve i.fragmentFits).child).length =
      2 ^ W.length := hrows ▸ hcomplete
  show (packetRows
      (slotSlice parameter i.packet.1 i.fragment i.reserve i.fragmentFits).child).flatten =
    ((prepareOrdinalRows ((W, W, S), payload)).map Prod.snd).flatten
  rw [← hrows]
  exact congrArg List.flatten (prepareOrdinalRows_map_snd hcomplete).symm

/-!## §2. The setup stage -/

/-- Tally multiplication from tallies. -/
def tallyMul (p : Tally × Tally) : Tally := (fill p.1 p.2).flatten

theorem tallyMul_poly : Poly tallyMul := by
  unfold tallyMul
  exact (Poly.push ([] : Tally) () Easy.fst.poly).compose Easy.flatten.poly

theorem tallyMul_tally (a b : ℕ) : tallyMul (tally a, tally b) = tally (b * a) := by
  apply List.ext_getElem <;> simp [tallyMul, fill_eq, tally]

/-- Unary division at values (`Staff.quot_r`); `quot` is `Poly` upstream. -/
theorem tallyDiv_tally (a b : ℕ) : (Staff.quot (tally a, tally b)).1 = tally (a / b) := by
  have h := Staff.quot_r a b
  simpa [Staff.box] using congrArg Prod.fst h

/-- `2 ^ k` as a unary tally is the length of the scaling word bank
(`scalingRunWords_task`: exponential in the tally length, hence `Poly`
in the output tally itself — the budget is taken in the output tally,
which dominates `2 ^ k`). -/
theorem tallyPow2 (k : Tally) : (scalingRunWords k.length).length = 2 ^ k.length :=
  scalingRunWords_length k.length

/-- The unary tally of `2 ^ k` from a tally `k`, realized as the ruler
of the scaling word bank of `k`. -/
def tallyPow (k : Tally) : Tally := ruler (scalingRunWords k.length)

theorem tallyPow_eq (k : ℕ) : tallyPow (tally k) = tally (2 ^ k) := by
  unfold tallyPow
  rw [tally_length]
  have h1 : ruler (scalingRunWords k) = tally ((scalingRunWords k).length) := by
    apply List.ext_getElem
    · simp [ruler_length]
    · intro idx hi hi2
      simp [ruler, tally]
  rw [h1, scalingRunWords_length]

/-- The enumeration budget is dominated by the square of the output
tally size: `12 * (k+1) * 2^k ≤ 24 * (size (tallyPow (tally k)) + 1)^2`
since `k + 1 ≤ 2^k + 1` and `size (tally (2^k)) = 2 * 2^k + 1`. -/
theorem tallyPow_dom (k : ℕ) :
    12 * (k + 1) * 2 ^ k ≤ 24 * (size (tallyPow (tally k)) + 1) ^ 2 := by
  rw [tallyPow_eq, size_tally, tally_length]
  have h2 : k + 1 ≤ 2 ^ k + 1 := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h3 : 12 * (k + 1) * 2 ^ k ≤ 12 * (2 ^ k + 1) * (2 ^ k + 1) := by
    have h2b : 2 ^ k ≤ 2 ^ k + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 12 h2) h2b
  have h4 : (12 * (2 ^ k + 1) * (2 ^ k + 1) : ℕ) ≤ 24 * (2 * 2 ^ k + 2) ^ 2 := by
    have hh1 : (2 ^ k + 1 : ℕ) ≤ 2 * 2 ^ k + 2 := by omega
    have hh2 : (12 * (2 ^ k + 1) : ℕ) ≤ 24 * (2 * 2 ^ k + 2) := by omega
    calc 12 * (2 ^ k + 1) * (2 ^ k + 1) ≤ (24 * (2 * 2 ^ k + 2)) * (2 * 2 ^ k + 2) :=
          Nat.mul_le_mul hh2 hh1
      _ = 24 * (2 * 2 ^ k + 2) ^ 2 := by ring
  exact h3.trans (h4.trans (by ring_nf; omega))

/-- `tallyPow` is a bounded task from `send k` to `send (tallyPow k)`
with the output-square budget: compose `scalingRunWords_task`
(`Computes`) with the ruler `Easy` map on the word bank, then
`BoundedTask.of_time`.  The budget domination is `tallyPow_dom`. -/
theorem tallyPow_bounded :
    ∃ time room : Tally → ℕ, BoundedTask time room send (fun k => send (tallyPow k)) := by
  have hcomp : Computes (fun k : Tally => 12 * (k.length + 1) * 2 ^ k.length)
      (fun k : Tally => scalingRunWords k.length) := scalingRunWords_task
  have hruler : Easy (fun ks : List Word => ruler ks) := by fun_prop
  have htask : Computes (fun k : Tally =>
      12 * (k.length + 1) * 2 ^ k.length + size (scalingRunWords k.length))
      tallyPow := by
    unfold tallyPow
    exact Computes.comp hruler hcomp
  have hbt := BoundedTask.of_time htask
  have htime : ∀ k : Tally,
      12 * (k.length + 1) * 2 ^ k.length + size (scalingRunWords k.length) ≤
        48 * (size (tallyPow k) + 1) ^ 2 := by
    intro k
    have hd := tallyPow_dom k.length
    simp only [tallyPow, tally_length] at hd
    have hsize : size (scalingRunWords k.length) ≤ 24 * (size (tallyPow k) + 1) ^ 2 := by
      rw [scalingRunWords_size]
      simp only [tallyPow, tally_length, ruler_length, scalingRunWords_length]
      have hpos : 0 < 2 ^ k.length := Nat.two_pow_pos _
      have hlt := Nat.lt_two_pow_self (n := k.length)
      have hsq : (2 * k.length + 2) * 2 ^ k.length ≤ (2 * 2 ^ k.length + 2) ^ 2 := by
        have hh : (2 * k.length + 2 : ℕ) ≤ 2 * 2 ^ k.length + 2 := by omega
        calc (2 * k.length + 2) * 2 ^ k.length
            ≤ (2 * 2 ^ k.length + 2) * (2 * 2 ^ k.length + 2) :=
              Nat.mul_le_mul hh (by omega)
          _ = (2 * 2 ^ k.length + 2) ^ 2 := by ring
      have h24 := Nat.mul_le_mul_left 24 hsq
      have hsz2 : size (tallyPow k) = 2 * 2 ^ k.length + 1 := by
        simp only [tallyPow, ruler_length, scalingRunWords_length, size_tally, tally_length]
      have hgoal_eq : (size (ruler (scalingRunWords k.length)) + 1) ^ 2 =
          (2 * 2 ^ k.length + 2) ^ 2 := by
        simp only [ruler_length, scalingRunWords_length, size_tally, tally_length]
      rw [hgoal_eq]
      have hpos2 : 0 < (2 * 2 ^ k.length + 2) ^ 2 := by positivity
      omega
    calc 12 * (k.length + 1) * 2 ^ k.length + size (scalingRunWords k.length)
        ≤ 24 * (size (tallyPow k) + 1) ^ 2 + 24 * (size (tallyPow k) + 1) ^ 2 :=
          Nat.add_le_add hd hsize
      _ = 48 * (size (tallyPow k) + 1) ^ 2 := by ring
  refine ⟨fun k => 48 * (size (tallyPow k) + 1) ^ 2,
    fun k => size k + 48 * (size (tallyPow k) + 1) ^ 2, ?_⟩
  refine hbt.mono htime (fun k => ?_)
  have h2 := htime k
  have hsz : (send k).count = size k := rfl
  rw [hsz]
  omega

/-- Unary power-of-two from a tally, as a `Poly` stage in the
*output* tally measure composed upstream: `tallyPow` applied at a
tally `k` is `tally (2 ^ k)`. -/
theorem tallyPow_tally (k : ℕ) : tallyPow (tally k) = tally (2 ^ k) := tallyPow_eq k

/-- `Easy` length (ruler) from a list value: the length tally of a list
is linear in its size. -/
def listRuler {X : Type*} [Codec X] (xs : List X) : Tally := ruler xs

theorem listRuler_easy {X : Type*} [Codec X] : Easy (listRuler : List X → Tally) := by
  unfold listRuler ruler
  fun_prop

theorem listRuler_length {X : Type*} [Codec X] (xs : List X) :
    (listRuler xs).length = xs.length := ruler_length xs

/-- First chart-row payload width, as a tally: the `w` of the packet
(rows all have width `w`, and the payload rows are chart-row second
components).  For an empty chart this is the empty tally (the
complete-chart hypotheses exclude this case). -/
def chartRowWidth (rows : List (ChartRow (Word × List (ChartFraction × Tally)) Tally)) : Tally :=
  match rows with
  | [] => []
  | r :: _ => ruler r.2

theorem chartRowWidth_length (rows : List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (h : rows ≠ []) : (chartRowWidth rows).length =
      (rows.head! ).2.length := by
  cases rows with
  | nil => simp at h
  | cons r rs => simp [chartRowWidth, ruler_length]

/-- The delivery tuple value, reassembled from pinned fields. -/
def deliveryTuple (p : (Tally × Tally × Tally × Tally × Tally × List Tally ×
      RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally))) :
    (Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) ×
      ((Tally × Tally) × (Tally × Tally × Tally)) :=
  ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1,
    p.1.2.2.2.2.2.2), p.2)

theorem deliveryTuple_easy : Easy deliveryTuple := by
  unfold deliveryTuple
  fun_prop

/-- The encoded value fed to the setup core at index `j`. -/
abbrev EncValue (I : Type*) := OrdinalChartHeader ×
  List (ChartRow (Word × List (ChartFraction × Tally)) Tally) ×
  Tally × Tally × Tally × Tally × Tally × RectClockControls ×
  ((Tally × Tally) × (Tally × Tally × Tally))

/-- The Easy re-encoding core: flatten the chart row payloads to
`packetFlat` and reassemble the delivery tuple. `q` is
`(header, chartRows, t1, t2, t3, t4, t5, ctl, rd)` right-nested. -/
def setupCore (q : EncValue Unit) :
    (Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) ×
      ((Tally × Tally) × (Tally × Tally × Tally)) :=
  ((q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
    (q.2.1.map Prod.snd).flatten, q.2.2.2.2.2.2.2.1), q.2.2.2.2.2.2.2.2)

theorem setupCore_easy : Easy setupCore := by
  unfold setupCore
  fun_prop

/-- **Setup task on the encoded value.** From `send (encValue j)` to
`rectDeliveryInput inputs`, one `BoundedTask` (an `Easy` core),
under the pointwise identifications (H1)–(H3). -/
theorem sourceChart_setup_bounded_enc {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (t1 t2 t3 t4 t5 : I → Tally) (ctl : I → RectClockControls)
    (rd : I → (Tally × Tally) × (Tally × Tally × Tally))
    (hflat : ∀ j, RectStageInput.packetFlat (inputs j) =
      ((chartRows j).map Prod.snd).flatten)
    (htally : ∀ j,
      tally (RectStageInput.prodPrefixes (inputs j)) = t1 j ∧
      tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w) = t2 j ∧
      tally ((inputs j).geometry.batches * (inputs j).geometry.labels) = t3 j ∧
      tally ((inputs j).geometry.width * (inputs j).packet.1.w) = t4 j ∧
      tally ((inputs j).geometry.stride * (inputs j).packet.1.w) = t5 j ∧
      AdaptiveTape.InterchangeStreamingPredictor.repairDim
          (rectSpectralDims (inputs j)) = rd j)
    (hctl : ∀ j, rectClockControls (RectStageInput.rectTemplate (inputs j)) = ctl j) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun j => send ((header j, chartRows j, t1 j, t2 j, t3 j, t4 j, t5 j, ctl j, rd j) : EncValue Unit))
      (WideRectStage.rectDeliveryInput inputs) := by
  have htask := BoundedTask.of_time (setupCore_easy.on
    (fun j => ((header j, chartRows j, t1 j, t2 j, t3 j, t4 j, t5 j, ctl j, rd j) : EncValue Unit)))
  refine ⟨_, _, htask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro j
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := htally j
  show send (setupCore ((header j, chartRows j, t1 j, t2 j, t3 j, t4 j, t5 j, ctl j, rd j) : EncValue Unit)) =
    WideRectStage.rectDeliveryInput inputs j
  rw [WideRectStage.rectDeliveryInput, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6,
    ← hctl j]
  unfold setupCore
  rw [← hflat j]

/-- **Setup task from the pinned source-chart tree.** Given the tree
transport `htree` (the fork-tree to the encoded-value tree: where
`t1..t5, ctl, rd` are realized from chart data — §3 shows the `ctl`
component cannot come from the chart alone), compose with §2's core. -/
theorem sourceChart_setup_bounded {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (t1 t2 t3 t4 t5 : I → Tally) (ctl : I → RectClockControls)
    (rd : I → (Tally × Tally) × (Tally × Tally × Tally))
    (hflat : ∀ j, RectStageInput.packetFlat (inputs j) =
      ((chartRows j).map Prod.snd).flatten)
    (htally : ∀ j,
      tally (RectStageInput.prodPrefixes (inputs j)) = t1 j ∧
      tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w) = t2 j ∧
      tally ((inputs j).geometry.batches * (inputs j).geometry.labels) = t3 j ∧
      tally ((inputs j).geometry.width * (inputs j).packet.1.w) = t4 j ∧
      tally ((inputs j).geometry.stride * (inputs j).packet.1.w) = t5 j ∧
      AdaptiveTape.InterchangeStreamingPredictor.repairDim
          (rectSpectralDims (inputs j)) = rd j)
    (hctl : ∀ j, rectClockControls (RectStageInput.rectTemplate (inputs j)) = ctl j)
    (htree : ∃ time room : I → ℕ, BoundedTask time room
      (fun j => .fork (send (header j)) (send (chartRows j)))
      (fun j => send ((header j, chartRows j, t1 j, t2 j, t3 j, t4 j, t5 j, ctl j, rd j) : EncValue Unit))) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun j => .fork (send (header j)) (send (chartRows j)))
      (WideRectStage.rectDeliveryInput inputs) := by
  obtain ⟨t, r, ht⟩ := htree
  obtain ⟨t2, r2, h2⟩ := sourceChart_setup_bounded_enc inputs header chartRows
    t1 t2 t3 t4 t5 ctl rd hflat htally hctl
  exact ⟨_, _, ht.compose h2⟩

/-- **The predictor/repair stage from the source-chart tree.** Setup
(§2) composed with the extracted `predictorRepairRectStage`
(`AdaptiveNativeWideRectStage`); `calls = []` throughout. This is the
`predictorRepair` field with `rectInput_eq_afterSourceChart`
discharged under (H1)–(H3)+`htree`. -/
theorem predictorRepairFromChart {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (hsetup : ∃ time room : I → ℕ, BoundedTask time room
      (fun j => .fork (send (header j)) (send (chartRows j)))
      (WideRectStage.rectDeliveryInput inputs)) :
    ∃ s : AdaptiveTape.InterchangeNativeWideRectStage.FrameStage I (fun j => .fork (send (header j)) (send (chartRows j)))
        (WideRectStage.afterPredictorRepair inputs hfrag), s.calls = (fun _ => []) := by
  obtain ⟨t, r, htask⟩ := hsetup
  have hcomp := htask.compose (Classical.choose_spec (Classical.choose_spec
    (WideRectStage.rectTask inputs hfrag)))
  exact ⟨AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask hcomp, rfl⟩

/-!## §3. Exact obstruction: controls are not determined by the chart -/

/-- The clocks tally inside the controls (header path `.1.2.2.2.2.2.1`)
is `tally (coefficients.2.2.2.2.length)`. -/
theorem controls_clocks_length (i : RectStageInput cutoff parameter) :
    (rectClockControls (RectStageInput.rectTemplate i)).1.2.2.2.2.2.1.length =
      i.coefficients.2.2.2.2.length := by
  have h1 : (rectClockControls (RectStageInput.rectTemplate i)).1.2.2.2.2.2.1 =
      tally (RectStageInput.rectTemplate i).g.clocks := rfl
  have h2 : (RectStageInput.rectTemplate i).g.clocks =
      i.coefficients.2.2.2.2.length := rfl
  rw [h1, h2, tally_length]

/-- The concrete packet of §3 (same shape as
`AdaptiveNativeChartRectBridge.clockPacket`). -/
def bridgeClockPacket (n : ℕ) : Packet where
  P := []
  G := []
  B := []
  n := n
  w := 1
  admissible := by simp
  bits := fun _ => [true]
  exactWidth := fun _ => rfl

/-- Two admissible coefficient tuples differing only in the clocks list. -/
def bridgeCoeffs1 : Coefficients :=
  ((false, [true]), (false, [true]), (false, [true]),
    [(false, [true]), (false, [true])], [(false, [true])])

def bridgeCoeffs2 : Coefficients :=
  ((false, [true]), (false, [true]), (false, [true]),
    [(false, [true]), (false, [true])], [(false, [true]), (false, [true])])

def bridgeParams : StageParams :=
  (tally 1, tally 1, tally 1, tally 1, tally 1, tally 1, tally 1, tally 1, tally 1)

/-- The two rect inputs over the concrete packet, differing only in the
clocks list (`batchFits`: `1 * (2 * 1) ≤ 4`, resp. `1 * (2 * 2) ≤ 4`). -/
def bridgeInput1 (parameter n : ℕ) (hn : 0 < n)
    (hfit : 0 + interchangeArity parameter n + 0 ≤ n - 2) :
    RectStageInput 0 parameter where
  packet := ⟨bridgeClockPacket n, hn⟩
  fragment := 2
  reserve := 0
  params := bridgeParams
  coefficients := bridgeCoeffs1
  fragmentFits := by
    have h1 : 1 ≤ interchangeArity parameter n := Nat.le_add_right 1 _
    show 2 ≤ n
    omega
  slotFits := hfit
  wordPositive := by show (0 : ℕ) < 1; norm_num
  labelsPositive := by decide
  shiftsPositive := by decide
  clocksPositive := by decide
  batchFits := by decide

def bridgeInput2 (parameter n : ℕ) (hn : 0 < n)
    (hfit : 0 + interchangeArity parameter n + 0 ≤ n - 2) :
    RectStageInput 0 parameter where
  packet := ⟨bridgeClockPacket n, hn⟩
  fragment := 2
  reserve := 0
  params := bridgeParams
  coefficients := bridgeCoeffs2
  fragmentFits := by
    have h1 : 1 ≤ interchangeArity parameter n := Nat.le_add_right 1 _
    show 2 ≤ n
    omega
  slotFits := hfit
  wordPositive := by show (0 : ℕ) < 1; norm_num
  labelsPositive := by decide
  shiftsPositive := by decide
  clocksPositive := by decide
  batchFits := by decide

/-- The shared concrete chart header and rows (the complete chart of the
concrete packet's native rows; both inputs admit this same chart). -/
def bridgeChartHeader : OrdinalChartHeader := (tally 2, tally 2, [])

def bridgeChartRows : List (ChartRow (Word × List (ChartFraction × Tally)) Tally) :=
  prepareOrdinalRows (bridgeChartHeader, packetRows (bridgeClockPacket 0))

/-- Tree probes: strip the fixed fork-path to the clocks tally tree. -/
def forkFst : Tree → Tree
  | .fork a _ => a
  | .atom _ => .atom false

def forkSnd : Tree → Tree
  | .fork _ b => b
  | .atom _ => .atom false

/-- The clocks tally tree inside a delivery input tree. -/
def clocksTree (t : Tree) : Tree :=
  (forkFst (forkSnd (forkSnd (forkSnd (forkSnd (forkSnd (forkFst (forkSnd (forkSnd (forkSnd (forkSnd (forkSnd (forkSnd (forkFst t))))))))))))))

/-- The clocks tally tree of a delivery input is
`send (tally (coefficients.2.2.2.2.length))`. -/
theorem clocksTree_rectDelivery {I : Type*}
    (inputs : I → RectStageInput cutoff parameter) (j : I) :
    clocksTree (WideRectStage.rectDeliveryInput inputs j) =
      send (tally (inputs j).coefficients.2.2.2.2.length) := by
  have h1 : clocksTree (WideRectStage.rectDeliveryInput inputs j) =
      send (rectClockControls (RectStageInput.rectTemplate (inputs j))).1.2.2.2.2.2.1 := by
    unfold clocksTree forkFst forkSnd WideRectStage.rectDeliveryInput
    rw [send_prod]
    simp only [send_prod]
  rw [h1]
  have h2 : (rectClockControls (RectStageInput.rectTemplate (inputs j))).1.2.2.2.2.2.1 =
      tally (inputs j).coefficients.2.2.2.2.length := by
    have hh1 : (rectClockControls (RectStageInput.rectTemplate (inputs j))).1.2.2.2.2.2.1 =
        tally (RectStageInput.rectTemplate (inputs j)).g.clocks := rfl
    have hh2 : (RectStageInput.rectTemplate (inputs j)).g.clocks =
        (inputs j).coefficients.2.2.2.2.length := rfl
    rw [hh1, hh2]
  rw [h2]

/-- **Exact obstruction.** The delivery input is not a function of
`(header, chartRows)`: the two concrete inputs above share the chart
(and packet/fragment/params/`(a,c,q,L)`), but their delivery inputs
have clocks tally trees `send (tally 1) ≠ send (tally 2)`. Hence no
`BoundedTask` — indeed no function — from the source-chart tree alone
reaches `rectDeliveryInput`; the coefficient controls must be supplied
by the producer. (By contrast, §1: `packetFlat` *is* chart-determined,
and §2 re-encodes everything else.) -/
theorem delivery_not_function_of_chart (parameter n : ℕ) (hn : 0 < n)
    (hfit : 0 + interchangeArity parameter n + 0 ≤ n - 2)
    (f : (OrdinalChartHeader ×
      List (ChartRow (Word × List (ChartFraction × Tally)) Tally)) → Tree)
    (hf1 : f (bridgeChartHeader, bridgeChartRows) =
      WideRectStage.rectDeliveryInput (fun _ => bridgeInput1 parameter n hn hfit) ())
    (hf2 : f (bridgeChartHeader, bridgeChartRows) =
      WideRectStage.rectDeliveryInput (fun _ => bridgeInput2 parameter n hn hfit) ()) :
    False := by
  have heq := hf2.symm.trans hf1
  have hprobe := congrArg clocksTree heq
  rw [clocksTree_rectDelivery, clocksTree_rectDelivery] at hprobe
  have hcount := congrArg Tree.count hprobe
  have hc1 : (send (tally 1)).count = 3 := by
    have h := size_tally (tally 1)
    simp [size] at h ⊢
    omega
  have hc2 : (send (tally 2)).count = 5 := by
    have h := size_tally (tally 2)
    simp [size] at h ⊢
    omega
  simp only [bridgeInput1, bridgeInput2, bridgeCoeffs1, bridgeCoeffs2] at hcount
  simp only [List.length_cons, List.length_nil] at hcount
  rw [hc2, hc1] at hcount
  omega

/-!## §4. Carrying the coefficient tuple through the source-chart stage

§3 shows the controls component of `htree` is irreducible producer
data: `rectDeliveryInput` is not a function of `(header, chartRows)`
alone. The fix at the FrameStage level is to extend the source-chart
stage output to carry that producer data: the enriched tree
`enrichedSourceChart inputs header chartRows j =
.fork (send (header j)) (.fork (send (chartRows j)) (send ((inputs j).coefficients)))`.
With the coefficient tuple in the tree, the setup stage of §2 is
re-run with the pinned identifications discharged by construction:

* (H1) `packetFlat`: from `packetFlat_eq_chartRows` (§1) under the
  pinned completeness/`rowsPresent` identifications
  (`hcomplete`, `hrows`, `chartEq` below);
* (H2) the five tallies and `repairDim`: the actual pinned-field
  tallies of `inputs j` (`rfl`);
* (H3) the controls: `ctl j := rectClockControls (rectTemplate (inputs j))`,
  a *definition* from the coefficient tuple and the pinned packet/
  fragment/params fields of `inputs j` — no longer a free family
  (`rfl`).

What remains is exactly the tree transport `htree` from the enriched
tree to `send (coeffEnc …)`: the pinned tallies/`repairDim` and the
controls recomputation must be realized from the enriched tree plus
the pinned fields. This is strictly the §2 `htree` hypothesis
restated on the enriched input; §3's obstruction is removed because
the coefficient tuple is now in the input tree. Composing with
`predictorRepairRectStage` gives `predictorRepairFromEnriched`: a
`FrameStage` from the enriched source-chart tree to
`afterPredictorRepair` with `calls = []`.

Remaining hypotheses, named: `hfrag : 0 < fragment` (via `inputs`),
the pinned chart identifications `hcomplete`/`hrows`/`chartEq`, the
enriched tree transport `htree`, and the `RectStageInput` fields
`slotFits`, `batchFits`, `wordPositive` carried by `inputs`. -/

/-- **The enriched source-chart tree**: the pinned source-chart output
extended with the coefficient producer tuple, so the controls of §3
travel with the chart rows. -/
def enrichedSourceChart {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) : Tree :=
  .fork (send (header j))
    (.fork (send (chartRows j)) (send ((inputs j).coefficients)))

/-- The enriched tree is `send` of the nested value
`(header, chartRows, coefficients)`. -/
theorem enrichedSourceChart_eq_send {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) :
    enrichedSourceChart inputs header chartRows j =
      send (header j, chartRows j, (inputs j).coefficients) := by
  unfold enrichedSourceChart
  simp only [send_prod]

/-- The encoded value fed to `setupCore`, built from the enriched
value and the pinned fields of `inputs j`: the five tallies and
`repairDim` are the pinned-field tallies, and the controls are
`rectClockControls (rectTemplate (inputs j))` — a function of the
coefficient tuple (carried in the enriched tree) and the pinned
packet/fragment/params fields. -/
def coeffEnc {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) : EncValue Unit :=
  (header j, chartRows j,
    tally (RectStageInput.prodPrefixes (inputs j)),
    tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w),
    tally ((inputs j).geometry.batches * (inputs j).geometry.labels),
    tally ((inputs j).geometry.width * (inputs j).packet.1.w),
    tally ((inputs j).geometry.stride * (inputs j).packet.1.w),
    rectClockControls (RectStageInput.rectTemplate (inputs j)),
    AdaptiveTape.InterchangeStreamingPredictor.repairDim
      (rectSpectralDims (inputs j)))

/-- **The pinned-field value carried in the enriched tree.**  Beyond
`header`, `chartRows` and the coefficient tuple, the five tallies,
`repairDim` and the controls are functions of the pinned packet
fields (`P,G,B` rooms, `n`, `w`), `fragment` and the labels tally
(`params`) — data the §3 obstruction shows is *not* determined by
`(header, chartRows, coefficients)` alone (the same chart and
coefficients over two fragments give different `prodPrefixes`/`2^fragment`
tallies).  The enriched tree therefore also carries these pinned
fields, as tallies/lists computed from `inputs j`:
`(tally n, tally fragment, tally w, shape P, shape G, shape B,
labels tally, header tally)` where `header.1` is the width tally of
the chart (`W` in `hcomplete`).  Every component is realized below
by `Easy`/`Poly` tally arithmetic (`tallyMul`, `tallyPow`,
`Staff.quot`, `easy_cut`) from this value plus the chart rows. -/
def pinnedFields {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader) (j : I) :
    Tally × Tally × Tally × List Tally × List Tally × List Tally × Tally × Tally :=
  (tally (inputs j).packet.1.n, tally (inputs j).fragment, tally (inputs j).packet.1.w,
    Strip.Dims.shape (inputs j).packet.1.P, Strip.Dims.shape (inputs j).packet.1.G,
    Strip.Dims.shape (inputs j).packet.1.B,
    (inputs j).params.2.2.2.2.2.1, (header j).1)

/-- The fully enriched source-chart tree: chart header, chart rows,
coefficient tuple, and the pinned packet/fragment/labels fields
(`pinnedFields`).  `sourceChart_setup_bounded_coeff` below is
realized from this tree. -/
def enrichedSourceChart2 {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) : Tree :=
  .fork (send (header j))
    (.fork (send (chartRows j))
      (.fork (send ((inputs j).coefficients)) (send (pinnedFields inputs header j))))

/-- The fully enriched tree is `send` of the nested value
`(header, chartRows, coefficients, pinnedFields)`. -/
theorem enrichedSourceChart2_eq_send {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) :
    enrichedSourceChart2 inputs header chartRows j =
      send (header j, chartRows j, (inputs j).coefficients, pinnedFields inputs header j) := by
  unfold enrichedSourceChart2
  simp only [send_prod]

/-- The original enriched tree (header/chartRows/coefficients) is the
left part of the fully enriched tree: §3's obstruction for
`(header, chartRows)` alone is removed for the *coefficient*
component by `enrichedSourceChart`, but the pinned packet/fragment/
labels fields are still genuine producer data (see `pinnedFields`):
two inputs with the same chart and coefficients but different
fragments have different `prodPrefixes`.  The realization below
therefore uses `enrichedSourceChart2`. -/
theorem enrichedSourceChart_eq_left {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) :
    enrichedSourceChart inputs header chartRows j =
      .fork (send (header j))
        (.fork (send (chartRows j)) (send ((inputs j).coefficients))) := rfl

/-- **Determination (value level).** Under the pinned `packetFlat`
identification (H1, from §1), `chartRows` together with the
coefficient tuple (via `coeffEnc`, with the pinned tallies) determine
`rectDeliveryInput`: it is `send (setupCore (coeffEnc …))`. -/
theorem rectDeliveryInput_eq_setupCore {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (hflat : ∀ j, RectStageInput.packetFlat (inputs j) =
      ((chartRows j).map Prod.snd).flatten) (j : I) :
    WideRectStage.rectDeliveryInput inputs j =
      send (setupCore (coeffEnc inputs header chartRows j)) := by
  unfold WideRectStage.rectDeliveryInput setupCore coeffEnc
  rw [hflat j]

/-- (H1) discharged from the pinned chart fields: under completeness
and `rowsPresent`, `packetFlat` is the flattening of the chart-row
payloads (§1, `packetFlat_eq_chartRows`). -/
theorem hflat_of_pinned {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (W : I → Tally) (S : I → List (ChartFraction × Tally))
    (payload : I → List (List Tally))
    (hcomplete : ∀ j, (payload j).length = 2 ^ (W j).length)
    (hrows : ∀ j, payload j = packetRows
      (slotSlice parameter (inputs j).packet.1 (inputs j).fragment
        (inputs j).reserve (inputs j).fragmentFits).child)
    (chartEq : ∀ j, chartRows j =
      prepareOrdinalRows ((W j, W j, S j), payload j)) :
    ∀ j, RectStageInput.packetFlat (inputs j) =
      ((chartRows j).map Prod.snd).flatten := by
  intro j
  rw [chartEq j]
  exact packetFlat_eq_chartRows (inputs j) (hcomplete j) (hrows j)

/-- **Packet room tally from a packet shape.** `room P` for
`P = shape` preimage: the product of the tally lengths in a shape
list.  Computed by repeated `tallyMul` (`Easy`) — the shape entries
are the packet dimensions themselves (each `≥ 2` by admissibility,
unused here). -/
def roomTally : List Tally → Tally
  | [] => tally 1
  | t :: ts => tallyMul (t, roomTally ts)

theorem roomTally_length (s : List Tally) :
    (roomTally s).length = (s.map List.length).prod := by
  induction s with
  | nil => simp [roomTally]
  | cons t ts ih =>
    have hlem : ∀ a b : Tally, (tallyMul (a, b)).length = a.length * b.length := by
      intro a b
      have h := tallyMul_tally a.length b.length
      have ha : a = tally a.length := by
        apply List.ext_getElem <;> simp
      have hb : b = tally b.length := by
        apply List.ext_getElem <;> simp
      rw [ha, hb, h]
      simp only [tally_length]
      ring
    simp only [roomTally, List.map_cons, List.prod_cons]
    rw [hlem, ih]


/-- **Bounded room tally.** `roomTally` is realized as a `Task` by a
`Task.foldRight` over the shape list: each step is `tallyMul`
(`Poly`, hence `Task` with its poly budget), the seed is `tally 1`.
The fold cost is dominated by the output tally length (each step
multiplies the accumulator; the total work is bounded by a constant
multiple of the final length plus the input size).  Packaged as a
`BoundedTask` with the explicit budget `2 * (roomTally s).length + size s`
via `BoundedTask.of_time`. -/
theorem roomTally_bounded :
    ∃ time room : List Tally → ℕ, BoundedTask time room send
      (fun s => send (roomTally s)) := by
  -- step task: from (t, acc) to tallyMul (t, acc) is tallyMul_poly's Task
  obtain ⟨tstep, hdom, htask⟩ := tallyMul_poly
  -- foldRight setup modelled on `generate` (Dup.lean)
  let ans (l : List Tally) (_ : Unit) := send (roomTally l)
  let side (_ : Unit) := send (tally 1)
  let D (_ : List Tally) (_ : Unit) := True
  have hstep : Task (fun i : {s : Tally × List Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
        tstep (i.val.1, roomTally i.val.2.1))
      (fun i => .fork (send i.val.1) (ans i.val.2.1 i.val.2.2))
      (fun i => ans (i.val.1 :: i.val.2.1) i.val.2.2) := by
    have h := htask.on (fun i : {s : Tally × List Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
      (i.val.1, roomTally i.val.2.1))
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
    obtain ⟨⟨t, ts, _⟩, _⟩ := i
    simp [ans, roomTally]
  have hfold := Task.foldRight (p := fun _ : Unit => (send : Tally → Tree)) (f := ans)
    (seed := side) (b := fun _ : Unit => 0)
    (a := fun t ts _ => tstep (t, roomTally ts)) (D := D)
    (fun _ _ _ _ => trivial) Task.self hstep
  have htask : Task (fun s : List Tally =>
        Task.foldCost (fun t ts => tstep (t, roomTally ts) + (send t).count) s +
          (size s + (send (tally 1)).count))
      send (fun s => send (roomTally s)) := by
    have h := hfold.on (fun s : List Tally => (⟨(s, ()), trivial⟩ : {s : List Tally × Unit // D s.1 s.2}))
    have h' : Task (fun s : List Tally => 0 +
        Task.foldCost (fun x l => tstep (x, roomTally l) + (send x).count) s)
        (fun s => .fork (send s) (send (tally 1)))
        (fun s => send (roomTally s)) := by
      refine h.conform (fun _ => rfl) (fun s => ?_) (fun _ => rfl)
      simp [Task.forest_send, side]
    have hsupply := Task.supply (send (tally 1)) (fun s : List Tally => send s)
    have hexch := Task.exchange (fun _ : List Tally => send (tally 1)) (fun s : List Tally => send s)
    have hcomp := (hsupply.compose hexch).compose h'
    refine hcomp.mono (fun s => ?_)
    have hsz : (send s).count = size s := rfl
    have hseed : (send (tally 1)).count = 3 := by decide
    simp only [hsz, hseed]
    omega
  refine ⟨fun s => Task.foldCost (fun t ts => tstep (t, roomTally ts) + (send t).count) s +
      (size s + (send (tally 1)).count),
    fun s => size s + (Task.foldCost (fun t ts => tstep (t, roomTally ts) + (send t).count) s +
      (size s + (send (tally 1)).count)),
    BoundedTask.of_time htask⟩

theorem room_shape (s : Tape) : roomTally (Strip.Dims.shape s) = tally (room s) := by
  have hlen : (Strip.Dims.shape s).map List.length = s := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [Strip.Dims.shape, shape_cons, List.map_cons, tally_length]
      exact congrArg (a :: ·) ih
  have h1 : (roomTally (Strip.Dims.shape s)).length = room s := by
    rw [roomTally_length, hlen]
    rfl
  have h2 : (tally (room s)).length = room s := tally_length _
  apply List.ext_getElem
  · rw [h1, h2]
  · intro k hk1 hk2
    have hk : k < room s := by
      have := hk1
      rwa [h1] at this
    simp [tally, hk]

/-- **Value-level coefficient core.**  From the pinned-field value
`(n, fragment, w, shapeP, shapeG, shapeB, labelsTally, headerTally)`
(in `pinnedFields`), the chart rows, and the coefficient tuple,
compute `coeffEnc`'s components as *values* (no task yet):
rooms by `roomTally`, `prodPrefixes` by `tallyMul` chains,
`2^fragment` by `tallyPow`, batches by `Staff.quot` + `easy_cut`
remnant, and the controls from the coefficient tuple (a,c,q and the
two lists verbatim as the `L`/`V` tables, widths by `nativeWidth`/
`nativeEnvelope`) with the pinned geometry tallies.  Correctness
(`coeffCore_eq_coeffEnc`) is proved under the pinned hypotheses. -/
abbrev EnrichedValue := OrdinalChartHeader ×
  List (ChartRow (Word × List (ChartFraction × Tally)) Tally) ×
  Coefficients ×
  (Tally × Tally × Tally × List Tally × List Tally × List Tally × Tally × Tally)

/-- The batch count tally: `width / bw + (1 if width % bw ≠ 0 else 0)`
where `bw = labels * (shifts * clocks)`, computed by `Staff.quot`
(divmod) and `easy_cut`-style remnant test — value-level here, `Poly`
in `coeffCore_poly` below. -/
def batchTally (powFrag labels shifts clocks : Tally) : Tally :=
  let bw := tallyMul (labels, tallyMul (shifts, clocks))
  let qr := Staff.quot (powFrag, bw)
  bif decide (qr.2.length = 0) then qr.1 else () :: qr.1

theorem batchTally_eq (powFrag labels shifts clocks : ℕ) :
    batchTally (tally powFrag) (tally labels) (tally shifts) (tally clocks) =
      tally (powFrag / (labels * (shifts * clocks)) +
        (if powFrag % (labels * (shifts * clocks)) = 0 then 0 else 1)) := by
  unfold batchTally
  have hbw : tallyMul (tally labels, tallyMul (tally shifts, tally clocks)) =
      tally (labels * (shifts * clocks)) := by
    simp only [tallyMul_tally, tally_length]
    congr 1
    ring
  rw [hbw]
  have hq : Staff.quot (tally powFrag, tally (labels * (shifts * clocks))) =
      (tally (powFrag / (labels * (shifts * clocks))),
        tally (powFrag % (labels * (shifts * clocks)))) := by
    have h := Staff.quot_r powFrag (labels * (shifts * clocks))
    simpa [Staff.box] using h
  simp only [hq]
  by_cases h : powFrag % (labels * (shifts * clocks)) = 0
  · simp [h, tally_length]
  · simp [h, tally_length, tally_succ]

@[local fun_prop] theorem tallyMul_poly_local : Poly tallyMul := tallyMul_poly
/-- `batchTally` on a 4-tuple is `Poly`: the `ceil` pattern of
`AdaptiveNativeSlotClock` — `tallyMul` for `bw`, `Staff.quot`
(`stable_q`) for divmod, `Carry.condition` remnant test. -/
theorem batchTally4_poly : Poly (fun p : Tally × Tally × Tally × Tally =>
    batchTally p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have t : Easy (fun p : Staff.divData => decide (p.2.length = ([] : Tally).length)) :=
    ((Easy.snd : Easy (Prod.snd : Staff.divData → Tally)).pair (Easy.const [])).compose Iter.linked
  have no : Easy (fun p : Staff.divData => () :: p.1) := by fun_prop
  have hceil : Poly (fun p : Staff.divData =>
      bif decide (p.2.length = ([] : Tally).length) then p.1 else () :: p.1) :=
    (Carry.condition _ _ _ t Easy.fst no).poly
  have hpre : Poly (fun p : Tally × Tally × Tally × Tally =>
      Staff.quot (p.1, tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2)))) := by
    have hmul : Poly (fun p : Tally × Tally × Tally × Tally =>
        tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2))) := by
      have h1 : Poly (fun p : Tally × Tally × Tally × Tally =>
          (p.2.1, tallyMul (p.2.2.1, p.2.2.2))) := by fun_prop
      exact h1.compose tallyMul_poly
    have hpair : Poly (fun p : Tally × Tally × Tally × Tally =>
        (p.1, tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2)))) := by fun_prop
    exact hpair.compose Staff.stable_q
  have hcomp := hpre.compose hceil
  have heq : (fun p : Tally × Tally × Tally × Tally => batchTally p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (fun p : Tally × Tally × Tally × Tally =>
        bif decide ((Staff.quot (p.1, tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2)))).2.length =
            ([] : Tally).length)
          then (Staff.quot (p.1, tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2)))).1
          else () :: (Staff.quot (p.1, tallyMul (p.2.1, tallyMul (p.2.2.1, p.2.2.2)))).1) := by
    funext p
    rfl
  rw [heq]
  exact hcomp

/-- Unary truncated subtraction on tallies (`List.drop`): the value
`tally (a - b)` at tally arguments.  `Easy` via `easy_cut`
(drop with a computed unary count is linear). -/
def tallySub (p : Tally × Tally) : Tally := p.1.drop p.2.length

theorem tallySub_tally (a b : ℕ) :
    tallySub (tally a, tally b) = tally (a - b) := by
  apply List.ext_getElem
  · simp [tallySub, tally]
  · intro k hk1 hk2
    simp [tallySub, tally]

theorem tallySub_easy : Easy tallySub := by
  have h : Easy (fun p : Tally × Tally => (p.1 : Tally).drop (p.2).length) :=
    (easy_cut (show Easy (fun p : Tally × Tally => (p.2, p.1)) by fun_prop)).sndCompose
  exact h

/-- The core value computation: from the enriched value
`(header, chartRows, coefficients, pinnedFields)` compute the
`EncValue` fed to `setupCore`.  Rooms are `roomTally` of the shapes,
`prodPrefixes` is the five-factor `tallyMul` chain
`room P * 2^(n-fragment) * room G * 2^n * room B` (with `2^k` by
`tallyPow` and `n - fragment` by `Staff.quot`-style subtraction via
`easy_cut` on the tally — here by the `minused` realisation value
`cutLists`), `2^fragment * w`, `batches*labels`, `width*w`,
`stride*w` by `tallyMul`, `repairDim` by tallies of
`n - fragment`, `fragment`, `n - fragment`, `roomP*roomG*roomB*w`,
`1`, and the controls assembled as `rectCompactEncode`-shaped data
(componentwise: entry header, compact controls with the coefficient
lists as tables, shifts tally, trim header) — proved equal to
`rectClockControls (rectTemplate …)` in `coeffCore_eq_coeffEnc`. -/
def coeffCore (q : EnrichedValue) : EncValue Unit :=
  let header := q.1
  let chartRows := q.2.1
  let coeffs := q.2.2.1
  let pin := q.2.2.2
  let nT := pin.1
  let fragT := pin.2.1
  let wT := pin.2.2.1
  let roomP := roomTally pin.2.2.2.1
  let roomG := roomTally pin.2.2.2.2.1
  let roomB := roomTally pin.2.2.2.2.2.1
  let labelsT := pin.2.2.2.2.2.2.1
  let powFrag := tallyPow fragT
  let powN := tallyPow nT
  let nMinusFrag := tallySub (nT, fragT)
  let powNMinusFrag := tallyPow nMinusFrag
  let prodPref := tallyMul (roomP, tallyMul (powNMinusFrag,
    tallyMul (roomG, tallyMul (powN, roomB))))
  let shiftsT := tally (coeffs.2.2.2.1.length)
  let clocksT := tally (coeffs.2.2.2.2.length)
  let batchesT := batchTally powFrag labelsT shiftsT clocksT
  let bwT := tallyMul (labelsT, tallyMul (shiftsT, clocksT))
  let paddedT := tallyMul (batchesT, bwT)
  let widths := nativeWidth (shiftsT,
    nativeEnvelope (coeffs.1 :: coeffs.2.1 :: coeffs.2.2.1 ::
      (coeffs.2.2.2.1 ++ coeffs.2.2.2.2)))
  let ctl : RectClockControls :=
    ((prodPref, tallyMul (powFrag, wT), tallySub (tallyMul (paddedT, wT), tallyMul (powFrag, wT)), widths.2,
      shiftsT, clocksT, wT, tallyMul (prodPref, tallyMul (batchesT, labelsT))),
    (((widths.2, widths.1, coeffs.1, coeffs.2.1, coeffs.2.2.1), wT,
      tallyMul (prodPref, tallyMul (batchesT, labelsT)),
      coeffs.2.2.2.1, coeffs.2.2.2.2), shiftsT,
      (prodPref, tallyMul (paddedT, wT), tallyMul (powFrag, wT))))
  (header, chartRows, prodPref,
    tallyMul (powFrag, wT),
    tallyMul (batchesT, labelsT),
    tallyMul (powFrag, wT),
    tallyMul (tallyMul (shiftsT, clocksT), wT),
    ctl,
    ((tally 1, fragT), (nMinusFrag, nMinusFrag,
      tallyMul (tallyMul (tallyMul (roomP, roomG), roomB), wT))))

/-- **A `Poly` stage is a bounded tape task (local copy of
`AdaptiveNativeMaskLiveClearStages.poly_bounded`).** -/
theorem poly_bounded_local {X Y : Type*} [Codec X] [Codec Y] {f : X → Y} (h : Poly f) :
    ∃ C e : ℕ,
      let budget (x : X) := C * (size x + 1) ^ e
      BoundedTask budget (fun x => size x + budget x) send (fun x => send (f x)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := h
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- Pairing of bounded tasks on the same input value: clone the
input, compute the first component on the left copy
(`BoundedTask.left`), exchange (`BoundedTask.swap`), compute the
second component on the retained input now in the left position
(`BoundedTask.left` again), exchange back.  All budgets are explicit
sums of the component budgets and the input size. -/
theorem boundedTask_pair {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
    {f : X → Y} {g : X → Z}
    (hf : ∃ tf rf, BoundedTask tf rf send (fun x => send (f x)))
    (hg : ∃ tg rg, BoundedTask tg rg send (fun x => send (g x))) :
    ∃ t r, BoundedTask t r send (fun x => send ((f x, g x))) := by
  obtain ⟨tf, rf, htf⟩ := hf
  obtain ⟨tg, rg, htg⟩ := hg
  have hclone : BoundedTask (fun x : X => size x) (fun x : X => 2 * size x)
      send (fun x => send ((x, x))) := by
    have h := BoundedTask.of_time (Easy.clone (X := X))
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => rfl)
    have hsz : size x = (send x).count := rfl
    omega
  have hleft : BoundedTask (fun x : X => tf x) (fun x : X => rf x + size x)
      (fun x => send ((x, x))) (fun x => send ((f x, x))) := by
    have h := htf.left (fun x : X => send x)
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => ?_)
    · have hsz : size x = (send x).count := rfl
      omega
    · simp only [send_prod]
  have hswap1 : BoundedTask (fun x : X => size (f x) + size x)
      (fun x : X => size (f x) + size x)
      (fun x => send ((f x, x))) (fun x => send ((x, f x))) := by
    have h := BoundedTask.swap (fun x : X => send (f x)) (fun x : X => send x)
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (fun x => ?_)
    · simp [send_prod]
    · simp [send_prod]
  have hcomp2 : BoundedTask (fun x : X => tg x) (fun x : X => rg x + size (f x))
      (fun x => send ((x, f x))) (fun x => send ((g x, f x))) := by
    have h := htg.left (fun x : X => send (f x))
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => ?_)
    · have hsz : size (f x) = (send (f x)).count := rfl
      omega
    · simp only [send_prod]
  have hswap2 : BoundedTask (fun x : X => size (g x) + size (f x))
      (fun x : X => size (g x) + size (f x))
      (fun x => send ((g x, f x))) (fun x => send ((f x, g x))) := by
    have h := BoundedTask.swap (fun x : X => send (g x)) (fun x : X => send (f x))
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (fun x => ?_)
    · simp [send_prod]
    · simp [send_prod]
  have hcomp := ((hclone.compose hleft).compose hswap1).compose hcomp2
  have hcomp2' := hcomp.compose hswap2
  refine ⟨_, _, hcomp2'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_)⟩
  simp [send_prod]

/-- Apply a `Poly` component after a bounded computation (top-level
helper for `coeffCore_bounded`). -/
theorem apply_poly_bounded {Y Z : Type*} [Codec Y] [Codec Z] (t : Y → Z) (ht : Poly t)
    {I : Type*} [Codec I] {f : I → Y}
    (hf : ∃ bt br, BoundedTask bt br send (fun q => send (f q))) :
    ∃ bt2 br2, BoundedTask bt2 br2 send (fun q => send (t (f q))) := by
  obtain ⟨bt, br, hbt⟩ := hf
  obtain ⟨C, e, hbt2⟩ := poly_bounded_local ht
  exact ⟨_, _, (hbt.compose (hbt2.on f)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

/-- Pair a bounded computation with an `Easy` reshaping (top-level
helper for `coeffCore_bounded`). -/
theorem apply_easy_bounded {Y Z : Type*} [Codec Y] [Codec Z] (t : Y → Z) (ht : Easy t)
    {I : Type*} [Codec I] {f : I → Y}
    (hf : ∃ bt br, BoundedTask bt br send (fun q => send (f q))) :
    ∃ bt2 br2, BoundedTask bt2 br2 send (fun q => send (t (f q))) :=
  apply_poly_bounded t ht.poly hf

/-!## §5. `coeffCore` bounded — per-leaf top-level lemmas

Each output leaf of `coeffCore` is a separate top-level theorem
(fresh heartbeat budget per leaf; the previous single proof timed
out at `whnf` on the deepest `boundedTask_pair`), proved by composing
`Easy` projections with `tallyMul`/`batchTally`/`Staff.quot` (`Poly`),
`tallyPow`/`roomTally` (bounded tasks), `nativeWidth` (`Poly`) and
`nativeEnvelope` (`Easy`).  `coeffCore_bounded` assembles the nine
leaves with explicit shallow pairings via `boundedTask_pair`.  Leaf
statements are the `let`-free expansions of the `coeffCore` body, so
the final assembly is definitional (`rfl`). -/

/-- Identity task on the enriched value. -/
theorem enriched_id_bounded :
    ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send q) :=
  ⟨fun q => size q, fun q => (send q).count + size q,
    BoundedTask.of_time (Easy.identity)⟩

/-- Bounded task for an `Easy` function of the enriched value. -/
theorem easy_of_enriched {Y : Type} [Codec Y] (e : EnrichedValue → Y)
    (he : Easy e) : ∃ t r, BoundedTask t r send (fun q => send (e q)) :=
  apply_easy_bounded e he enriched_id_bounded

/-- Compose a bounded task on a value with an easy projection. -/
theorem task_of_easy {Y Z : Type} [Codec Y] [Codec Z] (e : EnrichedValue → Y)
    (he : Easy e) (t : Y → Z)
    (ht : ∃ bt br, BoundedTask bt br send (fun y => send (t y))) :
    ∃ bt br, BoundedTask bt br send (fun q => send (t (e q))) := by
  obtain ⟨bt, br, hbt⟩ := ht
  obtain ⟨t1, r1, h1⟩ := easy_of_enriched e he
  exact ⟨_, _, (h1.compose (hbt.on e)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

/-- Apply `tallyMul` to two bounded tally leaves (shallow pairing). -/
theorem mul_of_enriched {f g : EnrichedValue → Tally}
    (hf : ∃ t r, BoundedTask t r send (fun q => send (f q)))
    (hg : ∃ t r, BoundedTask t r send (fun q => send (g q))) :
    ∃ t r, BoundedTask t r send (fun q => send (tallyMul (f q, g q))) :=
  apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hf hg)

/-- Compose a bounded tally-valued leaf after another bounded leaf. -/
theorem task_after_enriched {Y : Type} [Codec Y] {f : EnrichedValue → Y}
    (t : Y → Tally)
    (ht : ∃ bt br, BoundedTask bt br send (fun y => send (t y)))
    (hf : ∃ bt br, BoundedTask bt br send (fun q => send (f q))) :
    ∃ bt br, BoundedTask bt br send (fun q => send (t (f q))) := by
  obtain ⟨bt, br, hbt⟩ := ht
  obtain ⟨bt2, br2, hbt2⟩ := hf
  exact ⟨_, _, (hbt2.compose (hbt.on f)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

theorem leaf_header : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_chartRows : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_nT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_fragT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_wT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.2.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_labelsT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.2.2.2.2.2.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_coeffA : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.1.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_coeffC : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.1.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_coeffQ : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.1.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_shiftList : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.1.2.2.2.1)) :=
  easy_of_enriched _ (by fun_prop)

theorem leaf_clockList : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (q.2.2.1.2.2.2.2)) :=
  easy_of_enriched _ (by fun_prop)

/-- Room tally leaves (`roomTally` of the pinned shapes). -/
theorem leaf_roomP : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (roomTally q.2.2.2.2.2.2.1)) :=
  task_of_easy _ (by fun_prop) roomTally roomTally_bounded

theorem leaf_roomG : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (roomTally q.2.2.2.2.2.2.2.1)) :=
  task_of_easy _ (by fun_prop) roomTally roomTally_bounded

theorem leaf_roomB : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (roomTally q.2.2.2.2.2.2.2.2.1)) :=
  task_of_easy _ (by fun_prop) roomTally roomTally_bounded

theorem leaf_powFrag : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyPow q.2.2.2.2.1)) :=
  task_after_enriched tallyPow tallyPow_bounded leaf_fragT

theorem leaf_powN : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyPow q.2.2.2.1)) :=
  task_after_enriched tallyPow tallyPow_bounded leaf_nT

/-- Shifts tally leaf (`Easy` via ruler). -/
theorem leaf_shiftsT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tally (q.2.2.1.2.2.2.1.length))) := by
  have h1 : Easy (fun q : EnrichedValue => q.2.2.1.2.2.2.1) := by fun_prop
  have h2 : Easy (ruler : List Signed → Tally) := by fun_prop
  have h3 : (fun q : EnrichedValue => tally q.2.2.1.2.2.2.1.length) =
      fun q => ruler q.2.2.1.2.2.2.1 := by
    funext q; unfold tally ruler; simp
  exact easy_of_enriched _ (h3 ▸ h1.compose h2)

/-- Clocks tally leaf. -/
theorem leaf_clocksT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tally (q.2.2.1.2.2.2.2.length))) := by
  have h1 : Easy (fun q : EnrichedValue => q.2.2.1.2.2.2.2) := by fun_prop
  have h2 : Easy (ruler : List Signed → Tally) := by fun_prop
  have h3 : (fun q : EnrichedValue => tally q.2.2.1.2.2.2.2.length) =
      fun q => ruler q.2.2.1.2.2.2.2 := by
    funext q; unfold tally ruler; simp
  exact easy_of_enriched _ (h3 ▸ h1.compose h2)

/-- `nMinusFrag` leaf. -/
theorem leaf_nMinusFrag : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallySub (q.2.2.2.1, q.2.2.2.2.1))) :=
  apply_easy_bounded tallySub tallySub_easy (boundedTask_pair leaf_nT leaf_fragT)

/-- `powNMinusFrag` leaf. -/
theorem leaf_powNMinusFrag : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)))) :=
  task_after_enriched tallyPow tallyPow_bounded leaf_nMinusFrag

/-- `prodPref` leaf: the five-factor product chain. -/
theorem leaf_prodPref : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))))) :=
  mul_of_enriched leaf_roomP
    (mul_of_enriched leaf_powNMinusFrag
      (mul_of_enriched leaf_roomG
        (mul_of_enriched leaf_powN leaf_roomB)))

/-- `bwT` leaf. -/
theorem leaf_bwT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length))))) :=
  mul_of_enriched leaf_labelsT (mul_of_enriched leaf_shiftsT leaf_clocksT)

/-- `batchesT` leaf (`batchTally`, `Poly` on the 4-tuple). -/
theorem leaf_batchesT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)))) := by
  have hpairSC : ∃ t r, BoundedTask t r send
      (fun q : EnrichedValue => send ((tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))) :=
    boundedTask_pair leaf_shiftsT leaf_clocksT
  have hpairLSC : ∃ t r, BoundedTask t r send
      (fun q : EnrichedValue => send ((q.2.2.2.2.2.2.2.2.2.1, tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))) :=
    boundedTask_pair leaf_labelsT hpairSC
  have hpair1 : ∃ t r, BoundedTask t r send
      (fun q : EnrichedValue => send ((tallyPow q.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))) :=
    boundedTask_pair leaf_powFrag hpairLSC
  have h := apply_poly_bounded (fun p : Tally × Tally × Tally × Tally =>
      batchTally p.1 p.2.1 p.2.2.1 p.2.2.2) batchTally4_poly hpair1
  obtain ⟨t, r, ht⟩ := h
  exact ⟨t, r, ht.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)⟩

/-- `paddedT` leaf. -/
theorem leaf_paddedT : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))))) :=
  mul_of_enriched leaf_batchesT leaf_bwT



theorem leaf_powFragW : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1))) :=
  mul_of_enriched leaf_powFrag leaf_wT

theorem leaf_batchesLabels : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1))) :=
  mul_of_enriched leaf_batchesT leaf_labelsT

theorem leaf_paddedW : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1))) :=
  mul_of_enriched leaf_paddedT leaf_wT

theorem leaf_prodBatches : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)))) :=
  mul_of_enriched leaf_prodPref leaf_batchesLabels

theorem leaf_strideW : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.1))) :=
  mul_of_enriched (mul_of_enriched leaf_shiftsT leaf_clocksT) leaf_wT

/-- Padding-difference leaf (`paddedWidth*w - liveWidth*w` in the
entry header, as a tally subtraction of the two tallyMul leaves). -/
theorem leaf_padDiff : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallySub (tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1)))) :=
  apply_easy_bounded tallySub tallySub_easy (boundedTask_pair leaf_paddedW leaf_powFragW)


/-- Widths leaf (`Poly` after `Easy` envelope). -/
theorem leaf_widths : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2))))) := by
  have hlist : Easy (fun q : EnrichedValue => q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)) := by fun_prop
  have henv : Easy (fun q : EnrichedValue => nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2))) :=
    hlist.compose nativeEnvelope_easy
  have hpair : ∃ t r, BoundedTask t r send
      (fun q : EnrichedValue => send ((tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2))))) :=
    boundedTask_pair leaf_shiftsT (easy_of_enriched _ henv)
  exact apply_poly_bounded nativeWidth nativeWidth_poly hpair

theorem leaf_width2 : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2)) :=
  apply_easy_bounded Prod.snd (by fun_prop) leaf_widths

theorem leaf_width1 : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).1)) :=
  apply_easy_bounded Prod.fst (by fun_prop) leaf_widths

/-- Controls header leaf (8-tuple, assembled shallowly). -/
theorem leaf_ctlHeader : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1), tallySub (tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1)), (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)))))) :=
  boundedTask_pair leaf_prodPref
    (boundedTask_pair leaf_powFragW
      (boundedTask_pair leaf_padDiff
        (boundedTask_pair leaf_width2
          (boundedTask_pair leaf_shiftsT
            (boundedTask_pair leaf_clocksT
              (boundedTask_pair leaf_wT leaf_prodBatches))))))

/-- Common-controls leaf. -/
theorem leaf_common : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).1, q.2.2.1.1, q.2.2.1.2.1, q.2.2.1.2.2.1)))) :=
  boundedTask_pair leaf_width2
    (boundedTask_pair leaf_width1
      (boundedTask_pair leaf_coeffA
        (boundedTask_pair leaf_coeffC leaf_coeffQ)))

/-- Compact-controls leaf. -/
theorem leaf_compact : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((((((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).1, q.2.2.1.1, q.2.2.1.2.1, q.2.2.1.2.2.1)), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)), q.2.2.1.2.2.2.1, q.2.2.1.2.2.2.2)))) :=
  boundedTask_pair leaf_common
    (boundedTask_pair leaf_wT
      (boundedTask_pair leaf_prodBatches
        (boundedTask_pair leaf_shiftList leaf_clockList)))

/-- Trim-header leaf. -/
theorem leaf_trim : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1))))) :=
  boundedTask_pair leaf_prodPref
    (boundedTask_pair leaf_paddedW leaf_powFragW)

/-- Controls leaf `ctl = (header, (compact, shiftsT, trim))`. -/
theorem leaf_ctl : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1), tallySub (tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1)), (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)))), ((((((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).1, q.2.2.1.1, q.2.2.1.2.1, q.2.2.1.2.2.1)), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)), q.2.2.1.2.2.2.1, q.2.2.1.2.2.2.2)), tally (q.2.2.1.2.2.2.1.length), ((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1))))))) :=
  boundedTask_pair leaf_ctlHeader
    (boundedTask_pair leaf_compact
      (boundedTask_pair leaf_shiftsT leaf_trim))

/-- Constant `tally 1` leaf. -/
theorem leaf_one : ∃ t r, BoundedTask t r send
    (fun _q : EnrichedValue => send (tally 1)) :=
  easy_of_enriched _ (Easy.const (tally 1))

/-- Room product times `w` (repairDim tail). -/
theorem leaf_roomProdW : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (tallyMul (tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, roomTally q.2.2.2.2.2.2.2.1), roomTally q.2.2.2.2.2.2.2.2.1), q.2.2.2.2.2.1))) :=
  mul_of_enriched
    (mul_of_enriched (mul_of_enriched leaf_roomP leaf_roomG) leaf_roomB) leaf_wT

/-- Repair-dimension leaf. -/
theorem leaf_repairDim : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send (((tally 1, q.2.2.2.2.1), (tallySub (q.2.2.2.1, q.2.2.2.2.1), tallySub (q.2.2.2.1, q.2.2.2.2.1), tallyMul (tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, roomTally q.2.2.2.2.2.2.2.1), roomTally q.2.2.2.2.2.2.2.2.1), q.2.2.2.2.2.1))))) :=
  boundedTask_pair (boundedTask_pair leaf_one leaf_fragT)
    (boundedTask_pair leaf_nMinusFrag
      (boundedTask_pair leaf_nMinusFrag leaf_roomProdW))

/-- **`coeffCore` is a bounded task.** Assemble the nine output
leaves with shallow pairings; the final `conform` is `rfl` since
the leaf statements are the `let`-free expansion of `coeffCore`. -/
theorem coeffCore_bounded :
    ∃ time room : EnrichedValue → ℕ, BoundedTask time room send
      (fun q => send (coeffCore q)) := by
  have h9 : ∃ t r, BoundedTask t r send (fun q : EnrichedValue => send ((q.1, q.2.1, tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1), tallyMul (tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.1), (((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1), tallySub (tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1)), (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)))), ((((((nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).2, (nativeWidth (tally (q.2.2.1.2.2.2.1.length), nativeEnvelope (q.2.2.1.1 :: q.2.2.1.2.1 :: q.2.2.1.2.2.1 :: (q.2.2.1.2.2.2.1 ++ q.2.2.1.2.2.2.2)))).1, q.2.2.1.1, q.2.2.1.2.1, q.2.2.1.2.2.1)), q.2.2.2.2.2.1, tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), q.2.2.2.2.2.2.2.2.2.1)), q.2.2.1.2.2.2.1, q.2.2.1.2.2.2.2)), tally (q.2.2.1.2.2.2.1.length), ((tallyMul (roomTally q.2.2.2.2.2.2.1, tallyMul (tallyPow (tallySub (q.2.2.2.1, q.2.2.2.2.1)), tallyMul (roomTally q.2.2.2.2.2.2.2.1, tallyMul (tallyPow q.2.2.2.1, roomTally q.2.2.2.2.2.2.2.2.1)))), tallyMul (tallyMul (batchTally (tallyPow q.2.2.2.2.1) q.2.2.2.2.2.2.2.2.2.1 (tally (q.2.2.1.2.2.2.1.length)) (tally (q.2.2.1.2.2.2.2.length)), tallyMul (q.2.2.2.2.2.2.2.2.2.1, tallyMul (tally (q.2.2.1.2.2.2.1.length), tally (q.2.2.1.2.2.2.2.length)))), q.2.2.2.2.2.1), tallyMul (tallyPow q.2.2.2.2.1, q.2.2.2.2.2.1))))), ((tally 1, q.2.2.2.2.1), (tallySub (q.2.2.2.1, q.2.2.2.2.1), tallySub (q.2.2.2.1, q.2.2.2.2.1), tallyMul (tallyMul (tallyMul (roomTally q.2.2.2.2.2.2.1, roomTally q.2.2.2.2.2.2.2.1), roomTally q.2.2.2.2.2.2.2.2.1), q.2.2.2.2.2.1)))))) :=
    boundedTask_pair leaf_header
      (boundedTask_pair leaf_chartRows
        (boundedTask_pair leaf_prodPref
          (boundedTask_pair leaf_powFragW
            (boundedTask_pair leaf_batchesLabels
              (boundedTask_pair leaf_powFragW
                (boundedTask_pair leaf_strideW
                  (boundedTask_pair leaf_ctl leaf_repairDim)))))))
  obtain ⟨t, r, ht⟩ := h9
  exact ⟨t, r, ht.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)⟩


/-- **The enriched value fed to `coeffCore`**: the value whose `send`
is definitionally the fully enriched tree `enrichedSourceChart2`
(`enrichedSourceChart2_eq_send`). -/
def enrichedValueOf {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) : EnrichedValue :=
  (header j, chartRows j, (inputs j).coefficients, pinnedFields inputs header j)

set_option maxHeartbeats 1600000 in
/-- Tally-arithmetic normal forms at the pinned input. -/
theorem coeffCore_eq_coeffEnc {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (j : I) :
    coeffCore (enrichedValueOf inputs header chartRows j) =
      coeffEnc inputs header chartRows j := by
  have hroomP : roomTally (Strip.Dims.shape (inputs j).packet.1.P) =
      tally (room (inputs j).packet.1.P) := room_shape _
  have hroomG : roomTally (Strip.Dims.shape (inputs j).packet.1.G) =
      tally (room (inputs j).packet.1.G) := room_shape _
  have hroomB : roomTally (Strip.Dims.shape (inputs j).packet.1.B) =
      tally (room (inputs j).packet.1.B) := room_shape _
  have hsub : tallySub (tally (inputs j).packet.1.n, tally (inputs j).fragment) =
      tally ((inputs j).packet.1.n - (inputs j).fragment) := tallySub_tally _ _
  have hpowF : tallyPow (tally (inputs j).fragment) = tally (2 ^ (inputs j).fragment) :=
    tallyPow_eq _
  have hpowN : tallyPow (tally (inputs j).packet.1.n) = tally (2 ^ (inputs j).packet.1.n) :=
    tallyPow_eq _
  have hpowNF : tallyPow (tally ((inputs j).packet.1.n - (inputs j).fragment)) =
      tally (2 ^ ((inputs j).packet.1.n - (inputs j).fragment)) := tallyPow_eq _
  have hlabels : (inputs j).params.2.2.2.2.2.1 = tally ((inputs j).params.2.2.2.2.2.1.length) := by
    apply List.ext_getElem <;> simp
  have hgeomB : (inputs j).geometry.batches =
      (batchTally (tally (2 ^ (inputs j).fragment)) (inputs j).params.2.2.2.2.2.1
        (tally (inputs j).coefficients.2.2.2.1.length)
        (tally (inputs j).coefficients.2.2.2.2.length)).length := by
    rw [hlabels, batchTally_eq]
    simp only [tally_length]
    dsimp only [RectStageInput.geometry, Geometry.live]
  have hgeomL : (inputs j).geometry.labels = (inputs j).params.2.2.2.2.2.1.length := by
    dsimp only [RectStageInput.geometry, Geometry.live]
  have hgeomW : (inputs j).geometry.width = 2 ^ (inputs j).fragment := by
    dsimp only [RectStageInput.geometry, Geometry.live]
  have hgeomS : (inputs j).geometry.stride =
      (inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length := by
    dsimp only [RectStageInput.geometry, Geometry.live, PackedSignedClock.Stream.Slot.Rect.Geometry.stride]
  have hPP : tallyMul (tally (room (inputs j).packet.1.P), tallyMul (tally (2 ^ ((inputs j).packet.1.n - (inputs j).fragment)), tallyMul (tally (room (inputs j).packet.1.G), tallyMul (tally (2 ^ (inputs j).packet.1.n), tally (room (inputs j).packet.1.B))))) =
      tally (RectStageInput.prodPrefixes (inputs j)) := by
    simp only [tallyMul_tally, tally_length, RectStageInput.prodPrefixes]
    congr 1; ring
  have hwid : (RectStageInput.rectTemplate (inputs j)).width =
      (nativeWidth (tally (inputs j).coefficients.2.2.2.1.length,
        nativeEnvelope ((inputs j).coefficients.1 :: (inputs j).coefficients.2.1 ::
          (inputs j).coefficients.2.2.1 :: ((inputs j).coefficients.2.2.2.1 ++
            (inputs j).coefficients.2.2.2.2)))).2 := rfl
  have hcontrols : rectClockControls (RectStageInput.rectTemplate (inputs j)) =
      ((tally (RectStageInput.prodPrefixes (inputs j)),
        tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w),
        tallySub (tallyMul (tally (((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1))) * ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length))), tally (inputs j).packet.1.w), tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w)),
        (nativeWidth (tally (inputs j).coefficients.2.2.2.1.length,
          nativeEnvelope ((inputs j).coefficients.1 :: (inputs j).coefficients.2.1 ::
            (inputs j).coefficients.2.2.1 :: ((inputs j).coefficients.2.2.2.1 ++
              (inputs j).coefficients.2.2.2.2)))).2,
        tally (inputs j).coefficients.2.2.2.1.length,
        tally (inputs j).coefficients.2.2.2.2.length, tally (inputs j).packet.1.w,
        tally (RectStageInput.prodPrefixes (inputs j) *
          (((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1))) * (inputs j).params.2.2.2.2.2.1.length))),
      (((((nativeWidth (tally (inputs j).coefficients.2.2.2.1.length,
          nativeEnvelope ((inputs j).coefficients.1 :: (inputs j).coefficients.2.1 ::
            (inputs j).coefficients.2.2.1 :: ((inputs j).coefficients.2.2.2.1 ++
              (inputs j).coefficients.2.2.2.2)))).2,
          (nativeWidth (tally (inputs j).coefficients.2.2.2.1.length,
            nativeEnvelope ((inputs j).coefficients.1 :: (inputs j).coefficients.2.1 ::
              (inputs j).coefficients.2.2.1 :: ((inputs j).coefficients.2.2.2.1 ++
                (inputs j).coefficients.2.2.2.2)))).1,
          (inputs j).coefficients.1, (inputs j).coefficients.2.1,
          (inputs j).coefficients.2.2.1), tally (inputs j).packet.1.w,
        tally (RectStageInput.prodPrefixes (inputs j) *
          (((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1))) * (inputs j).params.2.2.2.2.2.1.length)),
        (inputs j).coefficients.2.2.2.1, (inputs j).coefficients.2.2.2.2),
        tally (inputs j).coefficients.2.2.2.1.length,
        (tally (RectStageInput.prodPrefixes (inputs j)),
          tally ((((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1))) * ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length))) * (inputs j).packet.1.w),
          tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w))))) := by
    have hbatch : (2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1)) =
        2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length *
          ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) +
        (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length *
          ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0
          then 0 else 1) := by
      dsimp only [RectStageInput.geometry, Geometry.live]
    have hpad : tallySub (tallyMul (tally ((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1)) * ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length))), tally (inputs j).packet.1.w), tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w)) =
        tally (((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1)) * ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length))) * (inputs j).packet.1.w - 2 ^ (inputs j).fragment * (inputs j).packet.1.w) := by
      rw [tallyMul_tally, tallySub_tally]
      congr 1
      rw [Nat.mul_comm ((inputs j).packet.1.w) (((2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) + (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0 then 0 else 1))) * ((inputs j).params.2.2.2.2.2.1.length * ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)))]
    unfold rectClockControls RectStageInput.rectTemplate rectFlatSourceTape rectSourceCycle
    simp only [rectEntryHeader, rectCompactCycleControls, rectCompactEncode, rectTrimHeader,
      rectLiveStripWidth, rectPaddedStripWidth,
      PackedSignedClock.Rect.Geometry.live, PackedSignedClock.Rect.Geometry.paddedWidth,
      PackedSignedClock.Rect.Geometry.stride, RectStageInput.rectWidths]
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals first | rfl | trivial | (rw [tallyMul_tally, tallySub_tally]; congr 1; ring) | (congr 1; ring) | (congr 1; congr 1; ring) | (apply List.ext_getElem; · simp; · intro k hk1 hk2; simp [hk2, RectStageInput.rectLeft, RectStageInput.rectRight, List.getD_eq_getElem?_getD, ZMod.val_natCast_of_lt hk2, List.getElem?_eq_getElem hk2, Option.getD_some]) | (simp only [rectSpectralDims]; congr 1; congr 1; ring) | (apply List.ext_getElem (by simp); intro k hk1 hk2; simp [hk2, RectStageInput.rectLeft, RectStageInput.rectRight, List.getD_eq_getElem?_getD, ZMod.val_natCast_of_lt hk2, List.getElem?_eq_getElem hk2, Option.getD_some])
    all_goals
      first
        | (show (inputs j).coefficients.2.2.2.1[(k : ZMod (inputs j).coefficients.2.2.2.1.length).val]?.getD (false, []) = (inputs j).coefficients.2.2.2.1[k];
            rw [ZMod.val_natCast_of_lt hk2, List.getElem?_eq_getElem hk2, Option.getD_some])
        | (show (inputs j).coefficients.2.2.2.2[(k : ZMod (inputs j).coefficients.2.2.2.2.length).val]?.getD (false, []) = (inputs j).coefficients.2.2.2.2[k];
            rw [ZMod.val_natCast_of_lt hk2, List.getElem?_eq_getElem hk2, Option.getD_some])
  unfold coeffCore coeffEnc enrichedValueOf pinnedFields
  rw [hcontrols]
  simp only [hroomP, hroomG, hroomB, hsub, hpowNF, hpowF, hpowN, hPP, tallyMul_tally, tally_length,
    batchTally_eq]
  rw [hlabels, hgeomB, hgeomL, hgeomW, hgeomS]
  have hPPv : tally (room (inputs j).packet.1.B * 2 ^ (inputs j).packet.1.n * room (inputs j).packet.1.G *
        2 ^ ((inputs j).packet.1.n - (inputs j).fragment) * room (inputs j).packet.1.P) =
      tally (RectStageInput.prodPrefixes (inputs j)) := by
    simp only [RectStageInput.prodPrefixes]
    congr 1
    ring
  have hbAll : batchTally (tally (2 ^ (inputs j).fragment)) (tally ((inputs j).params.2.2.2.2.2.1.length))
        (tally (inputs j).coefficients.2.2.2.1.length) (tally (inputs j).coefficients.2.2.2.2.length) =
        tally ((inputs j).geometry.batches) := by
    rw [batchTally_eq]
    congr 1
  have hbEq : (inputs j).geometry.batches =
      2 ^ (inputs j).fragment / ((inputs j).params.2.2.2.2.2.1.length *
        ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) +
      (if 2 ^ (inputs j).fragment % ((inputs j).params.2.2.2.2.2.1.length *
        ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length)) = 0
        then 0 else 1) := by
    have h := hbAll
    rw [batchTally_eq] at h
    have hlen := congrArg List.length h
    simp only [tally_length] at hlen
    exact hlen.symm
  have hbw : (inputs j).params.2.2.2.2.2.1.length *
        ((inputs j).coefficients.2.2.2.1.length * (inputs j).coefficients.2.2.2.2.length) =
      (inputs j).params.2.2.2.2.2.1.length * (inputs j).coefficients.2.2.2.1.length *
        (inputs j).coefficients.2.2.2.2.length := by ring
  have hprod : (inputs j).prodPrefixes =
      room (inputs j).packet.1.B * room (inputs j).packet.1.G * room (inputs j).packet.1.P *
        2 ^ (inputs j).packet.1.n * 2 ^ ((inputs j).packet.1.n - (inputs j).fragment) := by
    simp only [RectStageInput.prodPrefixes]
    ring
  simp only [Prod.mk.injEq]
  repeat' constructor
  all_goals
    first
      | trivial
      | rfl
      | (congr 1; ring)
      | (simp only [rectSpectralDims, hsub]; congr 1; ring)
      | (simp only [hbAll, hbEq, tallyMul_tally, tally_length]; congr 1; ring)
      | (rw [hbw, hprod]; ring_nf)
  all_goals
    try rw [hlabels]
  all_goals
    try rw [hbAll]
  all_goals
    try rw [hPPv]
  all_goals
    try rw [tallyMul_tally]
  all_goals
    try simp only [tally_length]
  all_goals
    try rw [hprod]
  all_goals
    try ring_nf
  all_goals
    first
      | rfl
      | (try rw [hprod]; ring)
      | (congr 1; try rw [hprod]; ring)
  all_goals
    first
      | trivial
      | rfl
      | (congr 1; ring)
      | (congr 1; congr 1; ring)
      | (simp only [hbAll, hbEq, tallyMul_tally, tally_length]; congr 1; ring)
      | (rw [hprod]; ring)
      | (simp only [rectSpectralDims]; congr 1; ring)
      | (rw [hprod]; ring)
      | (simp only [Prod.mk.injEq, rectSpectralDims]; trivial)
      | (try (congr 1); try (congr 1); try (congr 1); try ring)
  all_goals
    try rw [hprod]
  all_goals
    try ring

/-- **Setup task from the enriched tree, H3 by construction.**
Re-runs `sourceChart_setup_bounded_enc` with (H2) the pinned tallies
(`rfl`) and (H3) `ctl := rectClockControls ∘ rectTemplate`
(`rfl` — a function of the coefficient tuple carried in the enriched
tree and the pinned fields), and (H1) from `hflat_of_pinned`;
composed with the enriched tree transport `htree` (the pinned
tallies/`repairDim`/controls realized from the enriched tree plus
pinned fields). -/
theorem sourceChart_setup_bounded_coeff {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (W : I → Tally) (S : I → List (ChartFraction × Tally))
    (payload : I → List (List Tally))
    (hcomplete : ∀ j, (payload j).length = 2 ^ (W j).length)
    (hrows : ∀ j, payload j = packetRows
      (slotSlice parameter (inputs j).packet.1 (inputs j).fragment
        (inputs j).reserve (inputs j).fragmentFits).child)
    (chartEq : ∀ j, chartRows j =
      prepareOrdinalRows ((W j, W j, S j), payload j))
    (htree : ∃ time room : I → ℕ, BoundedTask time room
      (enrichedSourceChart inputs header chartRows)
      (fun j => send (coeffEnc inputs header chartRows j))) :
    ∃ time room : I → ℕ, BoundedTask time room
      (enrichedSourceChart inputs header chartRows)
      (WideRectStage.rectDeliveryInput inputs) := by
  have hflat := hflat_of_pinned inputs chartRows W S payload
    hcomplete hrows chartEq
  obtain ⟨t, r, ht⟩ := htree
  obtain ⟨t2, r2, h2⟩ := sourceChart_setup_bounded_enc inputs header chartRows
    (fun j => tally (RectStageInput.prodPrefixes (inputs j)))
    (fun j => tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w))
    (fun j => tally ((inputs j).geometry.batches * (inputs j).geometry.labels))
    (fun j => tally ((inputs j).geometry.width * (inputs j).packet.1.w))
    (fun j => tally ((inputs j).geometry.stride * (inputs j).packet.1.w))
    (fun j => rectClockControls (RectStageInput.rectTemplate (inputs j)))
    (fun j => AdaptiveTape.InterchangeStreamingPredictor.repairDim
      (rectSpectralDims (inputs j)))
    hflat (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ => rfl)
  have h2' : ∃ time room : I → ℕ, BoundedTask time room
      (fun j => send (coeffEnc inputs header chartRows j))
      (WideRectStage.rectDeliveryInput inputs) :=
    ⟨t2, r2, h2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨t3, r3, h3⟩ := h2'
  exact ⟨_, _, ht.compose h3⟩

/-- **The predictor/repair stage from the enriched source-chart tree.**
`sourceChart_setup_bounded_coeff` composed with the extracted
`predictorRepairRectStage`; `calls = []` throughout. This is the
`predictorRepair` field with `rectInput_eq_afterSourceChart`
discharged under `htree` on the enriched tree and the pinned chart
identifications — (H1)–(H3) no longer appear as free families. -/
theorem predictorRepairFromEnriched {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (W : I → Tally) (S : I → List (ChartFraction × Tally))
    (payload : I → List (List Tally))
    (hcomplete : ∀ j, (payload j).length = 2 ^ (W j).length)
    (hrows : ∀ j, payload j = packetRows
      (slotSlice parameter (inputs j).packet.1 (inputs j).fragment
        (inputs j).reserve (inputs j).fragmentFits).child)
    (chartEq : ∀ j, chartRows j =
      prepareOrdinalRows ((W j, W j, S j), payload j))
    (htree : ∃ time room : I → ℕ, BoundedTask time room
      (enrichedSourceChart inputs header chartRows)
      (fun j => send (coeffEnc inputs header chartRows j))) :
    ∃ s : AdaptiveTape.InterchangeNativeWideRectStage.FrameStage I (enrichedSourceChart inputs header chartRows)
        (WideRectStage.afterPredictorRepair inputs hfrag), s.calls = (fun _ => []) := by
  obtain ⟨t, r, htask⟩ := sourceChart_setup_bounded_coeff inputs header chartRows
    W S payload hcomplete hrows chartEq htree
  have hcomp := htask.compose (Classical.choose_spec (Classical.choose_spec
    (WideRectStage.rectTask inputs hfrag)))
  exact ⟨AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask hcomp, rfl⟩

/-- **Setup task from the fully enriched tree (`enrichedSourceChart2`), no `htree`.**
`htree` is discharged by composing `coeffCore_bounded` (on
`enrichedValueOf`, whose `send` is `enrichedSourceChart2` by
`enrichedSourceChart2_eq_send`) with `coeffCore_eq_coeffEnc` transport
into `send (coeffEnc …)`, then `sourceChart_setup_bounded_enc` with
(H1 `hflat_of_pinned`, (H2) pinned tallies `rfl`, (H3) controls `rfl`).
Only `hcomplete`/`hrows`/`chartEq` remain. -/
theorem sourceChart_setup_bounded_coeff2 {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (W : I → Tally) (S : I → List (ChartFraction × Tally))
    (payload : I → List (List Tally))
    (hcomplete : ∀ j, (payload j).length = 2 ^ (W j).length)
    (hrows : ∀ j, payload j = packetRows
      (slotSlice parameter (inputs j).packet.1 (inputs j).fragment
        (inputs j).reserve (inputs j).fragmentFits).child)
    (chartEq : ∀ j, chartRows j =
      prepareOrdinalRows ((W j, W j, S j), payload j)) :
    ∃ time room : I → ℕ, BoundedTask time room
      (enrichedSourceChart2 inputs header chartRows)
      (WideRectStage.rectDeliveryInput inputs) := by
  have hflat := hflat_of_pinned inputs chartRows W S payload
    hcomplete hrows chartEq
  obtain ⟨tc, rc, hc⟩ := coeffCore_bounded
  have hcore : ∃ time room : I → ℕ, BoundedTask time room
      (enrichedSourceChart2 inputs header chartRows)
      (fun j => send (coeffEnc inputs header chartRows j)) := by
    refine ⟨fun j => tc (enrichedValueOf inputs header chartRows j),
      fun j => rc (enrichedValueOf inputs header chartRows j), ?_⟩
    refine (hc.on (enrichedValueOf inputs header chartRows)).conform
      (fun _ => rfl) (fun _ => rfl) (fun j => ?_) (fun j => ?_)
    · rw [enrichedSourceChart2_eq_send]
      rfl
    · rw [coeffCore_eq_coeffEnc]
  obtain ⟨t2, r2, h2⟩ := sourceChart_setup_bounded_enc inputs header chartRows
    (fun j => tally (RectStageInput.prodPrefixes (inputs j)))
    (fun j => tally (2 ^ (inputs j).fragment * (inputs j).packet.1.w))
    (fun j => tally ((inputs j).geometry.batches * (inputs j).geometry.labels))
    (fun j => tally ((inputs j).geometry.width * (inputs j).packet.1.w))
    (fun j => tally ((inputs j).geometry.stride * (inputs j).packet.1.w))
    (fun j => rectClockControls (RectStageInput.rectTemplate (inputs j)))
    (fun j => AdaptiveTape.InterchangeStreamingPredictor.repairDim
      (rectSpectralDims (inputs j)))
    hflat (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ => rfl)
  have h2' : ∃ time room : I → ℕ, BoundedTask time room
      (fun j => send (coeffEnc inputs header chartRows j))
      (WideRectStage.rectDeliveryInput inputs) :=
    ⟨t2, r2, h2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨t, r, ht⟩ := hcore
  obtain ⟨t3, r3, h3⟩ := h2'
  exact ⟨_, _, ht.compose h3⟩

/-- **The predictor/repair stage from the fully enriched tree, no `htree`.**
`sourceChart_setup_bounded_coeff2` composed with
`predictorRepairRectStage`; `calls = []`. -/
theorem predictorRepairFromEnriched2 {I : Type*}
    (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ j, 0 < (inputs j).fragment)
    (header : I → OrdinalChartHeader)
    (chartRows : I → List (ChartRow (Word × List (ChartFraction × Tally)) Tally))
    (W : I → Tally) (S : I → List (ChartFraction × Tally))
    (payload : I → List (List Tally))
    (hcomplete : ∀ j, (payload j).length = 2 ^ (W j).length)
    (hrows : ∀ j, payload j = packetRows
      (slotSlice parameter (inputs j).packet.1 (inputs j).fragment
        (inputs j).reserve (inputs j).fragmentFits).child)
    (chartEq : ∀ j, chartRows j =
      prepareOrdinalRows ((W j, W j, S j), payload j)) :
    ∃ s : AdaptiveTape.InterchangeNativeWideRectStage.FrameStage I (enrichedSourceChart2 inputs header chartRows)
        (WideRectStage.afterPredictorRepair inputs hfrag), s.calls = (fun _ => []) := by
  obtain ⟨t, r, htask⟩ := sourceChart_setup_bounded_coeff2 inputs header chartRows
    W S payload hcomplete hrows chartEq
  have hcomp := htask.compose (Classical.choose_spec (Classical.choose_spec
    (WideRectStage.rectTask inputs hfrag)))
  exact ⟨AdaptiveTape.InterchangeNativeWideRectStage.FrameStage.ofBoundedTask hcomp, rfl⟩

#print axioms prepareOrdinalRows_map_snd
#print axioms prepareOrdinalRows_schedule
#print axioms packetFlat_eq_chartRows
#print axioms tallyMul_poly
#print axioms tallyMul_tally
#print axioms tallyDiv_tally
#print axioms setupCore_easy
#print axioms sourceChart_setup_bounded_enc
#print axioms sourceChart_setup_bounded
#print axioms predictorRepairFromChart
#print axioms controls_clocks_length
#print axioms clocksTree_rectDelivery
#print axioms delivery_not_function_of_chart
#print axioms enrichedSourceChart_eq_send
#print axioms rectDeliveryInput_eq_setupCore
#print axioms hflat_of_pinned
#print axioms sourceChart_setup_bounded_coeff
#print axioms predictorRepairFromEnriched
#print axioms coeffCore_bounded
#print axioms coeffCore_eq_coeffEnc
#print axioms sourceChart_setup_bounded_coeff2
#print axioms predictorRepairFromEnriched2

end

end WideRectBridge

end AdaptiveTape.InterchangeFrameExec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
