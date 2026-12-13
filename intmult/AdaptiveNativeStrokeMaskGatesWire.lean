/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokeMask
import AdaptiveNativePriceStep
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# Coded `StrokeMask.maskGates` as a `Poly` wire on `(tally index, active)` entries

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates; the masked exchange of `StrokeCross.cross` in the middle is
`maskGates (fun a => Pt.live r a ∧ a ≠ b.z)` over `StrokeScript.axes`), this
file emits the actual list `StrokeMask.maskGates P L =
(L.filter P).map Gate.across` in physical gate codes, using the opcode
convention of `StrokeFanWireSlim40.gateCode` (`across a` ↦
`(tally 2, tally (axisIndex p k a).val, tally 0, tally 0)`).

* `maskEntry (idx, active)` emits the `across` code for `idx` iff `active`,
  and `[]` otherwise; `maskWire` maps it over the ordered list and flattens.
  On `L.map (fun a => (tally (axisIndex p k a).val, decide (P a)))` it returns
  exactly `(StrokeMask.maskGates P L).map gateCode`, for arbitrary `L`, `P`
  (decidable) and all parameters `p k n m` (nothing hardcoded).
* `maskWireEx (excludedTally, entries)` additionally drops the entry whose
  index tally has the same length as the excluded tally (length equality on
  `tally (axisIndex ..)` tallies is axis equality, `axisIndex` being
  injective).  On actual tallies with excluded axis `e` it returns exactly
  `(StrokeMask.maskGates (fun a => P a ∧ a ≠ e) L).map gateCode` — the
  `StrokeCross.cross` middle predicate shape.

Both wires are `Code.Poly` (per-entry `Poly.choose` on the active/length
tests, `Poly.push`/`Poly.maps` over the list, flatten).  No downstream
imports; namespace `AdaptiveTape.StrokeMinor.StrokeMaskWireSlim41`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeMaskWireSlim41

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40

variable {p k n m : ℕ}

/-! ## Per-entry masked gate code -/

/-- One masked entry: the `across` gate code of its index tally iff active. -/
def maskEntry (e : Tally × Bool) : List GateCode :=
  bif e.2 then [(tally 2, e.1, tally 0, tally 0)] else []

/-- **`maskEntry` is `Poly`**: `Poly.choose` on its own active flag between
the singleton `across` code and the empty list. -/
theorem maskEntry_poly : Poly maskEntry := by
  have htest : Poly (fun e : Tally × Bool => e.2) := Easy.snd.poly
  have hfull : Poly (fun e : Tally × Bool =>
      ([(tally 2, e.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  have hnil : Poly (fun _ : Tally × Bool => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  unfold maskEntry
  exact Poly.choose htest hfull hnil

/-- Exact code of one actual entry: the `gateCode`-coded `across` gate iff
`P a` holds, empty otherwise. -/
theorem maskEntry_actual {P : Axis p k → Prop} [DecidablePred P] (a : Axis p k) :
    maskEntry (tally (axisIndex p k a).val, decide (P a)) =
      bif decide (P a) then
        [gateCode (.across a : Gate p k n m)] else [] := by
  by_cases h : P a <;> simp [maskEntry, h, gateCode_across]

/-! ## The mask wire -/

/-- The mask wire: emit each entry's coded `across` gate iff active, in
list order (no reversal). -/
def maskWire (l : List (Tally × Bool)) : List GateCode :=
  (l.map maskEntry).flatten

/-- **`maskWire` is `Poly`**, uniformly in the ordered entry list:
`Poly.maps maskEntry` composed with `Easy.flatten`. -/
theorem maskWire_poly : Poly maskWire := by
  unfold maskWire
  exact (Poly.maps maskEntry maskEntry_poly).compose
    (Easy.flatten (X := GateCode)).poly

/-- **Exact coded mask gates**: on the actual `(tally (axisIndex p k a).val,
decide (P a))` entries over an arbitrary axis list `L`, `maskWire` outputs
exactly `(StrokeMask.maskGates P L).map gateCode`. -/
theorem maskWire_eq_map_gateCode {P : Axis p k → Prop} [DecidablePred P]
    (L : List (Axis p k)) :
    maskWire (L.map (fun a => (tally (axisIndex p k a).val, decide (P a)))) =
      (StrokeMask.maskGates (n := n) (m := m) P L).map gateCode := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hhead : maskWire ((a :: L).map
          (fun a => (tally (axisIndex p k a).val, decide (P a)))) =
        maskEntry (tally (axisIndex p k a).val, decide (P a)) ++
          maskWire (L.map (fun a => (tally (axisIndex p k a).val, decide (P a)))) := rfl
    rw [hhead, ih, maskEntry_actual (n := n) (m := m) a]
    by_cases h : P a
    · have hf : StrokeMask.maskGates (n := n) (m := m) P (a :: L) =
          (Gate.across a : Gate p k n m) ::
            StrokeMask.maskGates (n := n) (m := m) P L := by
        simp [StrokeMask.maskGates, h]
      rw [hf]
      simp [h]
    · have hf : StrokeMask.maskGates (n := n) (m := m) P (a :: L) =
          StrokeMask.maskGates (n := n) (m := m) P L := by
        simp [StrokeMask.maskGates, h]
      rw [hf]
      simp [h]

theorem maskWire_length {P : Axis p k → Prop} [DecidablePred P]
    (L : List (Axis p k)) :
    (maskWire (L.map (fun a => (tally (axisIndex p k a).val, decide (P a))))).length =
      (StrokeMask.maskGates (n := n) (m := m) P L).length := by
  rw [maskWire_eq_map_gateCode, List.length_map]

/-! ## Exclusion of one tally by equality -/

/-- Keep test for the excluding wire: active, and the index tally length
differs from the excluded tally length. -/
def keepEx (q : Tally × (Tally × Bool)) : Bool :=
  q.2.2 && !decide (q.2.1.length = q.1.length)

/-- **`keepEx` is `Poly`**: the active flag, the equal-length test
(`Iter.linked` after swapping the pair), negation and conjunction, all
`Easy`/`Poly` leaves. -/
theorem keepEx_poly : Poly keepEx := by
  have hact : Poly (fun q : Tally × (Tally × Bool) => q.2.2) := by fun_prop
  have heq : Poly (fun q : Tally × (Tally × Bool) =>
      decide (q.2.1.length = q.1.length)) := by
    have hprep : Poly (fun q : Tally × (Tally × Bool) =>
        ((q.2.1, q.1) : Tally × Tally)) := by fun_prop
    exact hprep.compose Iter.linked.poly
  have hnot : Poly (fun q : Tally × (Tally × Bool) =>
      !decide (q.2.1.length = q.1.length)) :=
    heq.compose (Easy.finite (fun b : Bool => !b)).poly
  have hkeep : Poly (fun q : Tally × (Tally × Bool) =>
      (q.2.2 && !decide (q.2.1.length = q.1.length))) :=
    (hact.pair hnot).compose
      (Easy.finite (fun b : Bool × Bool => b.1 && b.2)).poly
  exact hkeep

/-- One excluding entry: the `across` code iff active and its index tally
length differs from the common excluded tally. -/
def maskEntryEx (q : Tally × (Tally × Bool)) : List GateCode :=
  bif keepEx q then [(tally 2, q.2.1, tally 0, tally 0)] else []

/-- **`maskEntryEx` is `Poly`**: `Poly.choose` on `keepEx`. -/
theorem maskEntryEx_poly : Poly maskEntryEx := by
  have hfull : Poly (fun q : Tally × (Tally × Bool) =>
      ([(tally 2, q.2.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  have hnil : Poly (fun _ : Tally × (Tally × Bool) => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  unfold maskEntryEx
  exact Poly.choose keepEx_poly hfull hnil

/-- Exact code of one actual excluding entry: the coded `across` gate iff
`P a ∧ a ≠ e`, empty otherwise (tally lengths are `axisIndex` values, and
`axisIndex` is injective). -/
theorem maskEntryEx_actual {P : Axis p k → Prop} [DecidablePred P]
    (e a : Axis p k) :
    maskEntryEx (tally (axisIndex p k e).val,
        (tally (axisIndex p k a).val, decide (P a))) =
      bif decide (P a ∧ a ≠ e) then
        [gateCode (.across a : Gate p k n m)] else [] := by
  by_cases hP : P a <;> by_cases hne : a = e
  · subst hne
    simp [maskEntryEx, keepEx, hP]
  · have hneq : (axisIndex p k a).val ≠ (axisIndex p k e).val := by
      intro hv
      exact hne ((axisIndex p k).injective (Fin.ext hv))
    have hlen : ¬ ((tally (axisIndex p k a).val).length =
        (tally (axisIndex p k e).val).length) := by
      simp only [tally_length]
      exact hneq
    simp [maskEntryEx, keepEx, hP, hne, hlen, hneq, gateCode_across]
  · simp [maskEntryEx, keepEx, hP, hne]
  · simp [maskEntryEx, keepEx, hP, hne]

/-! ## The excluding mask wire -/

/-- The excluding mask wire: push `maskEntryEx` over the entries at the
common excluded tally, then flatten. -/
def maskWireEx (q : Tally × List (Tally × Bool)) : List GateCode :=
  (polyPush maskEntryEx q).flatten

/-- **`maskWireEx` is `Poly`**, uniformly in the excluded tally and the
ordered entry list: `Poly.push maskEntryEx` composed with `Easy.flatten`. -/
theorem maskWireEx_poly : Poly maskWireEx := by
  have hpush : Poly (polyPush maskEntryEx) :=
    Poly.push ([] : Tally) (([] : Tally), false) maskEntryEx_poly
  exact hpush.compose (Easy.flatten (X := GateCode)).poly

/-- **Exact coded mask gates with exclusion**: on the actual entries over
an arbitrary axis list `L`, with the excluded tally
`tally (axisIndex p k e).val`, `maskWireEx` outputs exactly
`(StrokeMask.maskGates (fun a => P a ∧ a ≠ e) L).map gateCode`. -/
theorem maskWireEx_eq_map_gateCode {P : Axis p k → Prop} [DecidablePred P]
    (e : Axis p k) (L : List (Axis p k)) :
    maskWireEx (tally (axisIndex p k e).val,
        L.map (fun a => (tally (axisIndex p k a).val, decide (P a)))) =
      (StrokeMask.maskGates (n := n) (m := m) (fun a => P a ∧ a ≠ e) L).map
        gateCode := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hhead : maskWireEx (tally (axisIndex p k e).val,
          (a :: L).map (fun a => (tally (axisIndex p k a).val, decide (P a)))) =
        maskEntryEx (tally (axisIndex p k e).val,
            (tally (axisIndex p k a).val, decide (P a))) ++
          maskWireEx (tally (axisIndex p k e).val,
            L.map (fun a => (tally (axisIndex p k a).val, decide (P a)))) := rfl
    rw [hhead, ih, maskEntryEx_actual (n := n) (m := m) e a]
    by_cases h : P a ∧ a ≠ e
    · have hf : StrokeMask.maskGates (n := n) (m := m)
            (fun a => P a ∧ a ≠ e) (a :: L) =
          (Gate.across a : Gate p k n m) :: StrokeMask.maskGates (n := n) (m := m)
            (fun a => P a ∧ a ≠ e) L := by
        simp [StrokeMask.maskGates, h]
      rw [hf]
      simp [h]
    · have hf : StrokeMask.maskGates (n := n) (m := m)
            (fun a => P a ∧ a ≠ e) (a :: L) =
          StrokeMask.maskGates (n := n) (m := m) (fun a => P a ∧ a ≠ e) L := by
        simp [StrokeMask.maskGates, h]
      rw [hf]
      simp [h]

theorem maskWireEx_length {P : Axis p k → Prop} [DecidablePred P]
    (e : Axis p k) (L : List (Axis p k)) :
    (maskWireEx (tally (axisIndex p k e).val,
        L.map (fun a => (tally (axisIndex p k a).val, decide (P a))))).length =
      (StrokeMask.maskGates (n := n) (m := m)
        (fun a => P a ∧ a ≠ e) L).length := by
  rw [maskWireEx_eq_map_gateCode, List.length_map]

#print axioms maskEntry_poly
#print axioms maskEntry_actual
#print axioms maskWire_poly
#print axioms maskWire_eq_map_gateCode
#print axioms maskWire_length
#print axioms keepEx_poly
#print axioms maskEntryEx_poly
#print axioms maskEntryEx_actual
#print axioms maskWireEx_poly
#print axioms maskWireEx_eq_map_gateCode
#print axioms maskWireEx_length

end AdaptiveTape.StrokeMinor.StrokeMaskWireSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
