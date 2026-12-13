/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFan
import AdaptiveNativePriceStep
import OAI.Computability.IntegerMultiplication.Code.Pace

/-! # Coded `StrokeFan.fan` / `fanBlock` lists as `Poly` physical wires

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), the explicit stroke fan of `AdaptiveNativeStrokeFan`
(`fanBlock b u a = if a = b then [] else [.across a, .feed b a (u a), .across a]`,
`fan L b u = L.flatMap (fanBlock b u)`) is emitted as a list of physical
gate codes.  Every basic gate is encoded by the quadruple

`(opcode tally, first index tally, second index tally, coeff.val tally)`

with opcodes `signL = 0`, `signR = 1`, `across = 2`, `pair = 3`, `feed = 4`,
`feedPair = 5` (unused fields are `tally 0 = []`; `pull`/`post`, never
produced by a fan, get the extra opcodes `6`/`7`).  No reversal is needed:
the coded list follows the actual gate list order.

From the physical input `tally (axisIndex p k b)` (the pivot) and the ordered
list `L.map (fun a => (tally (axisIndex p k a).val, tally (u a).val))`, the
`Poly` wire `fanWire` outputs exactly `(fan L b u).map gateCode`, and per block
`fanBlockCode` outputs exactly `(fanBlock b u a).map gateCode`, for arbitrary
axes `L, a, b`, arbitrary `u`, and all parameters `p k n m` (nothing is
hardcoded).  The equality test `a = b` in `fanBlock` is read on tallies as
length equality, which is exact because `axisIndex p k` is injective and
tally lengths are the axis indices.

No downstream imports; namespace `AdaptiveTape.StrokeMinor.StrokeFanWireSlim40`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeFanWireSlim40

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokeFan

noncomputable section

variable {p k n m : ℕ}

/-- One physical gate code: `(opcode, first index, second index, coeff.val)`
all tallies; unused fields are `tally 0 = []`. -/
abbrev GateCode := Tally × Tally × Tally × Tally

/-- Physical input of the fan wire: pivot tally and the ordered list of
`(axis tally, coefficient tally)` entries. -/
abbrev FanInput := Tally × List (Tally × Tally)

/-- The gate-code map `Gate → GateCode`, with opcodes `signL = 0`, `signR = 1`,
`across = 2`, `pair = 3`, `feed = 4`, `feedPair = 5` (and `pull = 6`,
`post = 7`, not produced by fans).  For `.feed a b c` the first index is the
source axis `a` and the second index the target axis `b`; unused fields are
`tally 0`. -/
def gateCode : Gate p k n m → GateCode
  | .signL a => (tally 0, tally (axisIndex p k a).val, tally 0, tally 0)
  | .signR a => (tally 1, tally (axisIndex p k a).val, tally 0, tally 0)
  | .across a => (tally 2, tally (axisIndex p k a).val, tally 0, tally 0)
  | .pair j => (tally 3, tally j.val, tally 0, tally 0)
  | .feed a b c =>
      (tally 4, tally (axisIndex p k a).val, tally (axisIndex p k b).val, tally c.val)
  | .feedPair j b c => (tally 5, tally j.val, tally (axisIndex p k b).val, tally c.val)
  | .pull j _ => (tally 6, tally j.val, tally 0, tally 0)
  | .post j _ => (tally 7, tally j.val, tally 0, tally 0)

theorem gateCode_across (a : Axis p k) :
    gateCode (.across a : Gate p k n m) =
      (tally 2, tally (axisIndex p k a).val, tally 0, tally 0) := rfl

theorem gateCode_feed (a b : Axis p k) (c : ZMod n) :
    gateCode (.feed a b c : Gate p k n m) =
      (tally 4, tally (axisIndex p k a).val, tally (axisIndex p k b).val,
        tally c.val) := rfl

/-! ## The coded fan block on physical tallies -/

/-- Coded fan block on `(pivot tally, (axis tally, coefficient tally))`:
empty when the two tallies have equal length (i.e. `a = b` on actual axis
tallies), else `[across a, feed b a c, across a]` in gate-code form. -/
def fanBlockCode (q : Tally × (Tally × Tally)) : List GateCode :=
  bif decide (q.2.1.length = q.1.length) then []
  else [(tally 2, q.2.1, tally 0, tally 0),
        (tally 4, q.1, q.2.1, q.2.2),
        (tally 2, q.2.1, tally 0, tally 0)]

/-- **`fanBlockCode` is `Poly`**: the equal-length test is `Iter.linked`
after the `Easy` swap of the pair components; the two branches are the
constant empty list and the explicit three-gate list, combined by
`Poly.choose`. -/
theorem fanBlockCode_poly : Poly fanBlockCode := by
  have htest : Poly (fun q : Tally × (Tally × Tally) =>
      decide (q.2.1.length = q.1.length)) := by
    have hprep : Poly (fun q : Tally × (Tally × Tally) =>
        ((q.2.1, q.1) : Tally × Tally)) := by fun_prop
    exact hprep.compose Iter.linked.poly
  have hnil : Poly (fun _ : Tally × (Tally × Tally) => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  have hfull : Poly (fun q : Tally × (Tally × Tally) =>
      ([(tally 2, q.2.1, tally 0, tally 0),
        (tally 4, q.1, q.2.1, q.2.2),
        (tally 2, q.2.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  unfold fanBlockCode
  exact Poly.choose htest hnil hfull

/-- **Exact coded block**: on the actual pivot/axis/coefficient tallies,
`fanBlockCode` is exactly `(fanBlock b u a).map gateCode`, for all `a b u`. -/
theorem fanBlockCode_eq (b a : Axis p k) (u : Reserve p k n) :
    fanBlockCode
        (tally (axisIndex p k b).val,
          (tally (axisIndex p k a).val, tally (u a).val))
      = (fanBlock (m := m) b u a).map gateCode := by
  by_cases h : a = b
  · subst h
    simp [fanBlockCode, fanBlock]
  · have hne : (axisIndex p k a).val ≠ (axisIndex p k b).val := by
      intro hv
      exact h ((axisIndex p k).injective (Fin.ext hv))
    have hdec : ¬ ((tally (axisIndex p k a).val).length =
        (tally (axisIndex p k b).val).length) := by
      simp only [tally_length]
      exact hne
    simp [fanBlockCode, fanBlock, h, hne, gateCode]

/-! ## The coded fan on physical tallies -/

/-- The fan wire: push the coded block over the ordered entries at the common
pivot tally, then flatten — the coded list in actual fan order. -/
def fanWire (q : FanInput) : List GateCode :=
  (polyPush fanBlockCode q).flatten

/-- **`fanWire` is `Poly`**, uniformly in the pivot tally and the ordered
entry list (all parameters vary): `Poly.push` of `fanBlockCode`, composed
with `Easy.flatten`. -/
theorem fanWire_poly : Poly fanWire := by
  have hpush : Poly (polyPush fanBlockCode) :=
    Poly.push ([] : Tally) (([] : Tally), ([] : Tally)) fanBlockCode_poly
  exact hpush.compose (Easy.flatten (X := GateCode)).poly

/-- **Exact coded fan**: from `tally (axisIndex p k b)` and the ordered list
of `(tally (axisIndex p k a).val, tally (u a).val)` over `L`, `fanWire` outputs
exactly `(fan L b u).map gateCode`, in actual fan order (no reversal), for
arbitrary axes `L b` and `u`. -/
theorem fanWire_eq_map (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k n) :
    fanWire
        (tally (axisIndex p k b).val,
          L.map (fun a => (tally (axisIndex p k a).val, tally (u a).val)))
      = ((fan (m := m) L b u).map gateCode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hfan : fan (m := m) (a :: L) b u =
        fanBlock (m := m) b u a ++ fan (m := m) L b u := rfl
    rw [hfan, List.map_append, ← ih]
    have hstep : fanWire
        (tally (axisIndex p k b).val,
          (a :: L).map (fun a => (tally (axisIndex p k a).val, tally (u a).val))) =
        fanBlockCode
          (tally (axisIndex p k b).val,
            (tally (axisIndex p k a).val, tally (u a).val)) ++
          fanWire
            (tally (axisIndex p k b).val,
              L.map (fun a => (tally (axisIndex p k a).val, tally (u a).val))) := by
      simp [fanWire, polyPush]
    rw [hstep, fanBlockCode_eq (m := m) b a u]

theorem fanWire_length (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k n) :
    (fanWire
        (tally (axisIndex p k b).val,
          L.map (fun a => (tally (axisIndex p k a).val, tally (u a).val)))).length =
      (fan (m := m) L b u).length := by
  rw [fanWire_eq_map, List.length_map]

#print axioms gateCode_across
#print axioms gateCode_feed
#print axioms fanBlockCode_poly
#print axioms fanBlockCode_eq
#print axioms fanWire_poly
#print axioms fanWire_eq_map
#print axioms fanWire_length

end
end AdaptiveTape.StrokeMinor.StrokeFanWireSlim40
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
