/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokeSingleton
import AdaptiveNativeStrokeEntryWire
import AdaptiveNativePolyAt
import AdaptiveNativePriceStep
import OAI.Computability.IntegerMultiplication.Code.Pace

/-! # Coded `StrokeSingleton.installGates` as a `Poly` wire (priced gate control)

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), this file emits the actual gate list
`StrokeSingleton.installGates j (mark v) axes`
(`axes.flatMap fun a => oneGates j a (mark v a)`, with
`oneGates j a c = [.across a, .feedPair j a c, .pair j, .feedPair j a (-c),
.pair j, .across a]`) as a list of physical gate codes, using the opcode
convention `StrokeFanWireSlim40.gateCode`
(opcodes `signL = 0`, `signR = 1`, `across = 2`, `pair = 3`, `feed = 4`,
`feedPair = 5`, `pull = 6`, `post = 7`; unused fields `tally 0`).

The `Poly` wire acts on the physical input

`(tally n, tally p, tally j.val, encLabel v, axisRecords) × side`

where `encLabel v` is the tally encoding of the label `v : Lbl p k` and each
axis record is `(tally (axisIndex p k a).val, tally a.1.val, encWord a.2)`:
the axis-index tally, the row tally, and the encoded word of the axis
`a = (a.1, a.2)`.  Per axis record the wire selects the label row
`encWord (v a.1)` by tally lookup (`Code.Iter.pick`), computes the inner
Hamming distance tally of that row against `encWord a.2`
(`EntryWire.innerDistOf`), and reads the mark coefficient
`mark v a = if a.2 = v a.1 then 1 else 0` (as `ZMod n`): the `+c` coefficient
tally is `tally (1 % n) = tally (1 : ZMod n).val` on a hit and `tally 0`
otherwise, and the `-c` coefficient tally is `tally (n - 1) =
tally (-1 : ZMod n).val` on a hit and `tally 0` otherwise, both assembled
from the checked tally leaves of `AdaptiveNativePrice`
(`subTally`, `modTally`).  The boolean `side` prepends the coded
`switchGates j side` (`[.pair j]` if `side`, else `[]`).  There is no final
pull gate (that is the separate singleton-pull wire).

Exactness is stated for arbitrary ordered axis lists `axes`, arbitrary
`j`, `side`, `v`, and all parameters `p k n m` (nothing hardcoded): on the
actual tallies the wire outputs exactly
`((switchGates j side ++ installGates j (mark v) axes).map gateCode)`.

No downstream imports; namespace `AdaptiveTape.StrokeMinor.StrokeInstallWireSlim42`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeInstallWireSlim42

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40
open AdaptiveTape.StrokeMinor.EntryWire (encWord encLabel innerDistOf
  innerDistOf_encWord_length innerDistOf_poly eqLenOne_poly eqLenOne)

noncomputable section

variable {p k n m : ℕ}

/-- Common control data of the install wire:
`(tally n, tally p, tally j.val, encLabel v)`. -/
abbrev Common := Tally × Tally × Tally × List (List Tally)

/-- One physical axis record:
`(tally (axisIndex p k a).val, tally a.1.val, encWord a.2)`. -/
abbrev AxisRec := Tally × Tally × List Tally

/-- Physical input of the install wire:
`((tally n, tally p, tally j.val, encLabel v, axisRecords), side)`. -/
abbrev InstallInput := (Common × List AxisRec) × Bool

/-- The `n` tally of the common control data. -/
def nT (c : Common) : Tally := c.1

/-! ## Label-row lookup and the mark hit test -/

/-- The label row selected by the record's row tally: `Iter.pick` lookup of
the row tally in the encoded label. -/
def labelRow (q : Common × AxisRec) : List Tally :=
  Code.Iter.pick ([] : List Tally) (q.1.2.2.2, q.2.2.1)

@[fun_prop]
theorem labelRow_poly : Poly labelRow := by
  have hprep : Poly (fun q : Common × AxisRec =>
      ((q.1.2.2.2, q.2.2.1) : List (List Tally) × Tally)) := by fun_prop
  exact hprep.compose (Code.Iter.facile ([] : List Tally)).poly

/-- Exact selected row: on the actual label encoding, the lookup at
`tally a.1.val` is `encWord (v a.1)`. -/
theorem labelRow_actual (j : Fin m) (v : Lbl p k) (a : Axis p k) :
    labelRow
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      encWord (v a.1) := by
  show Code.Iter.pick ([] : List Tally) (encLabel v, tally a.1.val) = _
  rw [encLabel]
  exact Code.Iter.entry (fun i => encWord (v i)) a.1 ([] : List Tally)

/-- Inner-distance tally between the selected label row and the record word. -/
def distOf (q : Common × AxisRec) : Tally :=
  innerDistOf (labelRow q, q.2.2.2)

@[fun_prop]
theorem distOf_poly : Poly distOf := by
  have hprep : Poly (fun q : Common × AxisRec =>
      ((labelRow q, q.2.2.2) : List Tally × List Tally)) := by fun_prop
  exact hprep.compose innerDistOf_poly

/-- Hit test: the inner distance tally is empty (the words agree). -/
def isHit (q : Common × AxisRec) : Bool :=
  decide ((distOf q).length = 0)

@[fun_prop]
theorem isHit_poly : Poly isHit := by
  have hprep : Poly (fun q : Common × AxisRec =>
      ((distOf q, ([] : Tally)) : Tally × Tally)) := by fun_prop
  exact hprep.compose Iter.linked.poly

/-- On actual tallies, the hit test is equality of the axis word with the
label row: `isHit = decide (a.2 = v a.1)`. -/
theorem isHit_actual (j : Fin m) (v : Lbl p k) (a : Axis p k) :
    isHit
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      decide (a.2 = v a.1) := by
  have hdist : (distOf
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))).length =
      hammingDist (v a.1) a.2 := by
    unfold distOf
    rw [labelRow_actual j v a]
    exact innerDistOf_encWord_length (v a.1) a.2
  unfold isHit
  rw [hdist]
  by_cases h : a.2 = v a.1
  · simp [← h]
  · have hne : v a.1 ≠ a.2 := fun hh => h hh.symm
    simp [h, ne_eq, hammingDist_eq_zero, hne]

/-! ## Coefficient tallies for `mark v a = ±1` -/

/-- `(-1 : ZMod n).val = n - 1` for every `n` (including `n = 0`, where both
sides are `0`). -/
theorem val_neg_one_eq (nn : ℕ) : (-1 : ZMod (nn + 1)).val = nn := by
  rw [ZMod.val_neg_one]

/-- The `+c` coefficient tally: `tally (1 % n)` on a hit, `tally 0` otherwise
(`modTally` of the checked `NativePrice` leaves). -/
def hitCoeff (q : Common × AxisRec) : Tally :=
  bif isHit q then AdaptiveTape.NativePrice.modTally (tally 1, q.1.1) else tally 0

@[fun_prop]
theorem hitCoeff_poly : Poly hitCoeff := by
  have hmod : Poly (fun q : Common × AxisRec =>
      AdaptiveTape.NativePrice.modTally (tally 1, q.1.1)) :=
    (by fun_prop : Poly (fun q : Common × AxisRec =>
      ((tally 1, q.1.1) : Tally × Tally))).compose
      AdaptiveTape.NativePrice.modTally_poly
  have hzero : Poly (fun _ : Common × AxisRec => (tally 0 : Tally)) := by fun_prop
  unfold hitCoeff
  exact Poly.choose isHit_poly hmod hzero

/-- The `-c` coefficient tally: `subTally (tally n, tally 1) = tally (n - 1)`
on a hit, `tally 0` otherwise. -/
def negCoeff (q : Common × AxisRec) : Tally :=
  bif isHit q then
    (bif decide (q.1.1.length = 0) then tally 1 else
      AdaptiveTape.NativePrice.subTally (q.1.1, tally 1))
  else tally 0

@[fun_prop]
theorem negCoeff_poly : Poly negCoeff := by
  have hsub : Poly (fun q : Common × AxisRec =>
      AdaptiveTape.NativePrice.subTally (q.1.1, tally 1)) :=
    (by fun_prop : Poly (fun q : Common × AxisRec =>
      ((q.1.1, tally 1) : Tally × Tally))).compose
      AdaptiveTape.NativePrice.subTally_poly
  have hone : Poly (fun _ : Common × AxisRec => (tally 1 : Tally)) := by fun_prop
  have hztest : Poly (fun q : Common × AxisRec =>
      decide (q.1.1.length = 0)) := by
    have hprep : Poly (fun q : Common × AxisRec =>
        ((q.1.1, ([] : Tally)) : Tally × Tally)) := by fun_prop
    exact hprep.compose Iter.linked.poly
  have hinner : Poly (fun q : Common × AxisRec =>
      bif decide (q.1.1.length = 0) then tally 1 else
        AdaptiveTape.NativePrice.subTally (q.1.1, tally 1)) :=
    Poly.choose hztest hone hsub
  have hzero : Poly (fun _ : Common × AxisRec => (tally 0 : Tally)) := by fun_prop
  unfold negCoeff
  exact Poly.choose isHit_poly hinner hzero

/-- Exact `+mark` coefficient tally on actual tallies:
`hitCoeff = tally (mark v a : ZMod n).val`. -/
theorem hitCoeff_actual (j : Fin m) (v : Lbl p k) (a : Axis p k) :
    hitCoeff
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      tally (mark v a : ZMod n).val := by
  unfold hitCoeff
  rw [isHit_actual j v a]
  by_cases h : a.2 = v a.1
  · simp [h]
    have hmark : (mark v a : ZMod n) = 1 := by simp [mark, h]
    rw [hmark, ZMod.val_one_eq_one_mod]
    have hmod : AdaptiveTape.NativePrice.modTally (tally 1, tally n) =
        tally (1 % n) := AdaptiveTape.NativePrice.modTally_tally 1 n
    exact hmod
  · simp [h]
    have hmark : (mark v a : ZMod n) = 0 := by simp [mark, h]
    simp [hmark]

/-- Exact `-mark` coefficient tally on actual tallies:
`negCoeff = tally (-mark v a).val`. -/
theorem negCoeff_actual (j : Fin m) (v : Lbl p k) (a : Axis p k) :
    negCoeff
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      tally (-(mark v a : ZMod n)).val := by
  unfold negCoeff
  rw [isHit_actual j v a]
  by_cases h : a.2 = v a.1
  · simp only [h, decide_true]
    have hmark : (mark v a : ZMod n) = 1 := by simp [mark, h]
    rw [hmark]
    cases n with
    | zero =>
      simp
    | succ t =>
      have hsub : AdaptiveTape.NativePrice.subTally (tally (t + 1), tally 1) =
          tally t := by
        have hx := AdaptiveTape.NativePrice.subTally_tally (t + 1) 1
        simpa using hx
      have hlen : ¬ ((tally (t + 1)).length = 0) := by simp
      simp only [hlen, decide_false]
      rw [hsub]
      congr 1
      have hneg : (-(1 : ZMod (t + 1))) = -1 := by simp
      rw [hneg, val_neg_one_eq]
      rfl
  · simp [h]
    have hmark : (mark v a : ZMod n) = 0 := by simp [mark, h]
    simp [hmark]


/-! ## One axis block, switch block, and the full install wire -/

/-- The six coded gates installing one axis spike, from the common control
data and one axis record, in `gateCode` convention:
`[across a, feedPair j a (-c), pair j, feedPair j a c, pair j, across a]`. -/
def oneBlock (q : Common × AxisRec) : List GateCode :=
  [(tally 2, q.2.1, tally 0, tally 0),
   (tally 5, q.1.2.2.1, q.2.1, hitCoeff q),
   (tally 3, q.1.2.2.1, tally 0, tally 0),
   (tally 5, q.1.2.2.1, q.2.1, negCoeff q),
   (tally 3, q.1.2.2.1, tally 0, tally 0),
   (tally 2, q.2.1, tally 0, tally 0)]

@[fun_prop]
theorem oneBlock_poly : Poly oneBlock := by
  unfold oneBlock
  fun_prop

/-- **Exact coded block**: on the actual control/record tallies, `oneBlock`
is exactly `(oneGates j a (mark v a)).map gateCode`, for all `j a v`. -/
theorem oneBlock_actual (j : Fin m) (v : Lbl p k) (a : Axis p k) :
    oneBlock
        ((tally n, tally p, tally j.val, encLabel v),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      (StrokeSingleton.oneGates (n := n) j a (mark v a : ZMod n)).map (gateCode (n := n)) := by
  unfold oneBlock StrokeSingleton.oneGates
  simp only [List.map_cons, List.map_nil, gateCode]
  rw [negCoeff_actual j v a, hitCoeff_actual j v a]

/-- The coded conditional pair gate from the side flag and the `j` tally:
`[pair j]` coded iff `side`, else `[]`. -/
def switchBlock (q : Common × Bool) : List GateCode :=
  bif q.2 then [(tally 3, q.1.2.2.1, tally 0, tally 0)] else []

@[fun_prop]
theorem switchBlock_poly : Poly switchBlock := by
  have hfull : Poly (fun q : Common × Bool =>
      ([(tally 3, q.1.2.2.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  have hnil : Poly (fun _ : Common × Bool => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  unfold switchBlock
  exact Poly.choose (show Poly (fun q : Common × Bool => q.2) from by fun_prop)
    hfull hnil

/-- Exact coded switch gates: on the actual common data,
`switchBlock` is `(switchGates j side).map gateCode`. -/
theorem switchBlock_actual (j : Fin m) (side : Bool) (v : Lbl p k) :
    switchBlock ((tally n, tally p, tally j.val, encLabel v), side) =
      (StrokeSingleton.switchGates (p := p) (k := k) (n := n) j side).map (gateCode (p := p) (k := k) (n := n)) := by
  unfold switchBlock StrokeSingleton.switchGates
  cases side <;> simp [gateCode]

/-- The install wire: the coded switch gates (from `side`), then the coded
six-gate block of each axis record in order, flattened.  No final pull. -/
def installWire (q : InstallInput) : List GateCode :=
  switchBlock (q.1.1, q.2) ++ (polyPush oneBlock q.1).flatten

/-- **`installWire` is `Poly`**, uniformly in `(tally n, tally p, tally j.val,
encLabel v, axisRecords)` and the side flag (all parameters vary):
`Poly.push` of `oneBlock`, `Easy.flatten`, and `Easy.append`. -/
theorem installWire_poly : Poly installWire := by
  have hswitch : Poly (fun q : InstallInput => switchBlock (q.1.1, q.2)) :=
    (by fun_prop : Poly (fun q : InstallInput =>
      ((q.1.1, q.2) : Common × Bool))).compose switchBlock_poly
  have hblocks : Poly (fun q : InstallInput => (polyPush oneBlock q.1).flatten) :=
    ((show Poly (fun q : InstallInput => q.1) from by fun_prop).compose
      (Poly.push (([], [], [], []) : Common) (([], [], []) : AxisRec)
        oneBlock_poly)).compose (Easy.flatten (X := GateCode)).poly
  unfold installWire
  exact (hswitch.pair hblocks).compose Easy.append.poly

/-- **Exact coded install gates**: from `(tally n, tally p, tally j.val,
encLabel v, axisRecords)` and `side`, where `axisRecords` is the ordered
record list over `axes`, `installWire` outputs exactly
`((switchGates j side ++ installGates j (mark v) axes).map gateCode)`,
in actual gate order (no reversal), for arbitrary `j`, `side`, `v`, `axes`,
and all parameters `p k n m`. -/
theorem installWire_eq_map (j : Fin m) (side : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    installWire
        (((tally n, tally p, tally j.val, encLabel v),
          axes.map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
            encWord a.2))), side) =
      ((StrokeSingleton.switchGates (n := n) j side ++
        StrokeSingleton.installGates (n := n) j (mark v) axes).map (gateCode (n := n))) := by
  induction axes with
  | nil =>
    have hinst0 : StrokeSingleton.installGates (n := n) j (mark v) ([] : List (Axis p k)) = [] := rfl
    rw [hinst0]
    simp only [List.map_nil, List.append_nil]
    unfold installWire
    simp only [polyPush, List.map_nil, List.flatten_nil, List.append_nil]
    exact switchBlock_actual (p := p) (k := k) (n := n) (m := m) j side v
  | cons a axes ih =>
    have hstep : installWire
        (((tally n, tally p, tally j.val, encLabel v),
          (a :: axes).map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
            encWord a.2))), side) =
        switchBlock ((tally n, tally p, tally j.val, encLabel v), side) ++
          (oneBlock
            ((tally n, tally p, tally j.val, encLabel v),
              (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) ++
            (polyPush oneBlock
              ((tally n, tally p, tally j.val, encLabel v),
                axes.map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
                  encWord a.2)))).flatten) := by
      simp [installWire, polyPush, List.flatten_cons]
    rw [hstep, switchBlock_actual j side v, oneBlock_actual j v a]
    have ih' : (polyPush oneBlock
        ((tally n, tally p, tally j.val, encLabel v),
          axes.map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
            encWord a.2)))).flatten =
        (StrokeSingleton.installGates (n := n) j (mark v) axes).map gateCode := by
      have hx := ih
      unfold installWire at hx
      rw [switchBlock_actual j side v] at hx
      simp only [List.map_append] at hx
      exact List.append_cancel_left hx
    rw [ih']
    have hinst : StrokeSingleton.installGates (n := n) j (mark v) (a :: axes) =
        StrokeSingleton.oneGates (n := n) j a (mark v a : ZMod n) ++
          StrokeSingleton.installGates (n := n) j (mark v) axes := rfl
    rw [hinst]
    simp [List.map_append, List.append_assoc]

theorem installWire_length (j : Fin m) (side : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    (installWire
        (((tally n, tally p, tally j.val, encLabel v),
          axes.map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
            encWord a.2))), side)).length =
      (StrokeSingleton.switchGates (n := n) j side ++
        StrokeSingleton.installGates (n := n) j (mark v) axes).length := by
  rw [installWire_eq_map, List.length_map]

#print axioms labelRow_poly
#print axioms isHit_actual
#print axioms hitCoeff_actual
#print axioms negCoeff_actual
#print axioms oneBlock_actual
#print axioms installWire_poly
#print axioms installWire_eq_map
#print axioms installWire_length

end
end AdaptiveTape.StrokeMinor.StrokeInstallWireSlim42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
