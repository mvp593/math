/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEarly
import AdaptiveNativeStrokeGatherWire
import AdaptiveNativeStrokePhiWire
import AdaptiveNativeStrokeDetWire
import AdaptiveNativeStrokeGetWire
import AdaptiveNativeStrokeEntryWire

/-! # Priced gate-control wire for the signed stroke script (chapters 03–04)

For arbitrary varying `p k n m` (no hardcoded `m`, `p`), `[NeZero n]`, a pin
`b`, a point `i`, and `c : ZMod n` with `hc : c * p = 1`, the actual priced
control expansion of `(StrokeScript.signed b i c hc).code.map gateCode`
(use `StrokeFanWireSlim40.gateCode`) is the `Poly` wire `signedWire` below.

Recall `StrokeScript.signed` (in `AdaptiveNativeStrokeEarly`): if
`phi b i c (vecA b) = 0` its code is the `psi` gather at `anchor b` over
`StrokeScript.axes p k`; otherwise it is `[.signL (anchor b)]` followed by
the `chi` gather at `anchor b` over `axes p k`.  The wire mirrors this:

* the branch test is `StrokeDetWireSlim41.detWire` (through `detTest`),
  rebuilt on a dummy record whose first label is the given
  `encLabel b.ref.lab`, since `detWire` reads the record only through
  that label;
* the coefficient tally for each ordered axis entry is
  `StrokePhiWireSlim41.phiWire` on `(tally n, tally c.val, ownHit, refHit)`,
  where the hits are read off `GetWire28.rowAt` rows of the encoded labels
  `encLabel i.lab` / `encLabel b.ref.lab` against the entry's encoded axis
  word by `EntryWire.innerDistOf` length equality with `tally p`;
* the gather itself is `StrokeGatherWireSlim41.gatherWire` at side `false`,
  anchor tally `tally (axisIndex p k (anchor b)).val`, fed the ordered
  `(axisIdx, row, encWord)` entries — no fan;
* in the `chi` case the `.signL (anchor b)` gate-code
  `(tally 0, anchorTally, tally 0, tally 0)` is prepended.

Off anchor `psi` and `chi` both agree with `phi` on spikes, so the single
`phiWire` coefficient serves both branches via
`gatherWire_eq_map_offAnchor`.  No downstream imports; namespace
`AdaptiveTape.StrokeMinor.StrokeSignedWireSlim43`. -/

namespace AdaptiveTape.StrokeMinor.StrokeSignedWireSlim43

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokePre
open AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.GetWire28
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40
open AdaptiveTape.StrokeMinor.StrokeGatherWireSlim41
open AdaptiveTape.StrokeMinor.StrokePhiWireSlim41
open AdaptiveTape.StrokeMinor.StrokeDetWireSlim41

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k n m : ℕ} [NeZero n] {hp : 0 < p} {r : Key k hp}

/-! ## Physical input and shared data -/

/-- Physical input: `(tally n, tally p, tally c.val, encLabel i.lab,
encLabel b.ref.lab, tally (axisIndex p k (anchor b)).val,
ordered entries (axisIdx, rowIdx, encWord))`. -/
abbrev SignedIn :=
  Tally × Tally × Tally × List (List Tally) × List (List Tally) × Tally ×
    List (Tally × Tally × List Tally)

/-- Shared data pushed over the ordered entries:
`(tally n, tally p, tally c.val, encLabel own, encLabel ref)`. -/
abbrev Common :=
  Tally × Tally × Tally × List (List Tally) × List (List Tally)

/-- One wire-step input: shared data and one ordered entry. -/
abbrev StepIn := Common × (Tally × Tally × List Tally)

/-- The actual physical input tuple built from `b`, `i`, `c`. -/
def actualIn (b : Pin r) (i : Pt r) (c : ZMod n) : SignedIn :=
  (tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab,
    tally (axisIndex p k (anchor b)).val,
    (axes p k).map (fun a =>
      (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)))

/-- The shared data of an input. -/
def commonOf (q : SignedIn) : Common :=
  (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)

theorem commonOf_poly : Poly commonOf := by
  unfold commonOf
  fun_prop

/-! ## Row readback from encoded labels -/

/-- The `x`-th row of an encoded label is the encoding of the `x`-th word. -/
theorem rowAt_encLabel (v : Lbl p k) (x : Fin (2 * p - 1)) :
    rowAt (encLabel v, tally x.val) = encWord (v x) := by
  have hi : x.val < (encLabel v).length := by
    rw [encLabel_length]
    exact x.isLt
  rw [rowAt_tally_of_lt hi]
  simp [encLabel]

/-! ## Per-entry coefficient step (`phiWire` on the two hits) -/

/-- Own row of the entry: `rowAt` of the own encoded label. -/
def ownRowOf (s : StepIn) : List Tally :=
  rowAt (s.1.2.2.2.1, s.2.2.1)

/-- Reference row of the entry: `rowAt` of the reference encoded label. -/
def refRowOf (s : StepIn) : List Tally :=
  rowAt (s.1.2.2.2.2, s.2.2.1)

/-- Own-weight hit: inner distance of own row and axis word equals `p`. -/
def hitOwn (s : StepIn) : Bool :=
  decide ((innerDistOf (ownRowOf s, s.2.2.2)).length = s.1.2.1.length)

/-- Reference-weight hit: inner distance of ref row and axis word equals `p`. -/
def hitRef (s : StepIn) : Bool :=
  decide ((innerDistOf (refRowOf s, s.2.2.2)).length = s.1.2.1.length)

/-- One ordered entry mapped to `(axisIdx tally, phi coefficient tally)`. -/
def coeffStep (s : StepIn) : Tally × Tally :=
  (s.2.1, phiWire (s.1.1, s.1.2.2.1, hitOwn s, hitRef s))

theorem ownRowOf_poly : Poly ownRowOf := by
  have hprep : Poly (fun s : StepIn =>
      ((s.1.2.2.2.1, s.2.2.1) : List (List Tally) × Tally)) := by fun_prop
  exact hprep.compose rowAt_poly

theorem refRowOf_poly : Poly refRowOf := by
  have hprep : Poly (fun s : StepIn =>
      ((s.1.2.2.2.2, s.2.2.1) : List (List Tally) × Tally)) := by fun_prop
  exact hprep.compose rowAt_poly

theorem hitOwn_poly : Poly hitOwn := by
  have haxis : Poly (fun s : StepIn => s.2.2.2) := by fun_prop
  have hpair : Poly (fun s : StepIn => ((ownRowOf s, s.2.2.2) : List Tally × List Tally)) :=
    ownRowOf_poly.pair haxis
  have hinner : Poly (fun s : StepIn => innerDistOf (ownRowOf s, s.2.2.2)) :=
    hpair.compose innerDistOf_poly
  have hp : Poly (fun s : StepIn => s.1.2.1) := by fun_prop
  have hlen : Poly (fun s : StepIn =>
      ((innerDistOf (ownRowOf s, s.2.2.2), s.1.2.1) : Tally × Tally)) :=
    hinner.pair hp
  have h := hlen.compose Iter.linked.poly
  unfold hitOwn
  exact h

theorem hitRef_poly : Poly hitRef := by
  have haxis : Poly (fun s : StepIn => s.2.2.2) := by fun_prop
  have hpair : Poly (fun s : StepIn => ((refRowOf s, s.2.2.2) : List Tally × List Tally)) :=
    refRowOf_poly.pair haxis
  have hinner : Poly (fun s : StepIn => innerDistOf (refRowOf s, s.2.2.2)) :=
    hpair.compose innerDistOf_poly
  have hp : Poly (fun s : StepIn => s.1.2.1) := by fun_prop
  have hlen : Poly (fun s : StepIn =>
      ((innerDistOf (refRowOf s, s.2.2.2), s.1.2.1) : Tally × Tally)) :=
    hinner.pair hp
  have h := hlen.compose Iter.linked.poly
  unfold hitRef
  exact h

theorem coeffStep_poly : Poly coeffStep := by
  have haxis : Poly (fun s : StepIn => s.2.1) := by fun_prop
  have hn : Poly (fun s : StepIn => s.1.1) := by fun_prop
  have hc : Poly (fun s : StepIn => s.1.2.2.1) := by fun_prop
  have hphiIn : Poly (fun s : StepIn =>
      ((s.1.1, s.1.2.2.1, hitOwn s, hitRef s) : PhiIn)) :=
    hn.pair (hc.pair (hitOwn_poly.pair hitRef_poly))
  have hphi : Poly (fun s : StepIn => phiWire (s.1.1, s.1.2.2.1, hitOwn s, hitRef s)) :=
    hphiIn.compose phiWire_poly
  have h := haxis.pair hphi
  unfold coeffStep
  exact h

/-- The ordered gather entries: `coeffStep` pushed over the entry list. -/
def gatherEntries (q : SignedIn) : List (Tally × Tally) :=
  polyPush coeffStep (commonOf q, q.2.2.2.2.2.2)

theorem gatherEntries_poly : Poly gatherEntries := by
  have hpush : Poly (polyPush coeffStep) :=
    Poly.push (([], [], [], [], []) : Common) (([], [], []) : Tally × Tally × List Tally)
      coeffStep_poly
  have hprep : Poly (fun q : SignedIn =>
      ((commonOf q, q.2.2.2.2.2.2) : Common × List (Tally × Tally × List Tally))) :=
    commonOf_poly.pair (by fun_prop)
  have h := hprep.compose hpush
  unfold gatherEntries
  exact h

/-! ## Determinant test on a dummy record (`detWire` reads only the ref label) -/

/-- Dummy pin record whose first point codes the given reference label. -/
def recordOf (q : SignedIn) : AdaptiveTape.StrokeMinor.PinWire.Record :=
  ((false, q.2.2.2.2.1), (false, []), [])

theorem recordOf_poly : Poly recordOf := by
  have hfst : Poly (fun q : SignedIn => ((false, q.2.2.2.2.1))) := by fun_prop
  have hsnd : Poly (fun _ : SignedIn =>
      (((false, ([] : List (List Tally))), ([] : Tally)) :
        AdaptiveTape.StrokeMinor.PinWire.Point × Tally)) := by fun_prop
  have h := hfst.pair hsnd
  unfold recordOf
  exact h

/-- The determinant test `phi b i c (vecA b) = 0` on physical input. -/
def detTest (q : SignedIn) : Bool :=
  detWire (q.2.1, q.1, q.2.2.1, recordOf q, q.2.2.2.1)

/-- `detWire` on any record whose first label is `encLabel b.ref.lab`
is the determinant test (it reads the record only through that label). -/
theorem detWire_eq_of_ref (b : Pin r) (i : Pt r) (c : ZMod n)
    (rec : AdaptiveTape.StrokeMinor.PinWire.Record)
    (href : rec.1.2 = encLabel b.ref.lab) :
    detWire (tally p, tally n, tally c.val, rec, encLabel i.lab) =
      decide (phi b i c (vecA b) = 0) := by
  have hr : (AdaptiveTape.StrokeMinor.PinWire.record r b).1.2 =
      encLabel b.ref.lab := rfl
  have hEq : detWire (tally p, tally n, tally c.val, rec, encLabel i.lab) =
      detWire (tally p, tally n, tally c.val,
        AdaptiveTape.StrokeMinor.PinWire.record r b, encLabel i.lab) := by
    unfold detWire prodWC
    rw [href, hr]
  rw [hEq]
  exact detWire_eq b i c

theorem detTest_poly : Poly detTest := by
  have hprep : Poly (fun q : SignedIn =>
      ((q.2.1, q.1, q.2.2.1, recordOf q, q.2.2.2.1) :
        Tally × Tally × Tally × AdaptiveTape.StrokeMinor.PinWire.Record ×
          List (List Tally))) := by
    have h1 : Poly (fun q : SignedIn => q.2.1) := by fun_prop
    have h2 : Poly (fun q : SignedIn => q.1) := by fun_prop
    have h3 : Poly (fun q : SignedIn => q.2.2.1) := by fun_prop
    have h5 : Poly (fun q : SignedIn => q.2.2.2.1) := by fun_prop
    exact h1.pair (h2.pair (h3.pair (recordOf_poly.pair h5)))
  have h := hprep.compose detWire_poly
  unfold detTest
  exact h

theorem detTest_actual (b : Pin r) (i : Pt r) (c : ZMod n) :
    detTest (actualIn b i c) = decide (phi b i c (vecA b) = 0) := by
  unfold detTest actualIn recordOf
  exact detWire_eq_of_ref b i c _ rfl

/-! ## The signed wire -/

/-- The gather part: `gatherWire` at side `false` on the anchor tally and
the ordered coefficient entries. -/
def gatherPart (q : SignedIn) : List GateCode :=
  gatherWire ((false, q.2.2.2.2.2.1), gatherEntries q)

theorem gatherPart_poly : Poly gatherPart := by
  have hfst : Poly (fun q : SignedIn => ((false, q.2.2.2.2.2.1) : Bool × Tally)) := by
    have hfalse : Poly (fun _ : SignedIn => false) := by fun_prop
    have hanch : Poly (fun q : SignedIn => q.2.2.2.2.2.1) := by fun_prop
    exact hfalse.pair hanch
  have hprep : Poly (fun q : SignedIn =>
      (((false, q.2.2.2.2.2.1), gatherEntries q) : GatherInput)) :=
    hfst.pair gatherEntries_poly
  have h := hprep.compose gatherWire_poly
  unfold gatherPart
  exact h

/-- The sign prefix: empty in the `psi` case, `[signL anchor]` code in the
`chi` case. -/
def signList (q : SignedIn) : List GateCode :=
  bif detTest q then []
  else [(tally 0, q.2.2.2.2.2.1, tally 0, tally 0)]

theorem signList_poly : Poly signList := by
  have hnil : Poly (fun _ : SignedIn => ([] : List GateCode)) := by fun_prop
  have hsign : Poly (fun q : SignedIn =>
      ([(tally 0, q.2.2.2.2.2.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  unfold signList
  exact Poly.choose detTest_poly hnil hsign

/-- **The signed wire**: `signList ++ gatherPart`, the priced actual gate
control expansion of the signed stroke. -/
def signedWire (q : SignedIn) : List GateCode :=
  signList q ++ gatherPart q

theorem signedWire_poly : Poly signedWire := by
  have h := Poly.app signList_poly gatherPart_poly
  unfold signedWire
  exact h

/-! ## Semantics on actual data -/

/-- The coefficient step on an actual axis entry is the `phi` spike tally. -/
theorem coeffStep_actual (b : Pin r) (i : Pt r) (c : ZMod n) (a : Axis p k) :
    coeffStep
        ((tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      (tally (axisIndex p k a).val, tally (phi b i c (spike a)).val) := by
  have hn : 0 < n := NeZero.pos n
  have hown : hitOwn
        ((tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      decide (hammingDist (i.lab a.1) a.2 = p) := by
    unfold hitOwn ownRowOf
    rw [rowAt_encLabel i.lab a.1, innerDistOf_encWord_length]
    simp [tally_length]
  have href : hitRef
        ((tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      decide (hammingDist (b.ref.lab a.1) a.2 = p) := by
    unfold hitRef refRowOf
    rw [rowAt_encLabel b.ref.lab a.1, innerDistOf_encWord_length]
    simp [tally_length]
  unfold coeffStep
  rw [hown, href]
  congr 1
  exact phiWire_eq_phi_spike hn b i c a

/-- The gather entries on actual input are the `phi` spike tallies. -/
theorem gatherEntries_actual (b : Pin r) (i : Pt r) (c : ZMod n) :
    gatherEntries (actualIn b i c) =
      (axes p k).map (fun a =>
        (tally (axisIndex p k a).val, tally (phi b i c (spike a)).val)) := by
  unfold gatherEntries actualIn
  simp only [polyPush, commonOf]
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact coeffStep_actual b i c a

/-- Off-anchor, the `phi` tally is the `psi` spike tally. -/
theorem coeff_psi (b : Pin r) (i : Pt r) (c : ZMod n) :
    ∀ a ∈ axes p k, a ≠ anchor b →
      tally (phi b i c (spike a)).val = tally (psi b i c (spike a)).val := by
  intro a _ ha
  exact congrArg (fun z : ZMod n => tally z.val)
    (psi_spike_of_ne b i c ha).symm

/-- Off-anchor, the `phi` tally is the `chi` spike tally. -/
theorem coeff_chi (b : Pin r) (i : Pt r) (c : ZMod n) :
    ∀ a ∈ axes p k, a ≠ anchor b →
      tally (phi b i c (spike a)).val = tally (chi b i c (spike a)).val := by
  intro a _ ha
  exact congrArg (fun z : ZMod n => tally z.val)
    (chi_spike_of_ne b i c ha).symm

/-- The gather part on actual input is the `psi` gather code. -/
theorem gatherPart_actual_psi (b : Pin r) (i : Pt r) (c : ZMod n) :
    gatherPart (actualIn b i c) =
      (StrokeGather.gather (m := m) false (anchor b) (psi b i c)
        (axes p k)).map gateCode := by
  unfold gatherPart
  have hA : (actualIn b i c).2.2.2.2.2.1 =
      tally (axisIndex p k (anchor b)).val := rfl
  rw [hA, gatherEntries_actual]
  exact gatherWire_eq_map_offAnchor false (anchor b) (psi b i c) (axes p k)
    (fun a => tally (phi b i c (spike a)).val) (coeff_psi b i c)

/-- The gather part on actual input is the `chi` gather code. -/
theorem gatherPart_actual_chi (b : Pin r) (i : Pt r) (c : ZMod n) :
    gatherPart (actualIn b i c) =
      (StrokeGather.gather (m := m) false (anchor b) (chi b i c)
        (axes p k)).map gateCode := by
  unfold gatherPart
  have hA : (actualIn b i c).2.2.2.2.2.1 =
      tally (axisIndex p k (anchor b)).val := rfl
  rw [hA, gatherEntries_actual]
  exact gatherWire_eq_map_offAnchor false (anchor b) (chi b i c) (axes p k)
    (fun a => tally (phi b i c (spike a)).val) (coeff_chi b i c)

/-- Code of the signed script in the `phi (vecA b) = 0` branch. -/
theorem signed_code_zero (b : Pin r) (i : Pt r) (c : ZMod n)
    (hc : c * (p : ZMod n) = 1) (hz : phi b i c (vecA b) = 0) :
    (signed (m := m) (n := n) b i c hc).code =
      StrokeGather.gather (m := m) false (anchor b) (psi b i c) (axes p k) := by
  have h1 : (signed (m := m) (n := n) b i c hc).code =
      (gather (m := m) (n := n) false (anchor b) (psi b i c)
        ((psi_spike b i c).trans hz)).code := by
    unfold signed
    rw [dif_pos hz]
    rfl
  rw [h1]
  rfl

/-- Code of the signed script in the `phi (vecA b) ≠ 0` branch. -/
theorem signed_code_ne (b : Pin r) (i : Pt r) (c : ZMod n)
    (hc : c * (p : ZMod n) = 1) (hz : phi b i c (vecA b) ≠ 0) :
    (signed (m := m) (n := n) b i c hc).code =
      [Gate.signL (anchor b)] ++
        StrokeGather.gather (m := m) false (anchor b) (chi b i c) (axes p k) := by
  have h1 : (signed (m := m) (n := n) b i c hc).code =
      [Gate.signL (anchor b)] ++
        (gather (m := m) (n := n) false (anchor b) (chi b i c)
          (chi_spike_zero b i c
            ((b.determinant i c hc).resolve_left hz))).code := by
    unfold signed
    rw [dif_neg hz]
    rfl
  rw [h1]
  rfl

/-- **Headline**: `signedWire` on the actual physical input
`(tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab,
tally (axisIndex p k (anchor b)).val, ordered (axisIdx, row, encWord) list)`
outputs exactly `(StrokeScript.signed b i c hc).code.map gateCode`, for all
varying `p k n m`, pins, points and `c` with `c * p = 1`. -/
theorem signedWire_eq_map_code (b : Pin r) (i : Pt r) (c : ZMod n)
    (hc : c * (p : ZMod n) = 1) :
    signedWire
        (tally n, tally p, tally c.val, encLabel i.lab, encLabel b.ref.lab,
          tally (axisIndex p k (anchor b)).val,
          (axes p k).map (fun a =>
            (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)))
      = ((signed (m := m) (n := n) b i c hc).code).map gateCode := by
  have hIn : (tally n, tally p, tally c.val, encLabel i.lab,
        encLabel b.ref.lab, tally (axisIndex p k (anchor b)).val,
        (axes p k).map (fun a =>
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))) =
      actualIn b i c := rfl
  rw [hIn]
  by_cases hz : phi b i c (vecA b) = 0
  · have hdet : detTest (actualIn b i c) = true := by
      rw [detTest_actual]
      simp [hz]
    have hsign : signList (actualIn b i c) = [] := by
      unfold signList
      rw [hdet]
      rfl
    unfold signedWire
    rw [hsign, List.nil_append, gatherPart_actual_psi, signed_code_zero b i c hc hz]
  · have hdet : detTest (actualIn b i c) = false := by
      rw [detTest_actual]
      simp [hz]
    have hsign : signList (actualIn b i c) =
        [(tally 0, tally (axisIndex p k (anchor b)).val, tally 0, tally 0)] := by
      unfold signList
      rw [hdet]
      rfl
    unfold signedWire
    rw [hsign, gatherPart_actual_chi, signed_code_ne b i c hc hz, List.map_append]
    rfl

#print axioms signedWire_poly
#print axioms signedWire_eq_map_code

end
end AdaptiveTape.StrokeMinor.StrokeSignedWireSlim43
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
