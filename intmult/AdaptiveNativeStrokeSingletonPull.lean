/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSingleton
import AdaptiveNativeStrokeScanRaw
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokeWeightSpike
import AdaptiveNativeStrokeWordDistance
import AdaptiveNativeStrokeRingFields
import AdaptiveNativeStrokeGetWire
import AdaptiveNativeStrokeEntryWire
import OAI.Computability.IntegerMultiplication.Code.Pace

/-! # Final pull of `StrokeSingleton.singletonGates` as a `Poly` raw-scan wire

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file proves,
for arbitrary varying `p k f m` (nothing hardcoded), a single `Code.Poly`
wire on the physical input

`(tally n, tally p, tally c.val, tally j.val, encLabel v,
  ordered axis records in `axesRank` order)`

with `n = 2^f`, `c : ZMod n`, `v : Lbl p k`, `j : Fin m`, and records
`(tally (axisIndex p k a).val, tally a.1.val, codedWord a.2)` for
`a ∈ axesRank p k`, whose output is *exactly*

`ScanRaw.rawScans (.pull j (readOut c v).toAddMonoidHom)`.

Only the final pull gate of `StrokeSingleton.singletonGates` is treated;
no `installGates` expansion occurs.  Per axis the coefficient is
`c * (if hammingDist (v a.1) a.2 = p then 1 else 0)` (resp. its negation
on the right side), by `readOut`, `WeightSpike.weight_spike` and
`WordDistance.wordFlags`; the tally arithmetic is
`RingFields` `indGateT`/`mulFieldT`/`negFieldT`.  Raw scan opcode `2` is
the `ScanRaw` pull opcode; the gate-code convention is
`StrokeFanWireSlim40.gateCode` (pull gate code opcode `6`), recorded
below.  No downstream imports from other workers, no Walsh imports.
No `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.SingletonPullS42

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokeMicro
open AdaptiveTape.NativeSite.AstraMint.StrokeSingleton
open AdaptiveTape.StrokeMinor.ScanRaw
open AdaptiveTape.StrokeMinor.WordDistanceSlim38
open AdaptiveTape.StrokeMinor.RingFields38
open AdaptiveTape.StrokeMinor.FieldWire
open AdaptiveTape.StrokeMinor.GetWire28
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.WeightSpikeS38
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [Fact p.Prime]

/-- One ordered axis record: `(axis tally, row tally, coded word)`. -/
abbrev AxisRec := Tally × Tally × List Tally

/-- Physical input: `(tally n, tally p, tally c, tally j, encLabel v,
ordered axis records)`, with `n = 2^f` on the exact input. -/
abbrev Header :=
  Tally × Tally × Tally × Tally × List (List Tally)

abbrev SingleInput := Header × List AxisRec

/-- Block input for `polyPush`: the header and one axis record. -/
abbrev BlockInput := Header × AxisRec

/-- The flag `hammingDist (v row) word = p`, read off the encodings:
row `row` of `encLabel v` against the record word, via `wordFlags`. -/
def flagOf (q : BlockInput) : Bool :=
  (wordFlags (q.1.2.1, rowAt (q.1.2.2.2.2, q.2.2.1), q.2.2.2)).2

@[fun_prop]
theorem flagOf_poly : Poly flagOf := by
  have hp : Poly (fun q : BlockInput => q.1.2.1) := by fun_prop
  have hrowin : Poly (fun q : BlockInput =>
      ((q.1.2.2.2.2, q.2.2.1) : List (List Tally) × Tally)) := by fun_prop
  have hrow : Poly (fun q : BlockInput =>
      rowAt (q.1.2.2.2.2, q.2.2.1)) := hrowin.compose rowAt_poly
  have hword : Poly (fun q : BlockInput => q.2.2.2) := by fun_prop
  exact ((hp.pair (hrow.pair hword)).compose wordFlags_poly).compose
    Easy.snd.poly

/-- Left pull coefficient tally: `c * ind(flag)` in `ZMod n`. -/
def coeffLT (q : BlockInput) : Tally :=
  mulFieldT (q.1.1, q.1.2.2.1, indGateT (q.1.1, flagOf q))

@[fun_prop]
theorem coeffLT_poly : Poly coeffLT := by
  have hn : Poly (fun q : BlockInput => q.1.1) := by fun_prop
  have hc : Poly (fun q : BlockInput => q.1.2.2.1) := by fun_prop
  have hind : Poly (fun q : BlockInput => indGateT (q.1.1, flagOf q)) :=
    (hn.pair flagOf_poly).compose indGateT_poly
  exact (hn.pair (hc.pair hind)).compose mulFieldT_poly

/-- Right pull coefficient tally: negation of the left one. -/
def coeffRT (q : BlockInput) : Tally :=
  negFieldT (q.1.1, coeffLT q)

@[fun_prop]
theorem coeffRT_poly : Poly coeffRT := by
  have hn : Poly (fun q : BlockInput => q.1.1) := by fun_prop
  exact (hn.pair coeffLT_poly).compose negFieldT_poly

/-- One axis block: the two raw pull scans, left then right, with raw
opcode `tally 2`, the common slot tally and axis tally. -/
def blockT (q : BlockInput) : List Raw :=
  [(tally 2, false, q.1.2.2.2.1, q.2.1, coeffLT q),
   (tally 2, true, q.1.2.2.2.1, q.2.1, coeffRT q)]

@[fun_prop]
theorem blockT_poly : Poly blockT := by
  unfold blockT
  fun_prop

/-- **The singleton final-pull wire** (`Poly`): push `blockT` over the
ordered axis records at the common header, then flatten. -/
def singlePullWire (x : SingleInput) : List Raw :=
  (polyPush blockT x).flatten

theorem singlePullWire_poly : Poly singlePullWire := by
  have hpush : Poly (polyPush blockT) :=
    Poly.push (([], [], [], [], []) : Header) (([], [], []) : AxisRec)
      blockT_poly
  exact hpush.compose (Easy.flatten (X := Raw)).poly

/-- The actual coded axis record of `a`. -/
def recOf (a : Axis p k) : AxisRec :=
  (tally (axisIndex p k a).val, tally a.1.val, codedWord a.2)

/-- The actual header for `c v j` at modulus `2^f`. -/
def hdrOf (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m) : Header :=
  (tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v)

/-! ## Exactness of one block -/

/-- Reading the `a.1`-th row of `encLabel v` gives `codedWord (v a.1)`. -/
theorem readWordS42 (v : Lbl p k) (a : Axis p k) :
    rowAt (encLabel v, tally a.1.val) = codedWord (v a.1) := by
  have h : a.1.val < (encLabel v).length := by
    simpa [encLabel_length] using a.1.isLt
  rw [rowAt_tally_of_lt h]
  simp only [encLabel, List.getElem_ofFn, Fin.eta]
  rfl

/-- The flag on the actual record is `decide (hammingDist (v a.1) a.2 = p)`. -/
theorem flagOf_actual (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m)
    (a : Axis p k) :
    flagOf (hdrOf c v j, recOf a) =
      decide (hammingDist (v a.1) a.2 = p) := by
  unfold flagOf recOf hdrOf
  rw [readWordS42, wordFlags_tally]

/-- Exact left pull coefficient on the actual record:
`tally ((c * ind a).val)` where `ind a` is the Hamming indicator. -/
theorem coeffLT_actual (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m)
    (a : Axis p k) :
    coeffLT (hdrOf c v j, recOf a) =
      tally ((c * (if hammingDist (v a.1) a.2 = p then (1 : ZMod (2 ^ f))
        else 0)).val) := by
  haveI : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
  unfold coeffLT
  show mulFieldT ((hdrOf c v j).1, (hdrOf c v j).2.2.1,
      indGateT ((hdrOf c v j).1, flagOf (hdrOf c v j, recOf a))) = _
  rw [flagOf_actual]
  simp only [hdrOf, recOf]
  by_cases h : hammingDist (v a.1) a.2 = p
  · simp [h, indGateT_tally, mulFieldT_tally_val_ring]
  · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, Bool.cond_false]
    show mulFieldT (tally (2 ^ f), tally c.val, ([] : Tally)) =
      tally ((c * 0).val)
    have e : ([] : Tally) = tally 0 := rfl
    rw [e, mulFieldT_tally]
    simp

/-- Exact right pull coefficient on the actual record. -/
theorem coeffRT_actual (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m)
    (a : Axis p k) :
    coeffRT (hdrOf c v j, recOf a) =
      tally ((-(c * (if hammingDist (v a.1) a.2 = p then (1 : ZMod (2 ^ f))
        else 0))).val) := by
  haveI : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
  unfold coeffRT
  rw [coeffLT_actual]
  exact negFieldT_tally_val_ring _

/-- The readOut pull coefficients at a spike, in closed form. -/
theorem readOut_spike_fst (c : ZMod (2 ^ f)) (v : Lbl p k) (a : Axis p k) :
    ((readOut c v).toAddMonoidHom (spike a : Outer p k (ZMod (2 ^ f)))).1 =
      c * (if hammingDist (v a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0) := by
  show (readOut c v (spike a : Outer p k (ZMod (2 ^ f)))).1 = _
  simp only [readOut, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weight_spike]

theorem readOut_spike_snd (c : ZMod (2 ^ f)) (v : Lbl p k) (a : Axis p k) :
    ((readOut c v).toAddMonoidHom (spike a : Outer p k (ZMod (2 ^ f)))).2 =
      -(c * (if hammingDist (v a.1) a.2 = p then (1 : ZMod (2 ^ f)) else 0)) := by
  show (readOut c v (spike a : Outer p k (ZMod (2 ^ f)))).2 = _
  simp only [readOut, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weight_spike]

/-- **Exact block**: on the actual header/record, `blockT` is exactly the
raw scans of the two micro pulls of the final pull gate at axis `a`. -/
theorem blockT_actual (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m)
    (a : Axis p k) :
    blockT (hdrOf c v j, recOf a) =
      (pulls j (readOut c v).toAddMonoidHom a).map rawScan := by
  unfold blockT
  rw [coeffLT_actual, coeffRT_actual]
  simp only [hdrOf, recOf, pulls, List.map_cons, List.map_nil, rawScan_pull,
    axisT, readOut_spike_fst, readOut_spike_snd]

/-! ## Exactness over the ordered axis list -/

/-- **Exact pull wire on any ordered axis list**: the wire at the actual
header with records `L.map recOf` is exactly the raw scans of the final
pull gate restricted to `L` (flatMap of `pulls` in list order). -/
theorem singlePullWire_eq_list (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m) :
    ∀ L : List (Axis p k),
      singlePullWire
          ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
            L.map recOf) =
        (L.flatMap (pulls j (readOut c v).toAddMonoidHom)).map rawScan := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hstep : singlePullWire
        ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
          (a :: L).map recOf) =
        blockT (hdrOf c v j, recOf a) ++
          singlePullWire
            ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
              L.map recOf) := by
      simp [singlePullWire, polyPush, hdrOf]
    rw [hstep, ih, blockT_actual]
    simp [List.flatMap_cons, List.map_append]

/-- **Main theorem**: `singlePullWire` is `Poly`, and on the input
`(tally (2^f), tally p, tally c.val, tally j.val, encLabel v,
(axesRank p k).map recOf)` it outputs exactly
`ScanRaw.rawScans (.pull j (readOut c v).toAddMonoidHom)` — the final
pull gate of `StrokeSingleton.singletonGates` — for all varying
`p k f m`, `c`, `v`, `j`. -/
theorem singlePullWire_main (c : ZMod (2 ^ f)) (v : Lbl p k) (j : Fin m) :
    Poly singlePullWire ∧
    singlePullWire
        ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
          (StrokeGatherFold.axesRank p k).map recOf) =
      rawScans (.pull j (readOut c v).toAddMonoidHom : Gate p k (2 ^ f) m) := by
  refine ⟨singlePullWire_poly, ?_⟩
  rw [singlePullWire_eq_list c v j (StrokeGatherFold.axesRank p k)]
  rfl

/-- The final pull is the last gate of `singletonGates`, and its
`StrokeFanWireSlim40.gateCode` has opcode `tally 6`. -/
theorem singletonGates_last_pull (j : Fin m) (c : ZMod (2 ^ f)) (s : Bool)
    (v : Lbl p k) (axes : List (Axis p k)) :
    singletonGates j c s v axes =
      switchGates j s ++ installGates j (mark v) axes ++
        [.pull j (readOut c v).toAddMonoidHom] ∧
    gateCode (.pull j (readOut c v).toAddMonoidHom : Gate p k (2 ^ f) m) =
      (tally 6, tally j.val, tally 0, tally 0) := by
  exact ⟨rfl, rfl⟩

#print axioms flagOf_poly
#print axioms coeffLT_poly
#print axioms coeffRT_poly
#print axioms blockT_poly
#print axioms singlePullWire_poly
#print axioms readWordS42
#print axioms flagOf_actual
#print axioms coeffLT_actual
#print axioms coeffRT_actual
#print axioms readOut_spike_fst
#print axioms readOut_spike_snd
#print axioms blockT_actual
#print axioms singlePullWire_eq_list
#print axioms singlePullWire_main
#print axioms singletonGates_last_pull

end
end AdaptiveTape.StrokeMinor.SingletonPullS42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
