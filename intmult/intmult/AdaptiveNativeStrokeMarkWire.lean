/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeWordDistance
import AdaptiveNativeStrokeGetWire
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokePre
import AdaptiveNativePriceStep

/-! # Tally wire for `StrokePre.uA b a = mark b.ref.lab a - spike b.z`

Per chapters 03-04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), this file builds, for arbitrary varying `p k n` (nothing
hardcoded), a single `Code.Poly` function

`markWire : Tally × PinWire.Record × Tally × List Tally × Tally → Tally × Tally`

which on `(tally n, PinWire.record r b, tally a.1.val, codedWord a.2, tally p)`
with `0 < n`, `b : Pin r`, `a : Axis p k`, returns exactly
`(tally (StrokePre.uA b a).val, tally (-(StrokePre.uA b a)).val)`, where
`uA b = mark b.ref.lab - spike b.z` and `b.z = (b.index, b.ref.lab b.index)`.

The mark test is read by `StrokeGetWire.rowAt` (row `a.1` of the encoded
reference label in the record) followed by `StrokeWordDistance.wordFlags`
(equality of that row word with the axis word `a.2`); the spike test is the
row-index tally equality `a.1.val = b.index.val` (record index tally) read
by `Iter.linked`.  The value `1` is emitted as `tally (1 % n)` (`modTally`)
and `-1` as `tally (subModNat n 0 (1 % n))` (`stepTally`, the `NativePrice`
subtraction leaf), both reduced modulo the supplied `tally n`; all other
branches emit `tally 0 = []`.  No gate codes are produced (the
`StrokeFanWireSlim40.gateCode` convention is not needed for this scalar
value wire).  Namespace `AdaptiveTape.StrokeMinor.StrokeMarkWireSlim41`.
No downstream imports, no dependence on other slim41 workers. -/

namespace AdaptiveTape.StrokeMinor.StrokeMarkWireSlim41

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.GetWire28
open AdaptiveTape.StrokeMinor.WordDistanceSlim38
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.NativePrice

noncomputable section
set_option maxHeartbeats 1200000

/-- Physical input: `(tally n, record, tally a.1.val, codedWord a.2, tally p)`. -/
abbrev MarkInput := Tally × AdaptiveTape.StrokeMinor.PinWire.Record × Tally × List Tally × Tally

/-- Reference row word: row `a.1` of the encoded reference label in the record. -/
def refRow (q : MarkInput) : List Tally :=
  rowAt (q.2.1.1.2, q.2.2.1)

/-- **`refRow` is `Poly`** (projections composed with `rowAt_poly`). -/
theorem refRow_poly : Poly refRow := by
  have hpair : Poly (fun q : MarkInput =>
      ((q.2.1.1.2, q.2.2.1) : List (List Tally) × Tally)) := by fun_prop
  exact hpair.compose rowAt_poly

/-- Match test: is the reference row word equal to the axis word? -/
def matchQ (q : MarkInput) : Bool :=
  (wordFlags (q.2.2.2.2, refRow q, q.2.2.2.1)).1

/-- **`matchQ` is `Poly`** (prepare the `wordFlags` triple, compose, take `.1`). -/
theorem matchQ_poly : Poly matchQ := by
  have hp : Poly (fun q : MarkInput => q.2.2.2.2) := by fun_prop
  have hax : Poly (fun q : MarkInput => q.2.2.2.1) := by fun_prop
  have hprep : Poly (fun q : MarkInput =>
      ((q.2.2.2.2, refRow q, q.2.2.2.1) : Tally × List Tally × List Tally)) :=
    hp.pair (refRow_poly.pair hax)
  exact (hprep.compose wordFlags_poly).fstCompose

/-- Row test: is the axis row index the record index (`a.1 = b.index`)? -/
def rowEqQ (q : MarkInput) : Bool :=
  decide (q.2.2.1.length = q.2.1.2.2.length)

/-- **`rowEqQ` is `Poly`** (the `Iter.linked` length test). -/
theorem rowEqQ_poly : Poly rowEqQ := by
  have hpair : Poly (fun q : MarkInput =>
      ((q.2.2.1, q.2.1.2.2) : Tally × Tally)) := by fun_prop
  exact hpair.compose Iter.linked.poly

/-- The value `1 % n` as a tally, from the supplied modulus tally. -/
def oneMod (q : MarkInput) : Tally :=
  modTally (tally 1, q.1)

/-- **`oneMod` is `Poly`** (constant `tally 1` paired with the modulus). -/
theorem oneMod_poly : Poly oneMod := by
  have hmod : Poly (fun q : MarkInput => q.1) := by fun_prop
  have hconst : Poly (fun _ : MarkInput => tally 1) := by fun_prop
  exact (hconst.pair hmod).compose modTally_poly

/-- The value `-1` reduced modulo `n`, via the `stepTally` subtraction leaf. -/
def negOne (q : MarkInput) : Tally :=
  stepTally (q.1, tally 0, tally 1, tally 1)

/-- **`negOne` is `Poly`** (constant tallies paired with the modulus). -/
theorem negOne_poly : Poly negOne := by
  have hmod : Poly (fun q : MarkInput => q.1) := by fun_prop
  have hz : Poly (fun _ : MarkInput => tally 0) := by fun_prop
  have ho : Poly (fun _ : MarkInput => tally 1) := by fun_prop
  have hprep : Poly (fun q : MarkInput =>
      ((q.1, tally 0, tally 1, tally 1) : Tally × Tally × Tally × Tally)) :=
    hmod.pair (hz.pair (ho.pair ho))
  show Poly (fun q : MarkInput => stepTally (q.1, tally 0, tally 1, tally 1))
  exact hprep.compose stepTally_poly

/-- The mark wire: `(tally (uA b a).val, tally (-(uA b a)).val)` on actual inputs.
Match without the spike row gives the value `1`; every other case gives `0`. -/
def markWire (q : MarkInput) : Tally × Tally :=
  bif matchQ q then
    (bif rowEqQ q then ([], []) else (oneMod q, negOne q))
  else ([], [])

/-- **`markWire` is `Poly`**, uniformly in all parameters (nested `Poly.choose`). -/
theorem markWire_poly : Poly markWire := by
  have hzero : Poly (fun _ : MarkInput => (([], []) : Tally × Tally)) := by fun_prop
  have hpair : Poly (fun q : MarkInput => ((oneMod q, negOne q) : Tally × Tally)) :=
    oneMod_poly.pair negOne_poly
  unfold markWire
  exact Poly.choose matchQ_poly (Poly.choose rowEqQ_poly hzero hpair) hzero

/-! ## Semantics on actual inputs -/

open AdaptiveTape.StrokeMinor.AltWireSlim31 in
/-- The encoded reference label inside `PinWire.record r b`. -/
theorem record_refLab {p k : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) :
    (AdaptiveTape.StrokeMinor.PinWire.record r b).1.2 = encLabel b.ref.lab := rfl

/-- The record index tally inside `PinWire.record r b`. -/
theorem record_index {p k : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) :
    (AdaptiveTape.StrokeMinor.PinWire.record r b).2.2 = tally b.index.val := rfl

/-- `(StrokePre.uA b) a` is the mark value minus the spike value at `a`. -/
theorem uA_apply {p k n : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) (a : Axis p k) :
    StrokePre.uA (n := n) b a =
      (if a.2 = b.ref.lab a.1 then (1 : ZMod n) else 0) -
        (if a = b.z then (1 : ZMod n) else 0) := by
  simp only [StrokePre.uA, StrokePre.vecA, StrokePre.anchor, Pi.sub_apply,
    AdaptiveTape.AstraPivot.mark, AdaptiveTape.AstraPivot.spike]

/-- `(-(1 : ZMod n)).val` in `stepTally` subtraction form, for `0 < n`. -/
theorem val_neg_one_sub {n : ℕ} (hn : 0 < n) :
    (-(1 : ZMod n)).val =
      AdaptiveTape.NativeMatrix.subModNat n 0
        (AdaptiveTape.NativeMatrix.mulModNat n 1 1) := by
  unfold AdaptiveTape.NativeMatrix.subModNat AdaptiveTape.NativeMatrix.mulModNat
  simp only [Nat.mul_one, Nat.mod_mod, zero_add]
  by_cases h1 : n = 1
  · subst h1
    simp [show (-(1 : ZMod 1)) = 0 from Subsingleton.elim _ _]
  · have hn2 : 2 ≤ n := by omega
    have hcast : (((n - 1 : ℕ)) : ZMod n) = -(1 : ZMod n) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
      simp
    have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [← hcast, ZMod.val_natCast, h1n, Nat.mod_eq_of_lt (by omega : n - 1 < n)]

/-- **Semantics of `markWire`.** For arbitrary varying `p k n` with `0 < n`,
`0 < p`, `r : Key k hp`, `b : Pin r`, `a : Axis p k`, on the actual record,
the actual axis row tally, the actual coded axis word and the prime tally,
`markWire` returns exactly
`(tally (StrokePre.uA b a).val, tally (-(StrokePre.uA b a)).val)`. -/
theorem markWire_tally {p k n : ℕ} {hp : 0 < p} {r : Key k hp} (hn : 0 < n)
    (b : Pin r) (a : Axis p k) :
    markWire (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b, tally a.1.val,
        codedWord a.2, tally p) =
      (tally (StrokePre.uA (n := n) b a).val,
        tally (-(StrokePre.uA (n := n) b a)).val) := by
  have hrow : refRow (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) =
      codedWord (b.ref.lab a.1) := by
    show rowAt (encLabel b.ref.lab, tally a.1.val) = _
    rw [rowAt_tally_of_lt (by rw [encLabel_length]; exact a.1.isLt)]
    simp [encLabel, encWord, codedWord]
  have hmatch : matchQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) =
      decide (b.ref.lab a.1 = a.2) := by
    show (wordFlags (tally p, refRow _, codedWord a.2)).1 = _
    rw [hrow]
    exact congrArg Prod.fst (wordFlags_tally (b.ref.lab a.1) a.2)
  have hroweq : rowEqQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) =
      decide (a.1.val = b.index.val) := by
    show decide ((tally a.1.val).length = (tally b.index.val).length) = _
    simp
  have huA : StrokePre.uA (n := n) b a =
      (if a.2 = b.ref.lab a.1 then (1 : ZMod n) else 0) -
        (if a = b.z then (1 : ZMod n) else 0) := uA_apply b a
  by_cases hmatchv : a.2 = b.ref.lab a.1
  · -- mark = 1
    have hm : matchQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) = true := by
      rw [hmatch]; exact decide_eq_true hmatchv.symm
    by_cases hidx : a.1 = b.index
    · -- spike row: a = b.z, uA = 0
      have ha : a = b.z := by
        rw [Pin.z]
        apply Prod.ext
        · exact hidx
        · show a.2 = b.ref.lab b.index
          rw [← hidx]; exact hmatchv
      have hu : StrokePre.uA (n := n) b a = 0 := by rw [huA, if_pos hmatchv, if_pos ha]; simp
      have hr : rowEqQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) = true := by
        rw [hroweq]; exact decide_eq_true (by rw [hidx])
      have hfinz : markWire (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) = (([], []) : Tally × Tally) := by
        simp only [markWire, hm, hr, cond_true, cond_false]
      rw [hfinz, hu]
      simp [tally]
    · -- off the spike row: uA = 1
      have ha : a ≠ b.z := by
        intro h
        exact hidx (congrArg Prod.fst h)
      have hu : StrokePre.uA (n := n) b a = 1 := by rw [huA, if_pos hmatchv, if_neg ha]; simp
      have hr : rowEqQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) = false := by
        rw [hroweq]
        apply decide_eq_false
        intro hv
        exact hidx (Fin.ext hv)
      have hval1 : (1 : ZMod n).val = 1 % n := ZMod.val_one_eq_one_mod n
      have hone : oneMod (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) = tally (1 % n) := by
        show modTally (tally 1, tally n) = _
        exact modTally_tally 1 n
      have hneg : negOne (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) =
          tally (AdaptiveTape.NativeMatrix.subModNat n 0
            (AdaptiveTape.NativeMatrix.mulModNat n 1 1)) := by
        show stepTally (tally n, tally 0, tally 1, tally 1) = _
        exact stepTally_tally n 0 1 1
      have hfin : markWire (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
          tally a.1.val, codedWord a.2, tally p) =
          (tally (1 % n), tally (AdaptiveTape.NativeMatrix.subModNat n 0
            (AdaptiveTape.NativeMatrix.mulModNat n 1 1))) := by
        simp only [markWire, hm, hr, hone, hneg, cond_true, cond_false]
      rw [hfin, hu, hval1, val_neg_one_sub hn]
  · -- mark = 0, and then a ≠ b.z, so spike = 0 too
    have ha : a ≠ b.z := by
      intro h
      apply hmatchv
      rw [h]
      show b.ref.lab b.index = b.ref.lab (b.z).1
      rfl
    have hu : StrokePre.uA (n := n) b a = 0 := by rw [huA, if_neg hmatchv, if_neg ha]; simp
    have hm : matchQ (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) = false := by
      rw [hmatch]
      exact decide_eq_false (fun h => hmatchv h.symm)
    have hfin : markWire (tally n, AdaptiveTape.StrokeMinor.PinWire.record r b,
        tally a.1.val, codedWord a.2, tally p) = (([], []) : Tally × Tally) := by
      simp only [markWire, hm, cond_true, cond_false]
    rw [hfin, hu]
    simp [tally]

#print axioms markWire_poly
#print axioms markWire_tally

end
end AdaptiveTape.StrokeMinor.StrokeMarkWireSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
