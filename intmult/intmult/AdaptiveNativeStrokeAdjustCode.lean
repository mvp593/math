/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCross
import AdaptiveNativeAstraPivotCross
import AdaptiveNativeStrokeFanWire
import AdaptiveNativePriceStep

/-! # Semantic reduction and coded coefficient for `Pin.adjust` on spikes

Per chapters 03–04 of `intmult-handoff/completion-proof`, the actual
cross/prepare code (`StrokeScript.cross`, joined in `StrokeScript.prepare`)
runs two gathers with the linear functionals `b.adjust` and `-b.adjust`
(`AdaptiveNativeAstraPivotCross.Pin.adjust`), whose per-axis feed
coefficients are exactly `b.adjust (spike a)` and `(-b.adjust) (spike a)`
(`StrokeGather.gather` / `StrokeGather.stroke`).  This file removes every
linear map, sum and `Relative` internal from those coefficients:

for `a ≠ b.z`,
`b.adjust (spike a) =
  (if live a ∧ hammingDist (b.alt.lab a.1) a.2 = p then 1 else 0)
  - (if live a ∧ hammingDist (b.ref.lab a.1) a.2 = p then 1 else 0)`
in `ZMod n`, and `(-b.adjust) (spike a)` is the negated (swapped) expression.
Only Pin fields (`alt`, `ref`, `z`), the live predicate, per-axis label
Hamming indicators and sides (through `live`) remain.

The value lies in `{0, 1, -1}`, so a `Poly` tally wire builds
`tally (coeff).val` from the Boolean indicators
`(live, refInd, altInd)` and the tally `tally n` alone
(`NativePrice.modTally` for `(1 : ZMod n).val = 1 % n`, `NativePrice.subTally`
for `(-1 : ZMod n).val = n - 1`), and emits the exact false-bank gather
block / wire in `StrokeFanWireSlim40.gateCode` form.  All parameters
`p k n m` vary; nothing is hardcoded.

No downstream imports; namespace
`AdaptiveTape.StrokeMinor.AdjustCodeSlim41`. -/

namespace AdaptiveTape.StrokeMinor.AdjustCodeSlim41

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativePrice
open scoped Classical

noncomputable section

variable {p k n m : ℕ} {hp : 0 < p} {r : Key k hp}

/-! ## Semantic reduction of `b.adjust (spike a)` -/

/-- A masked spike is read by a label weight exactly when the axis is live
and its label is at Hamming distance `p` from the label at that axis. -/
theorem weight_mask_spike (v : Lbl p k) (a : Axis p k) :
    weight v (Pt.mask r (spike a : Outer p k (ZMod n))) =
      if Pt.live r a ∧ hammingDist (v a.1) a.2 = p then (1 : ZMod n) else 0 := by
  have hterm : ∀ i : Fin (2 * p - 1), ∀ u : Word p (2 ^ k),
      (if hammingDist (v i) u = p then Pt.mask r (spike a : Outer p k (ZMod n)) (i, u)
        else 0)
      = if (i, u) = a ∧ Pt.live r a ∧ hammingDist (v i) u = p then (1 : ZMod n) else 0 := by
    intro i u
    by_cases hiu : (i, u) = a
    · obtain ⟨rfl, rfl⟩ : i = a.1 ∧ u = a.2 := by
        exact ⟨congrArg Prod.fst hiu, congrArg Prod.snd hiu⟩
      by_cases hl : Pt.live r a <;> by_cases hh : hammingDist (v a.1) a.2 = p <;>
        simp [Pt.mask_apply, spike, hl, hh]
    · have hsp : (spike a : Outer p k (ZMod n)) (i, u) = 0 := by
        simp [spike, hiu]
      by_cases hl : Pt.live r (i, u) <;> simp [Pt.mask_apply, hsp, hiu]
  show (∑ i, ∑ u, if hammingDist (v i) u = p then
      Pt.mask r (spike a : Outer p k (ZMod n)) (i, u) else 0) = _
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => hterm i u))]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single a.2]
    · by_cases hl : Pt.live r a <;> by_cases hh : hammingDist (v a.1) a.2 = p <;>
        simp [hl, hh]
    · intro u _ hu
      have hne : ¬ ((a.1, u) = a ∧ Pt.live r a ∧ hammingDist (v a.1) u = p) := by
        rintro ⟨h, -, -⟩
        exact hu (congrArg Prod.snd h)
      simp [hne]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro u _
    have hne : ¬ ((i, u) = a ∧ Pt.live r a ∧ hammingDist (v i) u = p) := by
      rintro ⟨h, -, -⟩
      exact hi (congrArg Prod.fst h)
    simp [hne]
  · simp

/-- **Semantic reduction**: for `a ≠ b.z`, `b.adjust (spike a)` is the
difference of the two live-gated Hamming indicators at `a` — no linear
maps, sums or `Relative` internals. -/
theorem adjust_spike (b : Pin r) {a : Axis p k} (ha : a ≠ b.z) :
    b.adjust (spike a : Outer p k (ZMod n)) =
      (if Pt.live r a ∧ hammingDist (b.alt.lab a.1) a.2 = p then (1 : ZMod n) else 0)
      - (if Pt.live r a ∧ hammingDist (b.ref.lab a.1) a.2 = p then (1 : ZMod n) else 0) := by
  rw [Pin.adjust_apply, Pin.read_eq, weight_mask_spike, weight_mask_spike]
  have hz : (spike a : Outer p k (ZMod n)) b.z = 0 := by
    simp [spike, Ne.symm ha]
  rw [hz, sub_zero]

/-- **Semantic reduction for the negated functional**: `(-b.adjust) (spike a)`
is the swapped difference of the same indicators. -/
theorem neg_adjust_spike (b : Pin r) {a : Axis p k} (ha : a ≠ b.z) :
    (-b.adjust) (spike a : Outer p k (ZMod n)) =
      (if Pt.live r a ∧ hammingDist (b.ref.lab a.1) a.2 = p then (1 : ZMod n) else 0)
      - (if Pt.live r a ∧ hammingDist (b.alt.lab a.1) a.2 = p then (1 : ZMod n) else 0) := by
  rw [LinearMap.neg_apply, adjust_spike b ha, neg_sub]

/-! ## The `Poly` coefficient tally from Boolean indicators and `tally n` -/

/-- Physical input: `(tally n, (z tally, a tally), (live, refInd, altInd))`. -/
abbrev AdjustInput := Tally × (Tally × Tally) × (Bool × Bool × Bool)

/-- The coefficient tally: `tally 0` unless live, `tally (1 % n)` for
alt-only, `tally (n - 1)` for ref-only. -/
def coeffTally (q : AdjustInput) : Tally :=
  bif q.2.2.1 then
    bif q.2.2.2.2 then
      bif q.2.2.2.1 then tally 0 else modTally (tally 1, q.1)
    else bif q.2.2.2.1 then subTally (q.1, tally 1) else tally 0
  else tally 0

/-- Negated coefficient tally: swap the two indicator booleans. -/
def negCoeffTally (q : AdjustInput) : Tally :=
  coeffTally (q.1, q.2.1, (q.2.2.1, q.2.2.2.2, q.2.2.2.1))

@[fun_prop]
theorem coeffTally_poly : Poly coeffTally := by
  have hmod : Poly (fun q : AdjustInput => modTally (tally 1, q.1)) := by fun_prop
  have hsub : Poly (fun q : AdjustInput => subTally (q.1, tally 1)) := by fun_prop
  have h0 : Poly (fun _ : AdjustInput => tally 0) := by fun_prop
  unfold coeffTally
  refine Poly.choose (by fun_prop) ?_ h0
  refine Poly.choose (by fun_prop) ?_ ?_
  · exact Poly.choose (by fun_prop) h0 hmod
  · exact Poly.choose (by fun_prop) hsub h0

@[fun_prop]
theorem negCoeffTally_poly : Poly negCoeffTally := by
  have hswap : Poly (fun q : AdjustInput => (q.1, q.2.1, (q.2.2.1, q.2.2.2.2, q.2.2.2.1))) := by
    fun_prop
  exact hswap.compose coeffTally_poly

theorem val_neg_one_of_neZero [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => simp [ZMod.val_neg_one]

/-- **Exact coefficient tally**: its length is the `.val` of the semantic
expression, built only from the indicator booleans and `tally n`. -/
theorem coeffTally_length [NeZero n] (zs at_ : Tally) (L R A : Prop) :
    (coeffTally (tally n, (zs, at_), (decide L, decide R, decide A))).length =
      ((if L ∧ A then (1 : ZMod n) else 0) - (if L ∧ R then (1 : ZMod n) else 0)).val := by
  have hm : (modTally (tally 1, tally n)).length = 1 % n := by
    rw [modTally_tally, tally_length]
  have hs : (subTally (tally n, tally 1)).length = n - 1 := by
    rw [subTally_tally, tally_length]
  have hone : ((() :: tally 0) : Tally) = tally 1 := rfl
  by_cases hL : L <;> by_cases hR : R <;> by_cases hA : A <;>
    simp only [coeffTally, hL, hR, hA] <;>
    simp [ZMod.val_one_eq_one_mod, val_neg_one_of_neZero, tally_length]
  all_goals first | exact hs | exact hm

/-- Exact negated coefficient tally length. -/
theorem negCoeffTally_length [NeZero n] (zs at_ : Tally) (L R A : Prop) :
    (negCoeffTally (tally n, (zs, at_), (decide L, decide R, decide A))).length =
      ((if L ∧ R then (1 : ZMod n) else 0) - (if L ∧ A then (1 : ZMod n) else 0)).val := by
  have h := coeffTally_length (n := n) zs at_ L A R
  simpa [negCoeffTally] using h

/-- The coefficient tally on the actual indicator input is exactly
`tally (b.adjust (spike a)).val` for `a ≠ b.z`. -/
theorem coeffTally_eq_tally [NeZero n] (b : Pin r) {a : Axis p k} (ha : a ≠ b.z) :
    coeffTally (tally n,
        ((tally (axisIndex p k b.z).val, tally (axisIndex p k a).val),
          (decide (Pt.live r a), decide (hammingDist (b.ref.lab a.1) a.2 = p),
            decide (hammingDist (b.alt.lab a.1) a.2 = p))))
      = tally (b.adjust (spike a : Outer p k (ZMod n))).val := by
  apply NativePrice.tally_eq_of_length
  have h := coeffTally_length (n := n) (tally (axisIndex p k b.z).val)
    (tally (axisIndex p k a).val) (Pt.live r a)
    (hammingDist (b.ref.lab a.1) a.2 = p) (hammingDist (b.alt.lab a.1) a.2 = p)
  rw [tally_length, adjust_spike b ha]
  convert h using 3 <;> simp

/-! ## The coded false-bank gather block and wire -/

abbrev GateCode := StrokeFanWireSlim40.GateCode

/-- Coded block for the false-bank gather stroke at `b.z` from source `a`:
empty when the axis tallies agree, else
`[across b.z, feed a b.z (adjust (spike a)), across b.z]` in gate-code form. -/
def adjustBlock (q : AdjustInput) : List GateCode :=
  bif decide (q.2.1.2.length = q.2.1.1.length) then []
  else [(tally 2, q.2.1.1, tally 0, tally 0),
        (tally 4, q.2.1.2, q.2.1.1, coeffTally q),
        (tally 2, q.2.1.1, tally 0, tally 0)]

@[fun_prop]
theorem adjustBlock_poly : Poly adjustBlock := by
  have htest : Poly (fun q : AdjustInput => decide (q.2.1.2.length = q.2.1.1.length)) := by
    have hprep : Poly (fun q : AdjustInput => ((q.2.1.2, q.2.1.1) : Tally × Tally)) := by
      fun_prop
    exact hprep.compose Iter.linked.poly
  have hnil : Poly (fun _ : AdjustInput => ([] : List GateCode)) :=
    (Easy.const ([] : List GateCode)).poly
  have hfull : Poly (fun q : AdjustInput =>
      ([(tally 2, q.2.1.1, tally 0, tally 0),
        (tally 4, q.2.1.2, q.2.1.1, coeffTally q),
        (tally 2, q.2.1.1, tally 0, tally 0)] : List GateCode)) := by fun_prop
  unfold adjustBlock
  exact Poly.choose htest hnil hfull

/-- Per-axis input entry: `(a tally, live, refInd, altInd)`. -/
abbrev AdjustEntry := Tally × Bool × Bool × Bool

/-- One entry pushed at the common `(tally n, tally (axisIndex b.z).val)`. -/
def entryBlock (q : (Tally × Tally) × AdjustEntry) : List GateCode :=
  adjustBlock (q.1.1, (q.1.2, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2))

@[fun_prop]
theorem entryBlock_poly : Poly entryBlock := by
  have h : Poly (fun q : (Tally × Tally) × AdjustEntry =>
      (q.1.1, (q.1.2, q.2.1), (q.2.2.1, q.2.2.2.1, q.2.2.2.2))) := by fun_prop
  exact h.compose adjustBlock_poly

/-- The coded adjust wire over an ordered entry list. -/
def adjustWire (q : (Tally × Tally) × List AdjustEntry) : List GateCode :=
  (polyPush entryBlock q).flatten

theorem adjustWire_poly : Poly adjustWire := by
  have hpush : Poly (polyPush entryBlock) :=
    Poly.push (([] : Tally), ([] : Tally)) (([] : Tally), false, false, false) entryBlock_poly
  exact hpush.compose (Easy.flatten (X := GateCode)).poly

/-- **Exact coded block**: on actual tallies/indicators, `adjustBlock` is
exactly the gate-code map of the actual false-bank gather stroke. -/
theorem adjustBlock_eq [NeZero n] (b : Pin r) (a : Axis p k) :
    adjustBlock (tally n,
        ((tally (axisIndex p k b.z).val, tally (axisIndex p k a).val),
          (decide (Pt.live r a), decide (hammingDist (b.ref.lab a.1) a.2 = p),
            decide (hammingDist (b.alt.lab a.1) a.2 = p))))
      = (StrokeGather.stroke (n := n) (m := m) false b.z a
          (b.adjust (spike a : Outer p k (ZMod n)))).map
            (StrokeFanWireSlim40.gateCode (n := n) (m := m)) := by
  by_cases ha : a = b.z
  · subst ha
    simp [adjustBlock, StrokeGather.stroke]
  · have hne : (axisIndex p k a).val ≠ (axisIndex p k b.z).val := by
      intro hv
      exact ha ((axisIndex p k).injective (Fin.ext hv))
    have hdec : ¬ ((tally (axisIndex p k a).val).length =
        (tally (axisIndex p k b.z).val).length) := by
      simp only [tally_length]
      exact hne
    simp [adjustBlock, StrokeGather.stroke, ha, hne, StrokeFanWireSlim40.gateCode,
      coeffTally_eq_tally b ha]

/-- **Exact coded wire**: from the actual indicator entries over `L`,
`adjustWire` outputs exactly the gate-code map of the actual false-bank
gather list used by `StrokeScript.cross` with `b.adjust`. -/
theorem adjustWire_eq_map [NeZero n] (b : Pin r) (L : List (Axis p k)) :
    adjustWire ((tally n, tally (axisIndex p k b.z).val),
        L.map (fun a => (tally (axisIndex p k a).val, decide (Pt.live r a),
          decide (hammingDist (b.ref.lab a.1) a.2 = p),
          decide (hammingDist (b.alt.lab a.1) a.2 = p))))
      = ((StrokeGather.gather (n := n) (m := m) false b.z (b.adjust (R := ZMod n)) L).map
          (StrokeFanWireSlim40.gateCode (n := n) (m := m))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hgather : StrokeGather.gather (n := n) (m := m) false b.z (b.adjust (R := ZMod n)) (a :: L) =
        StrokeGather.stroke (n := n) (m := m) false b.z a (b.adjust (spike a : Outer p k (ZMod n))) ++
          StrokeGather.gather (n := n) (m := m) false b.z (b.adjust (R := ZMod n)) L := rfl
    rw [hgather, List.map_append, ← ih]
    have hstep : adjustWire ((tally n, tally (axisIndex p k b.z).val),
          (a :: L).map (fun a => (tally (axisIndex p k a).val, decide (Pt.live r a),
            decide (hammingDist (b.ref.lab a.1) a.2 = p),
            decide (hammingDist (b.alt.lab a.1) a.2 = p)))) =
        entryBlock ((tally n, tally (axisIndex p k b.z).val),
            (tally (axisIndex p k a).val, decide (Pt.live r a),
              decide (hammingDist (b.ref.lab a.1) a.2 = p),
              decide (hammingDist (b.alt.lab a.1) a.2 = p))) ++
          adjustWire ((tally n, tally (axisIndex p k b.z).val),
            L.map (fun a => (tally (axisIndex p k a).val, decide (Pt.live r a),
              decide (hammingDist (b.ref.lab a.1) a.2 = p),
              decide (hammingDist (b.alt.lab a.1) a.2 = p)))) := by
      simp [adjustWire, polyPush, entryBlock]
    rw [hstep]
    have hentry : entryBlock ((tally n, tally (axisIndex p k b.z).val),
          (tally (axisIndex p k a).val, decide (Pt.live r a),
            decide (hammingDist (b.ref.lab a.1) a.2 = p),
            decide (hammingDist (b.alt.lab a.1) a.2 = p)))
        = adjustBlock (tally n,
            ((tally (axisIndex p k b.z).val, tally (axisIndex p k a).val),
              (decide (Pt.live r a), decide (hammingDist (b.ref.lab a.1) a.2 = p),
                decide (hammingDist (b.alt.lab a.1) a.2 = p)))) := rfl
    rw [hentry, adjustBlock_eq b a]

#print axioms weight_mask_spike
#print axioms adjust_spike
#print axioms neg_adjust_spike
#print axioms coeffTally_poly
#print axioms negCoeffTally_poly
#print axioms coeffTally_length
#print axioms negCoeffTally_length
#print axioms coeffTally_eq_tally
#print axioms adjustBlock_poly
#print axioms adjustWire_poly
#print axioms adjustBlock_eq
#print axioms adjustWire_eq_map

end
end AdaptiveTape.StrokeMinor.AdjustCodeSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
