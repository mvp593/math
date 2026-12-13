/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEntryWire
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokePre

/-! # Determinant (`phi b i c (vecA b) = 0`) test as a `Poly` wire

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), the branch selected in `StrokeEarly.signed` /
`StrokePre.mid` is `phi b i c (vecA b) = 0`.  Here `phi b i c = b.delta i c`
and `vecA b = mark b.ref.lab`, and `b.delta i c = (-2 * c) • (weight i.lab -
weight b.ref.lab)`.  Hence, by `weight_mark`,

`phi b i c (vecA b) = (-2 * c) * ((weight i.lab (mark b.ref.lab) : ZMod n))`
` = (-2 * c) * (W : ZMod n)`,

where `W = #{j | hammingDist (i.lab j) (b.ref.lab j) = p}` is the
`weight_mark` count (the `b.ref` self-weight is `0` by `self_weight`; this
is the content of `Pin.determinant`: the value is `0` or `-2` after using
`c * p = 1`, but here we compute the test directly, valid for *every* `c`,
with no `c * p = 1` hypothesis).  The weight count `W` is read off the
tally encodings by `StrokeEntryWire` machinery: per outer position,
`innerDistOf` of the encoded inner words has length `hammingDist`, tested
against the prime tally `p` by `eqLenOne`, and summed by `sumTalliesE`.
The side of `i` never enters (only the labels enter `delta`), so the
encoded label `i.lab` alone suffices, together with the `PinWire.Record`
of `b` (whose first point codes `b.ref`).

The wire `detWire` on `(tally p, tally n, tally c.val, record r b,
encLabel i.lab)` is `decide ((2 * c.val * W) % n = 0)`, using the
`NativePrice` tally leaves `addTally`/`mulTally`/`modTally`.  For
`0 < n` (`[NeZero n]`, covering `n = 1` and `n = 2` as well as all larger
`n`; the degenerate `n = 0` modulus is excluded, exactly as in
`StrokePre.prepare` which requires `[NeZero n]`),

`detWire (...) = decide (phi b i c (vecA b) = 0)`.

All parameters `p k n` and the points `b i` vary; nothing is hardcoded.
The output is a `Bool` test (no gate is emitted, so no new opcode is
introduced; the gate-code convention remains `StrokeFanWireSlim40.gateCode`).
No downstream imports; namespace `AdaptiveTape.StrokeMinor.StrokeDetWireSlim41`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeDetWireSlim41

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.PinWire
open AdaptiveTape.NativeSite.AstraMint.StrokePre

noncomputable section

variable {p k n : ℕ} {hp : 0 < p} {r : Key k hp}

/-! ## The weight count `W` on tally encodings -/

/-- Per-outer-position hit indicator: `1` iff the inner Hamming distance
of the encoded word pair equals the prime tally `q.1`. -/
def hitStep (q : Tally × (List Tally × List Tally)) : Tally :=
  eqLenOne (innerDistOf q.2, q.1)

theorem hitStep_poly : Poly hitStep := by
  have hsnd : Poly (fun q : Tally × (List Tally × List Tally) => q.2) := by fun_prop
  have hinner : Poly (fun q : Tally × (List Tally × List Tally) =>
      innerDistOf q.2) :=
    hsnd.compose innerDistOf_poly
  have hfst : Poly (fun q : Tally × (List Tally × List Tally) => q.1) := by fun_prop
  exact (hinner.pair hfst).compose eqLenOne_poly

theorem hitStep_length (pT : Tally) (a b : List Tally) :
    (hitStep (pT, (a, b))).length =
      if (innerDistOf (a, b)).length = pT.length then 1 else 0 := by
  simp [hitStep, eqLenOne_length]

/-- The outer row pairs of two encoded labels, with the prime tally. -/
def pairListW (q : Tally × List (List Tally) × List (List Tally)) :
    List (List Tally × List Tally) :=
  outerPairs q

theorem pairListW_poly : Poly pairListW := outerPairs_poly

/-- Per-position hit indicators (`Poly.push` of `hitStep`). -/
def hitListW (q : Tally × List (List Tally) × List (List Tally)) : List Tally :=
  (pairListW q).map (fun r => hitStep (q.1, r))

theorem hitListW_poly : Poly hitListW := by
  have hprep : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      ((q.1, pairListW q) : Tally × List (List Tally × List Tally))) := by
    have hfst : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
        q.1) := by fun_prop
    exact hfst.pair pairListW_poly
  have hpush : Poly (polyPush hitStep) :=
    Poly.push ([] : Tally) (([] : List Tally), ([] : List Tally)) hitStep_poly
  have heq : hitListW =
      fun q : Tally × List (List Tally) × List (List Tally) =>
        polyPush hitStep (q.1, pairListW q) := by
    funext q
    rfl
  rw [heq]
  exact hprep.compose hpush

/-- **The weight-count tally**: sum of the per-position hit indicators. -/
def weightCountW (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  sumTalliesE (hitListW q)

theorem weightCountW_poly : Poly weightCountW :=
  hitListW_poly.compose sumTalliesE_poly

theorem weightCountW_length (v w : Label p (2 ^ k)) :
    (weightCountW (tally p, encLabel v, encLabel w)).length =
      (Finset.univ.filter fun i =>
        hammingDist (v i) (w i) = p).card := by
  have hlen : (encLabel v).length = (encLabel w).length := by
    simp [encLabel_length]
  have hzip : pairListW (tally p, encLabel v, encLabel w) =
      List.ofFn (fun i => (encWord (v i), encWord (w i))) := by
    unfold pairListW outerPairs
    rw [zipTruncG_eq_zip_of_length_eq _ _ hlen]
    simp only [encLabel]
    rw [zip_ofFn_pairs]
  unfold weightCountW
  rw [sumTalliesE_length]
  unfold hitListW
  rw [hzip, List.map_map, List.map_ofFn, List.sum_ofFn]
  unfold hammingDist
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [hitStep_length, innerDistOf_encWord_length, tally_length]
  rfl

/-! ## The determinant wire -/

/-- Physical input: `(tally p, tally n, tally c.val, PinWire.Record,
encoded label)`. -/
abbrev DetInput := Tally × Tally × Tally × PinWire.Record × List (List Tally)

/-- `2 * c.val * W` as a tally (`W` from the encoded labels). -/
def prodWC (q : DetInput) : Tally :=
  mulTally (addTally (q.2.2.1, q.2.2.1),
    weightCountW (q.1, q.2.2.2.2, q.2.2.2.1.1.2))

theorem prodWC_poly : Poly prodWC := by
  have h1 : Poly (fun q : DetInput => ((addTally (q.2.2.1, q.2.2.1)) : Tally)) := by
    have hc : Poly (fun q : DetInput => ((q.2.2.1, q.2.2.1) : Tally × Tally)) := by
      fun_prop
    exact hc.compose addTally_poly
  have h2 : Poly (fun q : DetInput =>
      weightCountW (q.1, q.2.2.2.2, q.2.2.2.1.1.2)) := by
    have hprep : Poly (fun q : DetInput =>
        ((q.1, q.2.2.2.2, q.2.2.2.1.1.2) :
          Tally × List (List Tally) × List (List Tally))) := by fun_prop
    exact hprep.compose weightCountW_poly
  exact (h1.pair h2).compose mulTally_poly

/-- **The determinant wire**: `true` iff `(2 * c.val * W) % n = 0`. -/
def detWire (q : DetInput) : Bool :=
  decide ((modTally (prodWC q, q.2.1)).length = 0)

/-- **`detWire` is `Poly`**, uniformly in all inputs (all parameters vary):
tally multiply/add/modulo leaves composed with the weight-count wire,
finished by the emptiness test `isZero1_test_easy`. -/
theorem detWire_poly : Poly detWire := by
  have hmod : Poly (fun q : DetInput => modTally (prodWC q, q.2.1)) := by
    have hpair : Poly (fun q : DetInput => ((prodWC q, q.2.1) : Tally × Tally)) :=
      prodWC_poly.pair (by fun_prop)
    exact hpair.compose modTally_poly
  have h : Poly (fun q : DetInput => decide ((modTally (prodWC q, q.2.1)).length = 0)) :=
    hmod.compose isZero1_test_easy.poly
  exact h

/-! ## Semantics: `phi b i c (vecA b) = 0` -/

/-- The value of `phi b i c (vecA b)`: it is `(-2 * c) * W` in `ZMod n`,
where `W` is the `weight_mark` count. -/
theorem phi_vecA_eq (b : Pin r) (i : Pt r) (c : ZMod n) :
    phi b i c (vecA b) =
      (-2 * c) *
        ((Finset.univ.filter fun j =>
          hammingDist
            (i.lab j) (b.ref.lab j) = p).card : ZMod n) := by
  have hself : weight b.ref.lab (mark b.ref.lab : Outer p k (ZMod n)) = 0 :=
    self_weight hp b.ref.lab
  have hwm : weight i.lab (mark b.ref.lab : Outer p k (ZMod n)) =
      ((Finset.univ.filter fun j =>
        hammingDist
          (i.lab j) (b.ref.lab j) = p).card : ZMod n) :=
    weight_mark i.lab b.ref.lab
  show b.delta i c (mark b.ref.lab) = _
  rw [Pin.delta]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hwm, hself,
    sub_zero]

/-- **Exact determinant test**: on the actual physical inputs
`(tally p, tally n, tally c.val, PinWire.record r b, encLabel i.lab)`,
`detWire` returns exactly `decide (phi b i c (vecA b) = 0)`, for every
`c : ZMod n` (no `c * p = 1` hypothesis) and every `0 < n`
(`[NeZero n]`, including `n = 1, 2`). -/
theorem detWire_eq [NeZero n] (b : Pin r) (i : Pt r) (c : ZMod n) :
    detWire (tally p, tally n, tally c.val, PinWire.record r b,
        encLabel i.lab) =
      decide (phi b i c (vecA b) = 0) := by
  have hW : (weightCountW (tally p, encLabel i.lab, encLabel b.ref.lab)).length =
      (Finset.univ.filter fun j =>
        hammingDist
          (i.lab j) (b.ref.lab j) = p).card :=
    weightCountW_length i.lab b.ref.lab
  have hprod : (prodWC (tally p, tally n, tally c.val, PinWire.record r b,
        encLabel i.lab)).length =
      2 * c.val *
        (Finset.univ.filter fun j =>
          hammingDist
            (i.lab j) (b.ref.lab j) = p).card := by
    unfold prodWC
    have hrec : (PinWire.record r b).1.2 = encLabel b.ref.lab := rfl
    rw [hrec]
    have hm := AdaptiveTape.NativePoly.mulTally_length' (addTally (tally c.val, tally c.val))
      (weightCountW (tally p, encLabel i.lab, encLabel b.ref.lab))
    rw [hm, hW]
    have hadd : (addTally (tally c.val, tally c.val)).length = 2 * c.val := by
      simp only [addTally, List.length_append, tally_length]; ring
    rw [hadd]
  have hmod : (modTally (prodWC (tally p, tally n, tally c.val,
        PinWire.record r b, encLabel i.lab), tally n)).length =
      (2 * c.val *
        (Finset.univ.filter fun j =>
          hammingDist
            (i.lab j) (b.ref.lab j) = p).card) % n := by
    have hm := AdaptiveTape.NativePoly.modTally_length' (prodWC (tally p, tally n, tally c.val,
      PinWire.record r b, encLabel i.lab)) (tally n)
    rw [hm, hprod, tally_length]
  have hiff : ((2 * c.val *
        (Finset.univ.filter fun j =>
          hammingDist
            (i.lab j) (b.ref.lab j) = p).card) % n = 0) ↔
      phi b i c (vecA b) = 0 := by
    rw [phi_vecA_eq b i c]
    have hn : 0 < n := NeZero.pos n
    have hcast : (((2 * c.val *
        (Finset.univ.filter fun j =>
          hammingDist
            (i.lab j) (b.ref.lab j) = p).card) : ℕ) : ZMod n) =
        (2 * c) *
          ((Finset.univ.filter fun j =>
            hammingDist
              (i.lab j) (b.ref.lab j) = p).card : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hneg : (-2 * c) *
          ((Finset.univ.filter fun j =>
            hammingDist
              (i.lab j) (b.ref.lab j) = p).card : ZMod n) =
        -(((2 * c.val *
          (Finset.univ.filter fun j =>
            hammingDist
              (i.lab j) (b.ref.lab j) = p).card : ℕ)) : ZMod n) := by
      rw [hcast]; ring
    rw [hneg, neg_eq_zero]
    constructor
    · intro hmod0
      obtain ⟨t, ht⟩ : ∃ t, 2 * c.val *
          (Finset.univ.filter fun j =>
            hammingDist
              (i.lab j) (b.ref.lab j) = p).card = n * t :=
        ⟨(2 * c.val *
          (Finset.univ.filter fun j =>
            hammingDist
              (i.lab j) (b.ref.lab j) = p).card) / n, by
          have hdm := Nat.div_add_mod (2 * c.val *
            (Finset.univ.filter fun j =>
              hammingDist
                (i.lab j) (b.ref.lab j) = p).card) n
          rw [hmod0, add_zero] at hdm
          rw [hdm, Nat.mul_comm]⟩
      rw [ht]
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    · intro hz
      have hv := congrArg ZMod.val hz
      simp only [ZMod.val_natCast, ZMod.val_zero] at hv
      exact hv
  unfold detWire
  rw [hmod]
  simp only [decide_eq_decide]
  exact hiff

#print axioms hitStep_poly
#print axioms weightCountW_poly
#print axioms weightCountW_length
#print axioms prodWC_poly
#print axioms detWire_poly
#print axioms phi_vecA_eq
#print axioms detWire_eq

end
end AdaptiveTape.StrokeMinor.StrokeDetWireSlim41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
