/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun
import AdaptiveWalshWireBatchInput
import AdaptiveWalshVisitSize

set_option maxHeartbeats 8000000

/-! # Header factors produced from the real wire alone

`Parent.factors p = (tally (A p.k), tally (W p.k), Header.wire (A p.k) p.s,
roleInput p.k)` is the input tape of the check-generation pipeline
(`Parent.serialHeaders` in `AdaptiveWalshVisitCheckRun`).  This file shows
that the first four fields of that tape — arity tally, batch-width tally,
the real header wire, and the width tally `tally k` — are produced from the
real header wire alone, at runtime, with no predecoded `k`, `A k` or
`W k` supplied:

* `headerFactors_bounded`: over *every* wire `w`, one fixed `BoundedTask`
  sends `send w` to
  `send (tally (walshArity (innerKOfWire w)), tally (parentWidth w), w,
  tally (innerKOfWire w))`.  The width is decoded from the wire's third
  tally field (`innerKOfWire`, via the checked
  `WalshWireBatchInput.innerK_realizes_of`), the batch width is the checked
  `batchWidth_tally_has_of` producer chained at that decoded width, and
  the arity tally is the checked width-free geometry producer
  `walshBatchGeometry_tally_bounded` chained at the decoded width
  `(innerKOfWire w, 0)` and projected.  Clocks are
  `C * (size w + 1)^d` for both time and space (via the checked
  `boundedTask_of_has` extractor in the wire regime).

* `parentFactors_bounded`: restricted (by `BoundedTask.on` + conform) to
  canonical wires `Header.wire (A k) s` with `s.w = componentBits k`
  (`innerKOfWire_canonical`, `parentWidth_canonical`, and
  `A k = walshArity k`), the output is exactly
  `(tally (A k), tally (W k), Header.wire (A k) s, tally k)`, for a parent
  `p` with `p.s.w = componentBits p.k`.

* `factors_size_le`: under the same width hypothesis and the record-count
  bound `count (A p.k) p.s ≤ 2 ^ (2 * p.k)`, the *whole* `Parent.factors`
  tape (including `roleInput`, whose three tallies are each at most the
  batch width) has size at most `2 * compactBound p.k`, the funding
  allowance of `AdaptiveWalshVisitSize`/`AdaptiveWalshVisitFunding`.

No new axioms; no `sorry`.
-/
namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open AdaptiveTape
open PhysicalWalshNode (Shape)
open AdaptiveTape.WalshWireBatchInput.Widths
open AdaptiveTape.WalshWireBatchInput
open WalshGeneratedPhysical

/-! ## §1 The arity of the generated axes is the sweep arity -/

/-- `A k = walshArity k` (the proof of `A_eq_walshArity` in
`AdaptiveWalshVisitSize`, restated with explicit namespaces). -/
theorem A_eq_walshArity' (k : ℕ) :
    WalshGeneratedPhysical.A k = AdaptiveTape.walshArity k := by
  unfold WalshGeneratedPhysical.A WalshGeneratedAxes BinaryQuery.Arity
    AdaptiveTape.walshArity
  omega

/-! ## §2 Arity tally from the decoded width, in the wire regime -/

/-- In any regime having the wire's third tally field and dominating the
decoded width, the arity tally `tally (walshArity (innerKOfWire (f x)))`
is realized: chain the checked width-free geometry producer
`walshBatchGeometry_tally_bounded` at the runtime pair
`(innerKOfWire (f x), 0)` (the `batchWidth_tally_has_of` pattern) and
project out the arity tally. -/
theorem arityTally_has_of {X : Type} {r : Regime X}
    {f : X → PhysicalWalshNode.Header.Wire}
    (hf : r.Has (fun x : X => (f x).1.2.2))
    (hdom : ∀ x : X, innerKOfWire (f x) ≤ r.scale x) :
    r.Has (fun x : X => tally (AdaptiveTape.walshArity (innerKOfWire (f x)))) := by
  have hkHas : r.Has (fun x : X => tally (innerKOfWire (f x))) :=
    innerK_realizes_of hf
  have hkpair : r.Has (fun x : X => (tally (innerKOfWire (f x)), tally 0)) :=
    Regime.Has.pair hkHas (Regime.fixed _)
  obtain ⟨dg, Cg, hgeom⟩ := AdaptiveTape.walshBatchGeometry_tally_bounded
  have hBT : Code.Task.BT r.scale
      (fun x : X => send (tally (innerKOfWire (f x)), tally 0))
      (fun x : X => send ((tally (AdaptiveTape.walshArity (innerKOfWire (f x))),
        tally (walshBatchWidth (innerKOfWire (f x)))),
        (tally (innerKOfWire (f x)), tally 0))) :=
    ⟨fun x => Cg * (innerKOfWire (f x) + 1) ^ dg,
     ⟨dg, Cg, fun x : X => Nat.mul_le_mul_left Cg (Nat.pow_le_pow_left
       (show innerKOfWire (f x) + 0 + 1 ≤ r.scale x + 1 by
         have h := hdom x
         omega) dg)⟩,
     by
       have h := hgeom.forget.on (fun x : X => (innerKOfWire (f x), 0))
       simpa using h⟩
  have hgeo : r.Has (fun x : X => ((tally (AdaptiveTape.walshArity (innerKOfWire (f x))),
        tally (walshBatchWidth (innerKOfWire (f x)))),
        (tally (innerKOfWire (f x)), tally 0))) := hkpair.chain hBT
  exact hgeo.ez (show Easy (fun q : (Tally × Tally) × (Tally × Tally) => q.1.1)
    by fun_prop)

/-! ## §3 The header factors from the real wire alone -/

/-- **Header factors from the real wire.** One fixed command: from
`send w` alone (no predecoded `k`, `A k`, `W k`) to
`send (tally (walshArity (innerKOfWire w)), tally (parentWidth w), w,
tally (innerKOfWire w))`, at clocks `C * (size w + 1)^d` for both time
and space.  Every field is decoded from the wire's own bytes: the width
`innerKOfWire w` from the third tally field, the batch width and arity
from that decoded width by the checked tally producers, and the wire
itself carried through. -/
theorem headerFactors_bounded :
    ∃ d C : ℕ,
      Space.BoundedTask (fun w : PhysicalWalshNode.Header.Wire => C * (size w + 1) ^ d)
        (fun w : PhysicalWalshNode.Header.Wire => C * (size w + 1) ^ d)
        (fun w => send w)
        (fun w => send (tally (AdaptiveTape.walshArity (innerKOfWire w)),
          tally (parentWidth w), w, tally (innerKOfWire w))) := by
  have hself : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => w) := Regime.self
  have hthird : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => w.1.2.2) :=
    hself.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
  have hk : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => tally (innerKOfWire w)) :=
    innerK_realizes_of hthird
  have hW : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => tally (parentWidth w)) :=
    batchWidth_tally_has_of hthird (fun w => innerKOfWire_le_size w)
  have hA : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire =>
        tally (AdaptiveTape.walshArity (innerKOfWire w))) :=
    arityTally_has_of hthird (fun w => innerKOfWire_le_size w)
  have hhas : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire =>
        (tally (AdaptiveTape.walshArity (innerKOfWire w)),
          tally (parentWidth w), w, tally (innerKOfWire w))) :=
    Regime.Has.pair hA (Regime.Has.pair hW (Regime.Has.pair hself hk))
  exact boundedTask_of_has (fun _ => rfl) (fun _ => rfl) hhas

/-! ## §4 At the canonical wire `Header.wire (A k) s`, width `componentBits k` -/

/-- The index type of canonical header wires at component width. -/
abbrev CanonIdx := Σ k : ℕ, {s : PhysicalWalshNode.Shape //
  s.w = FixedPoint.componentBits k}

/-- **Header factors on the real wire `Header.wire (A k) s`.** For every
canonical index `(k, s, hw)` with `s.w = componentBits k`, one fixed
`BoundedTask` (polynomial clocks in `size (Header.wire (A k) s)`) sends
`send (Header.wire (A k) s)` to exactly
`send (tally (A k), tally (W k), Header.wire (A k) s, tally k)`: the
decoded width is `k` (`innerKOfWire_canonical`), the batch width is
`walshBatchWidth k = W k` (`parentWidth_canonical`), and the arity is
`walshArity k = A k` (`A_eq_walshArity'`). -/
theorem canonHeaderFactors_bounded :
    ∃ d C : ℕ,
      Space.BoundedTask
        (fun i : CanonIdx => C * (size (PhysicalWalshNode.Header.wire (A i.1) i.2.1) + 1) ^ d)
        (fun i : CanonIdx => C * (size (PhysicalWalshNode.Header.wire (A i.1) i.2.1) + 1) ^ d)
        (fun i => send (PhysicalWalshNode.Header.wire (A i.1) i.2.1))
        (fun i => send (tally (A i.1), tally (W i.1),
          PhysicalWalshNode.Header.wire (A i.1) i.2.1, tally i.1)) := by
  obtain ⟨d, C, h⟩ := headerFactors_bounded
  refine ⟨d, C, ?_⟩
  have h' := h.on (fun i : CanonIdx => PhysicalWalshNode.Header.wire (A i.1) i.2.1)
  refine h'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  obtain ⟨k, ⟨s, hw⟩⟩ := i
  rw [innerKOfWire_canonical (A k) s hw, parentWidth_canonical (A k) s hw,
    A_eq_walshArity']

/-- **Parent form.** For a parent `p` whose shape has component width
(`p.s.w = componentBits p.k`), the same fixed command produces
`(tally (A p.k), tally (W p.k), Header.wire (A p.k) p.s, tally p.k)`
from the real wire `Header.wire (A p.k) p.s` alone, at polynomial clocks
in the wire size. -/
theorem parentHeaderFactors_bounded :
    ∃ d C : ℕ,
      Space.BoundedTask
        (fun i : {p : Parent // p.s.w = FixedPoint.componentBits p.k} =>
          C * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d)
        (fun i : {p : Parent // p.s.w = FixedPoint.componentBits p.k} =>
          C * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d)
        (fun i => send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s))
        (fun i => send (tally (A i.1.k), tally (W i.1.k),
          PhysicalWalshNode.Header.wire (A i.1.k) i.1.s, tally i.1.k)) := by
  obtain ⟨d, C, h⟩ := canonHeaderFactors_bounded
  refine ⟨d, C, ?_⟩
  have h' := h.on (fun i : {p : Parent // p.s.w = FixedPoint.componentBits p.k} =>
    (⟨i.1.k, ⟨i.1.s, i.2⟩⟩ : CanonIdx))
  exact h'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## §5 Funding: the whole `factors` tape is at most `2 * compactBound` -/

/-- **Size of the whole factors tape.** Under component width
(`p.s.w = componentBits p.k`) and the record-count bound
(`count (A p.k) p.s ≤ 2 ^ (2 * p.k)`), `size p.factors ≤ 2 * compactBound
p.k`.  Each tally field is charged by the batch width: `A k ≤ 4 * W k`
(`A_le_W`), `W k ≤ 4^112 * (k+1)^112` (`W_le_poly`), the wire costs at
most `1176 * k + 69` (the `wire_size_le` computation), and the three
`roleInput` tallies are each at most `W k` (the label width and shift
count are factors of `W k = walshShiftCount k * labelWidth k`, and the
repair-check count divides the shift count). -/
theorem factors_size_le (p : Parent)
    (hw : p.s.w = FixedPoint.componentBits p.k)
    (hcnt : PhysicalWalshNode.count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    size p.factors ≤ 2 * compactBound p.k := by
  have hwire : size (PhysicalWalshNode.Header.wire (A p.k) p.s) ≤ 1176 * p.k + 69 := by
    have h := PhysicalWalshNode.Header.scale_le_of_count (A_ge_two p.k) p.s hcnt
    have hcb : FixedPoint.componentBits p.k = 96 * p.k + 4 := rfl
    simp only [PhysicalWalshNode.Header.scale] at h
    omega
  have hA : A p.k ≤ 4 * W p.k := A_le_W p.k
  have hW : W p.k ≤ 4 ^ 112 * (p.k + 1) ^ 112 := W_le_poly p.k
  have hWpos : 0 < W p.k := walshBatchWidth_pos p.k
  have hlabel : labelWidth p.k ≤ W p.k := by
    have hpos : 0 < walshShiftCount p.k := by
      unfold walshShiftCount; positivity
    show labelWidth p.k ≤ walshBatchWidth p.k
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_left _ hpos
  have hshift : walshShiftCount p.k ≤ W p.k := by
    show walshShiftCount p.k ≤ walshBatchWidth p.k
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hrep : walshRepairChecks p.k ≤ W p.k :=
    (Nat.div_le_self _ _).trans hshift
  show size ((tally (A p.k), tally (W p.k),
    PhysicalWalshNode.Header.wire (A p.k) p.s, roleInput p.k)) ≤ _
  have hsize : size ((tally (A p.k), tally (W p.k),
      PhysicalWalshNode.Header.wire (A p.k) p.s, roleInput p.k)) =
      (2 * A p.k + 1) + (2 * W p.k + 1) +
        size (PhysicalWalshNode.Header.wire (A p.k) p.s) +
        size (roleInput p.k) + 3 := by
    unfold roleInput
    simp only [size_prod, size_tally, tally_length]
    ring
  have hrole : size (roleInput p.k) ≤ 6 * W p.k + 5 := by
    unfold roleInput
    simp only [size_prod, size_tally, tally_length]
    omega
  have hfin : (2 * A p.k + 1) + (2 * W p.k + 1) +
        size (PhysicalWalshNode.Header.wire (A p.k) p.s) +
        size (roleInput p.k) + 3 ≤
      44 * (4 ^ 112 * (p.k + 1) ^ 112) + 2380 * (p.k + 1) := by omega
  have hcard : 44 * (4 ^ 112 * (p.k + 1) ^ 112) + 2380 * (p.k + 1) =
      2 * (22 * (4 ^ 112 * (p.k + 1) ^ 112) + 1190 * (p.k + 1)) := by ring
  unfold compactBound
  rw [hsize, ← hcard]
  exact hfin

#print axioms A_eq_walshArity'
#print axioms arityTally_has_of
#print axioms headerFactors_bounded
#print axioms canonHeaderFactors_bounded
#print axioms parentHeaderFactors_bounded
#print axioms factors_size_le

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
