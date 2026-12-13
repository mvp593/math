/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentReached

/-! # The numeric envelope of the four-record guard on live moment rows

`AdaptiveWalshMomentReached.momentReached_lastAxis` shows that the last axis of
the check-width conversion is handed the forward moment row unchanged, and that
its obligation there is the four-record range fit
`PhysicalWalshBase.FitsGroup` of that row.  This file supplies that fit from
magnitudes, and then from the error bound that the *live* forward sweep already
carries, so no correctness hypothesis about the moment bank is introduced.

The two ingredients are the pinned kernel constants and the pinned roundoff
identity:

* `KernelPassMix.weighted_fits` turns a bound `B` on
  `‖Grid.meaning p w (v j)‖` into `FitsGroup` as soon as
  `(∑ j, |numerator (coeff b j)| / 2 ^ denom (coeff b)) * B * 2 ^ p < 2 ^ w`;
* the four-point Walsh row `PhysicalWalshBase.coeff b` has common denominator
  `1` and unit numerators, so that coefficient weight is exactly `2`.

Hence `‖FixedPoint.value k (v j)‖ ≤ 2 ^ (24 * k)` is sufficient: the envelope is
`2 * 2 ^ (24 * k) * 2 ^ (fractionBits k) = 2 ^ (94 * k + 2)` against the record
width `2 ^ (componentBits k) = 2 ^ (96 * k + 4)`, i.e. `2 * k + 2` spare bits.
The same estimate sharpened to the *unshifted* accumulator says the four-point
accumulator already fits at the record width (`Grid.focus`), without using the
final right shift.

Finally `Reached.good_lastAxis_of_row_bound` feeds the *live* forward moment row
error `walshForwardMomentRow_accuracy` (whose budget is the per-record check
headroom already consumed by the sweep) into the last-axis obligation, so at a
level-`1` shape the conversion's last child guard is a magnitude statement about
the forward packet itself.

Scope. Only the last axis is closed here, and only at `s.level = 1`, where the
descendants are terminal and the guard is a magnitude condition at all: for
`s.level ≥ 2` the chain's obligation is again `Ready` at the child shape, i.e.
the parent's own recursive contract, which is not a statement about
magnitudes. For the earlier axes `b ≠ Fin.last a` the child is handed a
`PhysicalWalshBase` base transform of a moment row rather than a moment row, so
`walshForwardMomentRow_accuracy` does not apply and no magnitude bound is
claimed. Nothing here changes the endpoint, the arena ledger, or any
representability bound.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPassMix
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext

/-! ## The pinned constants of a four-point Walsh row -/

/-- Every coefficient of a four-point Walsh row carries the same shift `1`, so
the common denominator of the row is `1`. -/
theorem coeff_denom (b : Fin 4) :
    KernelPassMix.denom (PhysicalWalshBase.coeff b) = 1 := by
  have h : (fun j : Fin 4 => (PhysicalWalshBase.coeff b j).2) = (fun _ => 1) := by
    funext j
    rfl
  rw [KernelPassMix.denom, h, Finset.sup_const Finset.univ_nonempty]

/-- The signed numerator of a four-point Walsh coefficient is a sign. -/
theorem coeff_first (b j : Fin 4) :
    (PhysicalWalshBase.coeff b j).1 = 1 ∨ (PhysicalWalshBase.coeff b j).1 = -1 := by
  unfold PhysicalWalshBase.coeff
  split <;> simp

/-- At the common denominator of the row, the numerator is the sign itself. -/
theorem coeff_numerator_one (b j : Fin 4) :
    |KernelPassMix.numerator 1 (PhysicalWalshBase.coeff b j)| = 1 := by
  have h2 : (PhysicalWalshBase.coeff b j).2 = 1 := rfl
  rw [KernelPassMix.numerator, h2, Nat.sub_self, pow_zero, mul_one]
  rcases coeff_first b j with h | h <;> rw [h] <;> norm_num

/-- In units of the common denominator every coefficient of a four-point Walsh
row has unit magnitude. -/
theorem coeff_numerator_abs (b j : Fin 4) :
    |KernelPassMix.numerator (KernelPassMix.denom (PhysicalWalshBase.coeff b))
      (PhysicalWalshBase.coeff b j)| = 1 := by
  rw [coeff_denom b]
  exact coeff_numerator_one b j

/-- The coefficient weight of a four-point Walsh row, at the common denominator,
is `2`: four unit numerators over the single binary shift. -/
theorem coeff_weight (b : Fin 4) :
    (∑ j : Fin 4,
        |((KernelPassMix.numerator (KernelPassMix.denom (PhysicalWalshBase.coeff b))
            (PhysicalWalshBase.coeff b j) : ℤ) : ℝ)| /
          (2 : ℝ) ^ (KernelPassMix.denom (PhysicalWalshBase.coeff b))) = 2 := by
  have term : ∀ j : Fin 4,
      |((KernelPassMix.numerator 1 (PhysicalWalshBase.coeff b j) : ℤ) : ℝ)| /
        (2 : ℝ) ^ 1 = 1 / 2 := by
    intro j
    rw [← Int.cast_abs, coeff_numerator_one b j]
    norm_num
  rw [coeff_denom b]
  rw [Finset.sum_congr rfl fun j _ => term j]
  norm_num

/-! ## Magnitudes of the four records bound the four-point fit -/

/-- Decoding a fixed-point record exposes its grid representation scaled by the
fractional width: a bound on the value is a bound on the unshifted grid cell. -/
theorem toC_aspect_le_of_value {k : ℕ} {x : FixedPoint.Record k} {M : ℝ}
    (h : ‖FixedPoint.value k x‖ ≤ M) :
    ‖Grid.toC (Grid.aspect x)‖ ≤ M * (2 : ℝ) ^ (FixedPoint.fractionBits k) := by
  have hv : ‖Grid.toC (Grid.aspect x) / (2 : ℂ) ^ (FixedPoint.fractionBits k)‖ ≤ M := h
  rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
    div_le_iff₀ (by positivity)] at hv
  linarith

/-- The unshifted four-point accumulator is the signed sum of the four grid
cells, so its magnitude is bounded by four times the largest one. -/
theorem toC_accum_le {k : ℕ} (v : Fin 4 → FixedPoint.Record k) {M : ℝ}
    (h : ∀ j, ‖FixedPoint.value k (v j)‖ ≤ M) (b : Fin 4) :
    ‖Grid.toC (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ v))‖ ≤
      4 * (M * (2 : ℝ) ^ (FixedPoint.fractionBits k)) := by
  have key : Grid.toC (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ v)) =
      ∑ j : Fin 4,
        ((KernelPassMix.numerator (KernelPassMix.denom (PhysicalWalshBase.coeff b))
          (PhysicalWalshBase.coeff b j) : ℤ) : ℂ) * Grid.toC (Grid.aspect (v j)) := by
    simp only [KernelPassMix.accum, map_sum, map_mul, map_intCast, zsmul_eq_mul,
      Function.comp_apply]
  rw [key]
  calc
    ‖∑ j : Fin 4, ((KernelPassMix.numerator (KernelPassMix.denom (PhysicalWalshBase.coeff b))
        (PhysicalWalshBase.coeff b j) : ℤ) : ℂ) * Grid.toC (Grid.aspect (v j))‖
        ≤ ∑ j : Fin 4, ‖((KernelPassMix.numerator
            (KernelPassMix.denom (PhysicalWalshBase.coeff b))
            (PhysicalWalshBase.coeff b j) : ℤ) : ℂ) * Grid.toC (Grid.aspect (v j))‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin 4, ‖Grid.toC (Grid.aspect (v j))‖ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs,
            coeff_numerator_abs b j]
          norm_num
    _ ≤ ∑ _j : Fin 4, M * (2 : ℝ) ^ (FixedPoint.fractionBits k) :=
          Finset.sum_le_sum fun j _ => toC_aspect_le_of_value (h j)
    _ = 4 * (M * (2 : ℝ) ^ (FixedPoint.fractionBits k)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num

/-- **The four-point range fit from magnitudes.** If the four records have value
inside `B`, and the `2 * B` (the pinned unit-numerator weight) pushed through the
fractional width still fits the record width, the rounded four-point accumulator
does not overflow. -/
theorem fitsGroup_of_meaning_le {p w : ℕ} (v : Fin 4 → Dusk.Grain w) (B : ℝ)
    (h : ∀ j, ‖Grid.meaning p w (v j)‖ ≤ B)
    (headroom : 2 * B * (2 : ℝ) ^ p < (2 : ℝ) ^ w) :
    PhysicalWalshBase.FitsGroup v := by
  intro b
  have key := KernelPassMix.weighted_fits (p := p) (d := KernelPassMix.denom
      (PhysicalWalshBase.coeff b)) (w := w)
    (a := fun j => KernelPassMix.numerator (KernelPassMix.denom (PhysicalWalshBase.coeff b))
      (PhysicalWalshBase.coeff b j)) (r := v) (B := B) h
    (by rw [coeff_weight b]; exact headroom)
  simpa only [KernelPassMix.accum, Function.comp_apply] using key

/-- The record-width instance: a value bound on the four records gives the
four-point fit at the fixed-point component width. -/
theorem fitsGroup_of_value_le {k : ℕ} (v : Fin 4 → FixedPoint.Record k) (M : ℝ)
    (h : ∀ j, ‖FixedPoint.value k (v j)‖ ≤ M)
    (headroom : 2 * M * (2 : ℝ) ^ (FixedPoint.fractionBits k) <
      (2 : ℝ) ^ (FixedPoint.componentBits k)) :
    PhysicalWalshBase.FitsGroup v :=
  fitsGroup_of_meaning_le v M h headroom

/-- The `2 ^ (24 * k)` envelope of the live forward sweep is inside the record
width at every check width: `94 * k + 2 < 96 * k + 4`. -/
theorem envelope_lt_componentBits (k : ℕ) :
    2 * (2 : ℝ) ^ (24 * k) * (2 : ℝ) ^ (FixedPoint.fractionBits k) <
      (2 : ℝ) ^ (FixedPoint.componentBits k) := by
  have expand : 2 * (2 : ℝ) ^ (24 * k) * (2 : ℝ) ^ (FixedPoint.fractionBits k)
      = (2 : ℝ) ^ (94 * k + 2) := by
    rw [show 94 * k + 2 = 24 * k + FixedPoint.fractionBits k + 1 by
      rw [FixedPoint.fractionBits]; omega, pow_add, pow_add]
    norm_num
    ring
  rw [expand, FixedPoint.componentBits]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Sharpened: the value envelope is inside the record width even with the four
unit numerators taken without the final right shift. -/
theorem envelope_focus_lt_componentBits (k : ℕ) :
    4 * ((2 : ℝ) ^ (24 * k) * (2 : ℝ) ^ (FixedPoint.fractionBits k)) <
      (2 : ℝ) ^ (FixedPoint.componentBits k) := by
  have expand : 4 * ((2 : ℝ) ^ (24 * k) * (2 : ℝ) ^ (FixedPoint.fractionBits k))
      = (2 : ℝ) ^ (94 * k + 3) := by
    rw [show 94 * k + 3 = 24 * k + FixedPoint.fractionBits k + 2 by
      rw [FixedPoint.fractionBits]; omega, pow_add, pow_add]
    norm_num
    ring
  rw [expand, FixedPoint.componentBits]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- **The four-record fit from the sweep envelope.** Four records whose values
fit the `2 ^ (24 * k)` source envelope of the forward moment sweep satisfy the
four-point range fit at the component width, for every check width. -/
theorem fitsGroup_of_envelope {k : ℕ} (v : Fin 4 → FixedPoint.Record k)
    (h : ∀ j, ‖FixedPoint.value k (v j)‖ ≤ (2 : ℝ) ^ (24 * k)) :
    PhysicalWalshBase.FitsGroup v :=
  fitsGroup_of_value_le v _ h (envelope_lt_componentBits k)

/-- Sharper than the fit: the *unshifted* four-point accumulator of four records
inside the sweep envelope already fits the record width, so the conversion's
single right shift never sees a wide intermediate. -/
theorem focus_accum_of_envelope {k : ℕ} (v : Fin 4 → FixedPoint.Record k)
    (h : ∀ j, ‖FixedPoint.value k (v j)‖ ≤ (2 : ℝ) ^ (24 * k)) (b : Fin 4) :
    Grid.focus (FixedPoint.componentBits k)
      (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ v)) := by
  refine Grid.short _ (Grid.into _) ?_
  exact (toC_accum_le v h b).trans_lt (envelope_focus_lt_componentBits k)


/-- The four-point fit is a condition on the four records only, so transporting
the record width along an equality does not change it. -/
theorem fitsGroup_cast {u v : ℕ} (h : u = v) (x : Fin 4 → Dusk.Grain u) :
    PhysicalWalshBase.FitsGroup (fun j => cast (congrArg Dusk.Grain h) (x j)) ↔
      PhysicalWalshBase.FitsGroup x := by
  subst h
  exact Iff.rfl

/-! ## The last axis at a level-`1` shape, from the live forward row error -/

open OAI.Computability.IntegerMultiplication.Code
open private momentRow from AdaptiveWalshMomentSweep
open private asRecord from AdaptiveWalshMomentPacket
open private fromRecord from AdaptiveWalshMomentPacket
open private record_roundtrip from AdaptiveWalshMomentPacket

namespace Reached

/-- The moment lane of a shape is exactly the record count of any of its
level-`1` children. -/
theorem momentLane_eq_count_descend {a W : ℕ} {s : Shape} (hl : 0 < s.level)
    (b : Fin (a + 1)) :
    walshMomentLaneLength a W s = count (a + 1) (descend (a + 1) W b s) := by
  rw [PhysicalWalshNode.child_count s b hl, walshMomentLaneLength]

open PhysicalWalshNode in
/-- The per-record check headroom already consumed by the live forward moment
row error `walshForwardMomentRow_accuracy`, at the reached column `n` of the
packet bank. -/
abbrev MomentRowBound {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) : Prop :=
  ∀ n : ℕ, (∑ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖) +
    walshShiftCount k * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)

open PhysicalWalshNode in
/-- **The last axis of the conversion at a level-`1` shape is a numeric
obligation.** If the four records handed to the last child fit the `2 ^ (24 * k)`
value envelope of the live forward sweep, the child `Good` guard that
`momentReached_lastAxis` extracts holds. Neither a supplied moment bank nor any
child chain is used: the obligation is discharged from the per-record check
headroom that the forward row error already consumes. -/
theorem good_lastAxis_of_row_bound {a W k : ℕ} (hw : 0 < W) (parent : Plan (a + 1) W W)
    {s : Shape} (hone : s.level = 1) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (b : Fin (a + 1))
    (budget : MomentRowBound width x l) :
    Good hw parent (descend (a + 1) W b s)
      (walshForwardMomentPacketData (a := a) (W := W) s width x l) := by
  let c := descend (a + 1) W b s
  have hl : 0 < s.level := by omega
  have hlevel : c.level = 0 := by
    show s.level - 1 = 0
    omega
  have hm : walshMomentLaneLength a W s = count (a + 1) c :=
    momentLane_eq_count_descend hl b
  have hinner : PhysicalWalshNode.inner (a + 1) c = 4 * c.suff := by
    rw [PhysicalWalshNode.inner, grow, hlevel]
    norm_num
  have hn : ∀ (g : Fin c.pref) (bl : Fin c.suff) (j : Fin 4),
      (g.val * 4 + j.val) * c.suff + bl.val < walshMomentLaneLength a W s := by
    intro g bl j
    have hg : g.val * 4 + j.val + 1 ≤ c.pref * 4 := by
      have := g.isLt
      have := j.isLt
      omega
    rw [hm, count, hinner, ← Nat.mul_assoc]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hg)
    rw [Nat.succ_mul]
    omega
  rw [show Good hw parent (descend (a + 1) W b s)
      (walshForwardMomentPacketData (a := a) (W := W) s width x l) ↔
      ∀ g : Fin c.pref, ∀ bl : Fin c.suff, PhysicalWalshBase.FitsGroup
        (fun j => walshForwardMomentPacketData (a := a) (W := W) s width x l
          ((g.val * 4 + j.val) * c.suff + bl.val)) from
    good_level_zero hw parent hlevel _]
  intro g bl
  have hstep : (fun j : Fin 4 => walshForwardMomentPacketData (a := a) (W := W) s width x l
        ((g.val * 4 + j.val) * c.suff + bl.val))
      = fun j : Fin 4 => fromRecord width
          (momentRow (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
            (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
            (fun _ => 0) ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩) := by
    funext j
    simp only [walshForwardMomentPacketData, dite_eq_left (hn g bl j)]
  rw [hstep]
  refine (fitsGroup_cast width.symm _).mpr (fitsGroup_of_envelope _ (fun j => ?_))
  have hacc := walshForwardMomentRow_accuracy
    (x := fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
    (l := l) (fun n => by simpa only using budget n.val)
    ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩
  dsimp only at hacc
  have hsplit : ‖FixedPoint.value k (momentRow
        (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩)‖
      ≤ ‖FixedPoint.value k (momentRow
          (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
          (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
          (fun _ => 0) ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩) -
        ∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
          ((fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
            j' ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩)‖ +
        ‖∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
          ((fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
            j' ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩)‖ := by
    have := norm_add_le
      (FixedPoint.value k (momentRow
        (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩) -
        ∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
          ((fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
            j' ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩))
      (∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
        ((fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
          j' ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩))
    rwa [sub_add_cancel] at this
  refine hsplit.trans ?_
  have hsum : ‖∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
        ((fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
          j' ⟨(g.val * 4 + j.val) * c.suff + bl.val, hn g bl j⟩)‖
      ≤ ∑ j' : Fin (walshShiftCount k),
        ‖((j'.val : ℂ) ^ l.val) * FixedPoint.value k
          (asRecord width (x j' ((g.val * 4 + j.val) * c.suff + bl.val)))‖ :=
    norm_sum_le _ _
  have := budget ((g.val * 4 + j.val) * c.suff + bl.val)
  linarith

open PhysicalWalshNode in
/-- The four-record fit that `momentReached_lastAxis` extracts from the child
chain, supplied instead from the per-record headroom of the live forward sweep.
This is exactly the last-axis obligation of
`walshForwardMomentConversion_readyAt` at a level-`1` shape, so on such shapes
the conversion's remaining readiness charge is the recursive one, not a
magnitude statement about the moment bank. -/
theorem momentLastAxis_fits_of_row_bound {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a + 1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (b : Fin (a + 1)) (budget : MomentRowBound width x l) :
    ∀ g : Fin (descend (a + 1) W b s).pref, ∀ c : Fin (descend (a + 1) W b s).suff,
      PhysicalWalshBase.FitsGroup
        (fun j => walshForwardMomentPacketData (a := a) (W := W) s width x l
          ((g.val * 4 + j.val) * (descend (a + 1) W b s).suff + c.val)) := by
  have hlevel : (descend (a + 1) W b s).level = 0 := by
    show s.level - 1 = 0
    omega
  exact fun g c => (good_level_zero hw parent hlevel _).mp
    (good_lastAxis_of_row_bound hw parent hone width x l b budget) g c

end Reached

end AdaptiveTape

#print axioms AdaptiveTape.coeff_denom
#print axioms AdaptiveTape.coeff_first
#print axioms AdaptiveTape.coeff_numerator_one
#print axioms AdaptiveTape.coeff_numerator_abs
#print axioms AdaptiveTape.coeff_weight
#print axioms AdaptiveTape.toC_aspect_le_of_value
#print axioms AdaptiveTape.toC_accum_le
#print axioms AdaptiveTape.fitsGroup_of_meaning_le
#print axioms AdaptiveTape.fitsGroup_of_value_le
#print axioms AdaptiveTape.envelope_lt_componentBits
#print axioms AdaptiveTape.envelope_focus_lt_componentBits
#print axioms AdaptiveTape.fitsGroup_of_envelope
#print axioms AdaptiveTape.focus_accum_of_envelope
#print axioms AdaptiveTape.fitsGroup_cast
#print axioms AdaptiveTape.Reached.momentLane_eq_count_descend
#print axioms AdaptiveTape.Reached.good_lastAxis_of_row_bound
#print axioms AdaptiveTape.Reached.momentLastAxis_fits_of_row_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
