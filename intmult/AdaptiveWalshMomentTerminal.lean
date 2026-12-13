/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentEnvelope

/-! # Terminal guard transfer for every axis of the check-width moment conversion

`s.level = 1` is the level at which the check-width conversion's children are
terminal: the row that reaches a child at axis `b` is the forward moment row
after the base passes of all later axes have already been applied, so its
records are no longer the raw emitted moment records.  This file bounds that
row and discharges the `Good` obligation of *every* axis, not just the last one.

The transfer has two exact ingredients.

* A terminal physical base pass is the pinned four-point normalized Walsh
  transform of each group of four consecutive records at the group stride.
  `PhysicalWalshBase.entry_error` bounds its stored output by the exact
  normalized row `∑ a, pairEntry … * meaning (x a)` plus `2 / 2^p` of rounding,
  and the four normalized entries have total weight `2` (four numerators `±1`
  over the common shift `1`).  Hence one pass maps a record envelope `M` to
  `2 * M + 2 / 2^p`, and it is executable exactly when `2 * M * 2^p < 2^w`
  (`fitsGroup_of_meaning_le`); that same inequality is the child guard.
* The axes of the conversion chain are applied from the last axis down, so the
  row reaching the child at axis `b` has passed through the base passes of the
  `a - b` later axes.  We iterate the transfer over that suffix on the actual
  lane indices, so the envelope at axis `b` is that of the emitted moment row
  pushed through `a - b` passes.

The only place where the number of Walsh axes meets the check width is the final
headroom arithmetic.  It is supplied by the volume bound `count (a+1) s ≤ 2^(2k)`
that the pinned endpoint already assumes (`PhysicalWalshNode.RunAccurateAt`),
which forces `a + 1 ≤ k`; we record that consequence explicitly
(`axes_le_of_count`) and use it only in the numeric headroom lemma. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshBase

namespace Reached

variable {a W : ℕ}

/-- A level-`1` shape has terminal children. -/
theorem descend_level_one {s : Shape} (hone : s.level = 1) (α : Fin (a+1)) :
    (descend (a+1) W α s).level = 0 := by
  show s.level - 1 = 0
  omega

/-- All children of a level-`1` shape carry the same number of records: one
`W`th of the parent lane. -/
theorem baseSize_descend {s : Shape} (hone : s.level = 1) (α : Fin (a+1)) :
    baseSize (descend (a+1) W α s) = laneCount a W s := by
  rw [← count_base (a+1) _ (descend_level_one hone α),
    child_count s α (by omega)]
  rfl

/-- The volume bound of the pinned endpoint forces the number of Walsh axes to
be at most the check width: a level-`1` shape already contains a whole
`2^(2*(a+1))`-record active field. -/
theorem axes_le_of_count {s : Shape} (hone : s.level = 1) {k : ℕ}
    (hvol : count (a+1) s ≤ 2^(2*k)) : a + 1 ≤ k := by
  have hinner : PhysicalWalshNode.inner (a+1) s = 2^(2*(a+1)) * s.suff := by
    rw [PhysicalWalshNode.inner, hone, grow, pow_one]
  have lower : 2^(2*(a+1)) ≤ count (a+1) s := by
    rw [PhysicalWalshNode.count, hinner]
    calc 2^(2*(a+1)) = 2^(2*(a+1)) * 1 * 1 := by ring
      _ ≤ 2^(2*(a+1)) * s.suff * s.pref := by
          gcongr
          · exact s.suff_pos
          · exact s.pref_pos
      _ = s.pref * (2^(2*(a+1)) * s.suff) := by ring
  have h2 : 2^(2*(a+1)) ≤ 2^(2*k) := lower.trans hvol
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
  omega

/-! ## Index arithmetic of the terminal physical base -/

/-- Every normalized four-point coefficient has magnitude `1/2`. -/
theorem pairEntry_norm (x y : Fin 2 → ZMod 2) :
    ‖((KernelPass.pairEntry x y : ℚ) : ℂ)‖ = 1 / 2 := by
  unfold KernelPass.pairEntry
  split <;> norm_num

/-- Two in-range digits and a suffix offset stay below the product extent. -/
theorem mul_add_lt {P S a b : ℕ} (ha : a < P * 4) (hb : b < S) :
    a * S + b < P * 4 * S := by
  have h1 : (a + 1) * S ≤ P * 4 * S := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  calc a * S + b < a * S + S := by omega
    _ ≤ P * 4 * S := h1

/-- The four records of one physical group stay inside the terminal extent. -/
theorem group_index_lt (c : Shape) (g : Fin c.pref) (b : Fin c.suff) (j : Fin 4) :
    (g.val * 4 + j.val) * c.suff + b.val < baseSize c := by
  rw [baseSize]
  refine mul_add_lt ?_ b.isLt
  have := Nat.mul_le_mul_right 4 (show g.val + 1 ≤ c.pref by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The group read by a terminal base pass at an in-range ordinal is again in
range. -/
theorem base_index_lt (c : Shape) {n : ℕ} (hn : n < baseSize c) (j : Fin 4) :
    (n / c.suff / 4 * 4 + j.val) * c.suff + n % c.suff < baseSize c := by
  have hs : 0 < c.suff := c.suff_pos
  rw [baseSize] at hn ⊢
  have h1 : c.pref * (c.suff * 4) = c.pref * 4 * c.suff := by ring
  have hdiv : n / c.suff / 4 < c.pref := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), h1]
    exact hn
  refine mul_add_lt ?_ (Nat.mod_lt _ hs)
  have := Nat.mul_le_mul_right 4 (show n / c.suff / 4 + 1 ≤ c.pref by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-! ## The transfer -/

variable (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)

/-- **One terminal physical base pass is a record-envelope transfer.** A
pointwise envelope `M` on the stored records of a terminal shape makes the pass
executable (its four-point range guard holds) and bounds every stored output
record by `2 * M + 2 / 2^p`: the exact normalized row carries four coefficients
of magnitude `1/2` (`pairEntry_norm`), and `entry_error` charges one rounding per
stored record. -/
theorem base_transfer {c : Shape} (hl : c.level = 0) {p : ℕ} {M : ℝ}
    (y : Data c) (hM : ∀ n, n < baseSize c → ‖Grid.meaning p c.w (y n)‖ ≤ M)
    (room : 2 * M * (2:ℝ) ^ p < (2:ℝ) ^ c.w) :
    Good hw parent c y ∧
      ∀ n, n < baseSize c →
        ‖Grid.meaning p c.w (run hw parent c y n)‖ ≤ 2 * M + 2 / (2:ℝ) ^ p := by
  have hfit : ∀ (g : Fin c.pref) (b : Fin c.suff),
      PhysicalWalshBase.FitsGroup (fun j : Fin 4 => y ((g.val * 4 + j.val) * c.suff + b.val)) := by
    intro g b
    refine fitsGroup_of_meaning_le (p := p) (w := c.w) (B := M) _ (fun j => hM _ (group_index_lt c g b j)) room
  constructor
  · rw [good_level_zero hw parent hl]
    exact hfit
  · intro n hn
    rw [run_base hw parent c hl]
    show ‖Grid.meaning p c.w (PhysicalWalshBase.transform
      (fun j : Fin 4 => y ((n / c.suff / 4 * 4 + j.val) * c.suff + n % c.suff))
      ⟨n / c.suff % 4, Nat.mod_lt _ (by decide)⟩)‖ ≤ 2 * M + 2 / (2:ℝ) ^ p
    let v : Fin 4 → Dusk.Grain c.w :=
      fun j => y ((n / c.suff / 4 * 4 + j.val) * c.suff + n % c.suff)
    let slot : Fin 4 := ⟨n / c.suff % 4, Nat.mod_lt _ (by decide)⟩
    have hfitv : PhysicalWalshBase.FitsGroup v := by
      refine fitsGroup_of_meaning_le (p := p) (w := c.w) (B := M) _ (fun j => hM _ (base_index_lt c hn j)) room
    have hentry := PhysicalWalshBase.entry_error p v hfitv slot
    have hsum : ‖∑ j : Fin 4, ((KernelPass.pairEntry (PhysicalWalshBase.bits slot)
          (PhysicalWalshBase.bits j) : ℚ) : ℂ) * Grid.meaning p c.w (v j)‖ ≤ 2 * M := by
      refine (norm_sum_le _ _).trans ?_
      have term : ∀ j : Fin 4, ‖((KernelPass.pairEntry (PhysicalWalshBase.bits slot)
            (PhysicalWalshBase.bits j) : ℚ) : ℂ) * Grid.meaning p c.w (v j)‖
          ≤ (1 / 2) * M := by
        intro j
        rw [norm_mul, pairEntry_norm]
        exact mul_le_mul_of_nonneg_left (hM _ (base_index_lt c hn j)) (by norm_num)
      refine (Finset.sum_le_sum fun j _ => term j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have h := norm_add_le (Grid.meaning p c.w (PhysicalWalshBase.transform v slot) -
      ∑ j : Fin 4, ((KernelPass.pairEntry (PhysicalWalshBase.bits slot)
        (PhysicalWalshBase.bits j) : ℚ) : ℂ) * Grid.meaning p c.w (v j))
      (∑ j : Fin 4, ((KernelPass.pairEntry (PhysicalWalshBase.bits slot)
        (PhysicalWalshBase.bits j) : ℚ) : ℂ) * Grid.meaning p c.w (v j))
    rw [sub_add_cancel] at h
    linarith


/-! ## The axis chain of the conversion -/

/-- The row obtained by running the children of the conversion at the axes of
`axs` on one row, in the order in which `KernelPass.fullConversion` executes
them (the last axis first). -/
def applyAxes (s : Shape) (axs : List (Fin (a+1))) (y : Data s) : Data s :=
  axs.foldr (fun α acc => run hw parent (descend (a+1) W α s) acc) y

/-- The conversion chain executes the axes from the last one down, so the row
it hands to a child is a fold of `run` at the descendant shapes. -/
theorem applyPlan_fullConversion {s : Shape} (axs : List (Fin (a+1))) (y : Data s) :
    (PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
        (KernelPass.fullConversion axs) s (fun _ => y) 0 =
      axs.foldr (fun α acc => run hw parent (descend (a+1) W α s) acc) y := by
  induction axs with
  | nil =>
    rw [show KernelPass.fullConversion ([] : List (Fin (a+1))) = KernelPass.identity from rfl,
      applyPlan_identity (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v)) s (fun _ => y)]
    rfl
  | cons b rest ih =>
    show (PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
        (KernelPass.Plan.seq (KernelPass.Plan.child b) (KernelPass.fullConversion rest))
        s (fun _ => y) 0 = _
    rw [show (PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
        (KernelPass.Plan.seq (KernelPass.Plan.child b) (KernelPass.fullConversion rest))
        s (fun _ => y) 0 = run hw parent (descend (a+1) W b s)
        ((PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
          (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
          (KernelPass.fullConversion rest) s (fun _ => y) 0) from rfl, ih]
    rfl

/-- One base pass turns an envelope `M` into `2 * M + 2 / 2^p`, exactly. -/
theorem envelope_step (M e : ℝ) (t : ℕ) :
    2 * ((2:ℝ) ^ t * M + ((2:ℝ) ^ t - 1) * e) + e =
      (2:ℝ) ^ (t + 1) * M + ((2:ℝ) ^ (t + 1) - 1) * e := by
  rw [pow_succ]
  ring

/-- The exact envelope is dominated by the simply iterated one. -/
theorem envelope_le (M e : ℝ) (he : 0 ≤ e) (t : ℕ) :
    (2:ℝ) ^ t * M + ((2:ℝ) ^ t - 1) * e ≤ (2:ℝ) ^ t * (M + e) := by
  have h : (1:ℝ) ≤ (2:ℝ) ^ t := one_le_pow₀ (by norm_num)
  nlinarith

/-- **The axis chain, bounded on the actual lane indices.** Starting from a row
whose stored records obey the envelope `M₀`, every axis child of the conversion
is executable and every record reaching it obeys the pushed-forward envelope.
The chain is processed in execution order, so the row reaching the child at the
head axis has already passed through the base passes of all tail axes. -/
theorem chain_transfer {s : Shape} (hone : s.level = 1) {p : ℕ} {M₀ : ℝ}
    (axs : List (Fin (a+1))) (y : Data s)
    (hM : ∀ n, n < laneCount a W s → ‖Grid.meaning p s.w (y n)‖ ≤ M₀)
    (room : ∀ t ≤ axs.length,
      2 * ((2:ℝ) ^ t * (M₀ + 2 / (2:ℝ) ^ p)) * (2:ℝ) ^ p < (2:ℝ) ^ s.w) :
    (∀ n, n < laneCount a W s →
        ‖Grid.meaning p s.w (applyAxes hw parent s axs y n)‖ ≤
          (2:ℝ) ^ axs.length * M₀ + ((2:ℝ) ^ axs.length - 1) * (2 / (2:ℝ) ^ p)) ∧
      leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v))
        axs s (fun _ => y) := by
  induction axs generalizing y with
  | nil =>
    refine ⟨?_, trivial⟩
    intro n hn
    have hy : applyAxes hw parent s ([] : List (Fin (a+1))) y = y := rfl
    rw [hy]
    have hlen0 : ([] : List (Fin (a+1))).length = 0 := rfl
    rw [hlen0]
    simpa using hM n hn
  | cons b rest ih =>
    have hlen : rest.length ≤ (b :: rest).length := by simp
    obtain ⟨hbound, hchain⟩ := ih y hM (fun t ht => room t (ht.trans hlen))
    have hlv : (descend (a+1) W b s).level = 0 := descend_level_one hone b
    have hbs : baseSize (descend (a+1) W b s) = laneCount a W s := baseSize_descend hone b
    have hM' : ∀ n, n < baseSize (descend (a+1) W b s) →
        ‖Grid.meaning p (descend (a+1) W b s).w (applyAxes hw parent s rest y n)‖ ≤
          (2:ℝ) ^ rest.length * M₀ + ((2:ℝ) ^ rest.length - 1) * (2 / (2:ℝ) ^ p) := by
      intro n hn
      rw [hbs] at hn
      exact hbound n hn
    have hroom' : 2 * ((2:ℝ) ^ rest.length * M₀ + ((2:ℝ) ^ rest.length - 1) * (2 / (2:ℝ) ^ p)) *
        (2:ℝ) ^ p < (2:ℝ) ^ (descend (a+1) W b s).w := by
      have h1 : (2:ℝ) ^ rest.length * M₀ + ((2:ℝ) ^ rest.length - 1) * (2 / (2:ℝ) ^ p)
          ≤ (2:ℝ) ^ rest.length * (M₀ + 2 / (2:ℝ) ^ p) :=
        envelope_le M₀ _ (by positivity) rest.length
      have h2 : 2 * ((2:ℝ) ^ rest.length * M₀ + ((2:ℝ) ^ rest.length - 1) * (2 / (2:ℝ) ^ p)) *
          (2:ℝ) ^ p
          ≤ 2 * ((2:ℝ) ^ rest.length * (M₀ + 2 / (2:ℝ) ^ p)) * (2:ℝ) ^ p := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      exact h2.trans_lt (room rest.length (by simp))
    obtain ⟨hgood, hstep⟩ := base_transfer (p := p) (M := (2:ℝ) ^ rest.length * M₀ +
      ((2:ℝ) ^ rest.length - 1) * (2 / (2:ℝ) ^ p)) hw parent hlv
        (applyAxes hw parent s rest y) hM' hroom'
    refine ⟨?_, ?_⟩
    · intro n hn
      have hstepn := hstep n (by rw [hbs]; exact hn)
      show ‖Grid.meaning p s.w (applyAxes hw parent s (b :: rest) y n)‖ ≤
        (2:ℝ) ^ (rest.length + 1) * M₀ + ((2:ℝ) ^ (rest.length + 1) - 1) * (2 / (2:ℝ) ^ p)
      exact hstepn.trans (le_of_eq (envelope_step M₀ (2 / (2:ℝ) ^ p) rest.length))
    · refine (leafChain_cons (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v)) b rest s
        (fun _ => y)).mpr ⟨hchain, ?_⟩
      rw [applyPlan_fullConversion]
      exact hgood

end Reached

/-! ## The emitted forward moment records -/

section Moment

open OAI.Computability.IntegerMultiplication.Code (tally)
open private momentRow from AdaptiveWalshMomentSweep
open private asRecord from AdaptiveWalshMomentPacket
open private fromRecord from AdaptiveWalshMomentPacket

/-- Transporting a record along a width equality does not change its value. -/
theorem meaning_cast {w w' : ℕ} (h : w = w') (p : ℕ) (z : Dusk.Grain w') :
    Grid.meaning p w (cast (congrArg Dusk.Grain h.symm) z) = Grid.meaning p w' z := by
  cases h
  rfl

/-- Transporting a record along the width equality does not change its value. -/
theorem meaning_fromRecord {s : Shape} {k : ℕ} (h : s.w = FixedPoint.componentBits k)
    (p : ℕ) (z : FixedPoint.Record k) :
    Grid.meaning p s.w (fromRecord h z) = Grid.meaning p (FixedPoint.componentBits k) z :=
  meaning_cast h p z

/-- The zero record has zero value. -/
theorem value_zero (k : ℕ) : FixedPoint.value k (0 : FixedPoint.Record k) = 0 := by
  unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
  simp

/-- The per-record check headroom of the live forward row error bounds the
value of every stored moment record. -/
theorem momentRow_value_le {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l) (n : ℕ) :
    ‖FixedPoint.value k (if hc : n < walshMomentLaneLength a W s then
      momentRow (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) ⟨n, hc⟩ else 0)‖ ≤ (2:ℝ) ^ (24 * k) := by
  by_cases hc : n < walshMomentLaneLength a W s
  · rw [dite_eq_left hc]
    have hacc := walshForwardMomentRow_accuracy
      (x := fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
      (l := l) (fun n => by simpa only using budget n.val) ⟨n, hc⟩
    dsimp only at hacc
    have hsplit := norm_add_le (FixedPoint.value k (momentRow
        (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) ⟨n, hc⟩) -
        ∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
          (asRecord width (x j' n)))
      (∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
        (asRecord width (x j' n)))
    rw [sub_add_cancel] at hsplit
    have hsum : ‖∑ j' : Fin (walshShiftCount k), (j'.val : ℂ) ^ l.val * FixedPoint.value k
          (asRecord width (x j' n))‖
        ≤ ∑ j' : Fin (walshShiftCount k),
          ‖(j'.val : ℂ) ^ l.val * FixedPoint.value k (asRecord width (x j' n))‖ :=
      norm_sum_le _ _
    have hb := budget n
    linarith
  · rw [dite_eq_right hc, value_zero, norm_zero]
    positivity

/-- **The emitted moment records obey the source envelope.** Every record of the
actual forward moment packet, read at every lane ordinal, is inside the
`2^(24k)` envelope the forward sweep already carries. -/
theorem momentPacket_meaning_le {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l) (n : ℕ) :
    ‖Grid.meaning (FixedPoint.fractionBits k) s.w
      (walshForwardMomentPacketData (a := a) (W := W) s width x l n)‖ ≤ (2:ℝ) ^ (24 * k) := by
  rw [show walshForwardMomentPacketData (a := a) (W := W) s width x l n = fromRecord width
    (if hc : n < walshMomentLaneLength a W s then
      momentRow (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) ⟨n, hc⟩ else 0) from rfl]
  rw [meaning_fromRecord]
  exact momentRow_value_le width x l budget n

end Moment

/-! ## The headroom arithmetic -/

/-- The headroom arithmetic of the whole chain: the emitted envelope pushed
through at most `t ≤ k` base passes still fits the record width. This is the only
step that uses the axis-count linkage `a + 1 ≤ k` forced by the pinned volume
bound. -/
theorem momentHeadroom {k t : ℕ} (ht : t ≤ k) :
    2 * ((2:ℝ) ^ t * ((2:ℝ) ^ (24 * k) + 2 / (2:ℝ) ^ (FixedPoint.fractionBits k))) *
      (2:ℝ) ^ (FixedPoint.fractionBits k) < (2:ℝ) ^ (FixedPoint.componentBits k) := by
  have hY : ((2:ℝ) ^ (24 * k) + 2 / (2:ℝ) ^ (FixedPoint.fractionBits k)) *
      (2:ℝ) ^ (FixedPoint.fractionBits k) = (2:ℝ) ^ (94 * k + 1) + 2 := by
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ) ^ (FixedPoint.fractionBits k) ≠ 0)]
    congr 1
    rw [← pow_add]
    congr 1
    unfold FixedPoint.fractionBits
    ring
  have key : 2 * ((2:ℝ) ^ t * ((2:ℝ) ^ (24 * k) + 2 / (2:ℝ) ^ (FixedPoint.fractionBits k))) *
      (2:ℝ) ^ (FixedPoint.fractionBits k)
      = (2:ℝ) ^ (t + 1) * ((2:ℝ) ^ (94 * k + 1) + 2) := by
    calc 2 * ((2:ℝ) ^ t * ((2:ℝ) ^ (24 * k) + 2 / (2:ℝ) ^ (FixedPoint.fractionBits k))) *
        (2:ℝ) ^ (FixedPoint.fractionBits k)
        = ((2:ℝ) ^ t * 2) *
          (((2:ℝ) ^ (24 * k) + 2 / (2:ℝ) ^ (FixedPoint.fractionBits k)) *
            (2:ℝ) ^ (FixedPoint.fractionBits k)) := by ring
      _ = _ := by rw [← pow_succ, hY]
  rw [key, FixedPoint.componentBits]
  have h2 : (2:ℝ) ≤ (2:ℝ) ^ (94 * k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 94 * k + 1 by omega)
  calc (2:ℝ) ^ (t + 1) * ((2:ℝ) ^ (94 * k + 1) + 2)
      ≤ (2:ℝ) ^ (k + 1) * ((2:ℝ) ^ (94 * k + 1) + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    _ ≤ (2:ℝ) ^ (k + 1) * (2 * (2:ℝ) ^ (94 * k + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (2:ℝ) ^ (95 * k + 3) := by
        have e1 : (2:ℝ) ^ (k + 1) * 2 = (2:ℝ) ^ (k + 2) := by rw [← pow_succ]
        rw [← mul_assoc, e1, ← pow_add]
        congr 1
        ring
    _ < (2:ℝ) ^ (96 * k + 4) := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega)

/-! ## Level-`1` readiness of the conversion, for every axis -/

/-- **Readiness of the whole axis chain on one emitted forward moment row.** The
chain guard at each axis is discharged from the live forward row error, so no
correctness hypothesis about the moment bank is used and no axis is privileged:
the row reaching the child at axis `b` is the emitted moment row pushed through
the base passes of the later axes, and its envelope is tracked exactly. -/
theorem momentChain_ready {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) :
    Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v))
      (List.finRange (a+1)) s (fun _ => walshForwardMomentPacketData (a := a) (W := W) s width x l) := by
  have hle : a + 1 ≤ k := Reached.axes_le_of_count hone hvol
  refine (Reached.chain_transfer (p := FixedPoint.fractionBits k) (M₀ := (2:ℝ) ^ (24*k))
    hw parent hone (List.finRange (a+1))
    (walshForwardMomentPacketData (a := a) (W := W) s width x l)
    (fun n _ => momentPacket_meaning_le width x l budget n) ?_).2
  intro t ht
  rw [List.length_finRange] at ht
  simpa only [width] using momentHeadroom (k := k) (t := t) (by omega)

/-- **Level-`1` readiness of the check-width moment conversion on the actual
emitted forward packet.** The readiness hypothesis of the composed runner is
discharged at every axis from the per-record check headroom that the live
forward row error already consumes. The only extra hypothesis is the pinned
volume bound `count (a+1) s ≤ 2^(2k)`, which is also what forces the axis-count
linkage `a + 1 ≤ k` used in the headroom arithmetic. -/
theorem walshForwardMomentConversion_readyAt_level_one {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (budget : ∀ l : Fin (walshRepairChecks k), Reached.MomentRowBound width x l)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x) :=
  (Reached.walshForwardMomentConversion_readyAt hw parent width x).mpr
    (fun l => momentChain_ready hw parent hone width x l (budget l) hvol)

/-- The guard that the chain attaches to one axis, extracted from the chain of
any split of the axis list. -/
theorem leafChain_guard_of_split {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (α : Fin (a+1))
    (L1 L2 : List (Fin (a+1)))
    (x : Rows (work a W) s 1)
    (h : Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v))
      (L1 ++ α :: L2) s x) :
    Good hw parent (descend (a+1) W α s)
      ((PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
        (KernelPass.fullConversion L2) s x 0) := by
  induction L1 with
  | nil =>
    exact ((Reached.leafChain_cons (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v)) α L2 s x).mp h).2
  | cons c L1 ih =>
    rw [List.cons_append] at h
    exact ih ((Reached.leafChain_cons (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v)) c (L1 ++ α :: L2) s x).mp h).1

/-- **Every axis of the check-width conversion is handed a good terminal input.**
For any split of the axis list at `α`, the child at `α` receives the emitted
moment row pushed through the base passes of the later axes `L2`, and its
four-record range guard holds. This is the per-axis form of `momentChain_ready`
and therefore holds for all `a+1` axes. -/
theorem momentConversion_child_good {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k))
    (α : Fin (a+1)) (L1 L2 : List (Fin (a+1)))
    (hsplit : List.finRange (a+1) = L1 ++ α :: L2) :
    Good hw parent (descend (a+1) W α s)
      (Reached.applyAxes hw parent s L2
        (walshForwardMomentPacketData (a := a) (W := W) s width x l)) := by
  have hchain := momentChain_ready hw parent hone width x l budget hvol
  rw [hsplit] at hchain
  have hguard := leafChain_guard_of_split hw parent α L1 L2
    (fun _ => walshForwardMomentPacketData (a := a) (W := W) s width x l) hchain
  rwa [Reached.applyPlan_fullConversion] at hguard

end AdaptiveTape

#print axioms AdaptiveTape.Reached.descend_level_one
#print axioms AdaptiveTape.Reached.baseSize_descend
#print axioms AdaptiveTape.Reached.axes_le_of_count
#print axioms AdaptiveTape.Reached.pairEntry_norm
#print axioms AdaptiveTape.Reached.mul_add_lt
#print axioms AdaptiveTape.Reached.group_index_lt
#print axioms AdaptiveTape.Reached.base_index_lt
#print axioms AdaptiveTape.Reached.base_transfer
#print axioms AdaptiveTape.Reached.applyAxes
#print axioms AdaptiveTape.Reached.applyPlan_fullConversion
#print axioms AdaptiveTape.Reached.envelope_step
#print axioms AdaptiveTape.Reached.envelope_le
#print axioms AdaptiveTape.Reached.chain_transfer
#print axioms AdaptiveTape.meaning_cast
#print axioms AdaptiveTape.meaning_fromRecord
#print axioms AdaptiveTape.value_zero
#print axioms AdaptiveTape.momentRow_value_le
#print axioms AdaptiveTape.momentPacket_meaning_le
#print axioms AdaptiveTape.momentHeadroom
#print axioms AdaptiveTape.momentChain_ready
#print axioms AdaptiveTape.walshForwardMomentConversion_readyAt_level_one
#print axioms AdaptiveTape.leafChain_guard_of_split
#print axioms AdaptiveTape.momentConversion_child_good
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
