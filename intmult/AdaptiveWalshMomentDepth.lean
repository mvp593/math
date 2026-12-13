/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentScale
import AdaptiveWalshConcrete
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeIdeal

/-! # The check-width moment conversion at positive depth

`AdaptiveWalshMomentTerminal.walshForwardMomentConversion_readyAt_level_one`
discharges the readiness of the check-width conversion at `s.level = 1`, where
every child of the axis chain is terminal and the guard is a four-record range
fit.  For `s.level ≥ 2` the child at every axis has positive level as well, so
`Good hw parent c y` is `Ready (nodeOps hw parent) (nodeGuards hw parent) parent
c (lane (a+1) W c y)` (`PhysicalWalshNode.good_of_step`): the obligation is the
parent's own recursive contract evaluated on the row that the conversion
actually hands to that child.  This file records that transfer.

## What is proved here

* **Exact total active-size charging of all axis child envelopes.**  Every
  child of a shape has the *same* active record count,
  `count (a+1) (descend (a+1) W α s) = groups W s * inner (a+1) s`
  (`PhysicalWalshNode.child_count`), hence the sum over all `a+1` axes is
  `(a+1) * laneCount a W s`, and `W * ∑ = (a+1) * count (a+1) s`
  (`total_child_size`): the whole family of axis child envelopes is exactly an
  `(a+1)/W` fraction of the parent's active field, in particular at most the
  parent's own active size whenever `a+1 ≤ W` (`total_child_size_le`).  This is
  a space statement and it holds at every positive level.

* **The active norm is axis independent.**  Because the child counts agree,
  the active (Euclidean) norm of a row at any child shape is the same number
  (`norm_nodeValues_descend_eq`), so a single number per shape carries the
  magnitude envelope of every axis.

* **Magnitude-and-readiness transfer along the axis chain.**  A node run
  preserves the active norm up to its committed error
  (`norm_nodeValues_run_le`, from `NodeAccurate` and the isometry
  `FlatWalshNode.idealRow_isometry`), so the row reaching the child at the
  `t`-th axis from the end has active norm at most `M + t * δ`.  The chain
  transfer (`chain_transfer_pos`) turns the *explicit prefix budget*
  `R * (M + t * δ + 1) ≤ T` for all `t ≤ axs.length` into the readiness of that
  whole chain, with the guard at every axis obtained from
  `NodeAccurate hw parent (fractionBits k) (descend (a+1) W α s) R T δ` — the
  parent contract evaluated at the *reached child shape*, never a `Good`
  hypothesis for the chain and never an arbitrary `Ready`.

* **Instantiation at the pinned contract.**  `RunAccurateAt hw parent k` is
  exactly such a contract at every admissible child:
  `nodeAccurate_of_runAccurateAt` derives the child instance from the child's
  own width, prefix divisibility, depth `2^c.level ≤ k`, and volume
  `count (a+1) c ≤ 2^(2k)` (all inherited from the reached parent shape), with
  the explicit constants `R = 2^(17k)+1`, `T = R^2`, `δ = 1/2^(68k)`.  The
  resulting `walshForwardMomentConversion_readyAt_of_childEnvelope` is the
  readiness of the check-width moment conversion of the live forward packet at
  **any** depth ≥ 2, from the single magnitude hypothesis
  `childValues … + (a+1) * δ ≤ 2^(17k)` on the row that reaches the children.

## The magnitude gap, checked

The magnitude hypothesis is not discharged here, and the reason is formalised
rather than asserted.  At depth `≥ 2` the child's active field is the whole
moment lane, so the per-record headroom `2^(24k)` of the live forward row
(`MomentRowBound`, via `momentPacket_meaning_le`) only forces the active norm
`sqrt (laneCount) * 2^(24k) ≤ 2^(25k)`
(`childValues_le_of_record_bound`, `momentChildEnvelope_of_rowBound`), while the
parent contract accepts active fields inside `2^(17k)`
(`envelope_gap`: `2^(17k) < 2^(25k)` at `k > 0`).  So `MomentRowBound` cannot
discharge the child envelope: closing higher depth needs a genuine *active-norm*
estimate for the moment lane, a factor `2^(8k)` better than the record envelope,
at the top scale where the weighted column already fits.  That is the next
seam, and it is not claimed here.  Nothing in this file changes the endpoint,
the arena ledger, or any supplied bank.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

variable {a W : ℕ}

/-! ## The active field of a row and of its children -/

/-- A node's target row has the same active norm as its input row: the ideal
row is an isometry on the active field. -/
theorem norm_nodeTarget (A frac : ℕ) (s : Shape) (x : Data s) :
    ‖nodeTarget A frac s x‖ = ‖nodeValues A frac s x‖ := by
  have h := FlatWalshNode.idealRow_isometry A s (meaningRow frac x)
  rw [nodeTarget, nodeValues, atWidth, atWidth, h,
    (FlatWalshNode.nodeIsometry A s).norm_map]

/-- All children of a shape carry the same number of active records. -/
theorem count_descend_eq {s : Shape} (hl : 0 < s.level) (α β : Fin (a+1)) :
    count (a+1) (descend (a+1) W α s) = count (a+1) (descend (a+1) W β s) := by
  rw [child_count s α hl, child_count s β hl]

/-- The active norm only sees the active width of the row. -/
theorem atWidth_norm_congr {m n : ℕ} (h : m = n) (v : IdealRow) :
    ‖atWidth m v‖ = ‖atWidth n v‖ := by
  subst h
  rfl

/-- **The child envelope is axis independent.**  A row has the same active norm
at every child shape of a shape, because all children share the record count
and the active width (the descending shape keeps `s.w`). -/
theorem norm_nodeValues_descend_eq (frac : ℕ) {s : Shape} (hl : 0 < s.level)
    (α β : Fin (a+1)) (y : Data s) :
    ‖nodeValues (a+1) frac (descend (a+1) W α s) y‖ =
      ‖nodeValues (a+1) frac (descend (a+1) W β s) y‖ := by
  have hrow : meaningRow frac (s := descend (a+1) W α s) y
      = meaningRow frac (s := descend (a+1) W β s) y := rfl
  have h := count_descend_eq (W := W) hl α β
  simp only [nodeValues]
  rw [hrow]
  exact atWidth_norm_congr h _

/-! ## Exact charging of all axis child envelopes -/

/-- The one-lane active field of a shape is inside its whole active field. -/
theorem laneCount_le_count (hW : 0 < W) {s : Shape} (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) : laneCount a W s ≤ count (a+1) s := by
  have h := groups_mul (W := W) hl hd
  calc laneCount a W s = groups W s * PhysicalWalshNode.inner (a+1) s := rfl
    _ ≤ (groups W s * W) * PhysicalWalshNode.inner (a+1) s :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hW)
    _ = count (a+1) s := by rw [count, h]

/-- **All axis children have the same active size**, so the total of the `A`
child envelopes is `A * laneCount`. -/
theorem sum_count_descend {A W : ℕ} {s : Shape} (hl : 0 < s.level) :
    ∑ α : Fin A, count A (descend A W α s) = A * (groups W s * inner A s) := by
  rw [Finset.sum_congr rfl
      (fun α (_ : α ∈ (Finset.univ : Finset (Fin A))) => child_count s α hl),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_id]

/-- **The exact total active size of the axis child family.**  Under the
divisibility that the pinned recursion assumes, the `A = a+1` child envelopes
together are exactly an `A/W` fraction of the parent's active field. -/
theorem total_child_size {s : Shape} (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) :
    W * (∑ α : Fin (a+1), count (a+1) (descend (a+1) W α s)) =
      (a+1) * count (a+1) s := by
  have h := groups_mul (W := W) hl hd
  rw [sum_count_descend (A := a+1) hl, count, ← h]
  ring

/-- **Charging all axis child envelopes at once.**  If the axis count does not
exceed the batch width, the whole family of child envelopes fits inside the
parent's own active field. -/
theorem total_child_size_le (hW : 0 < W) {s : Shape} (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (hA : a+1 ≤ W) :
    ∑ α : Fin (a+1), count (a+1) (descend (a+1) W α s) ≤ count (a+1) s := by
  have h1 := total_child_size (a := a) hl hd
  have h2 : (a+1) * count (a+1) s ≤ W * count (a+1) s := Nat.mul_le_mul_right _ hA
  have h3 : W * (∑ α : Fin (a+1), count (a+1) (descend (a+1) W α s)) ≤
      W * count (a+1) s := by
    rw [h1]
    exact h2
  exact Nat.le_of_mul_le_mul_left h3 hW

/-! ## Magnitude transfer through one node run -/

/-- **A node run preserves the active norm up to its committed error.**  This
is the magnitude half of the recursive contract: the exact action is an
isometry on the active field, so earlier error passes through with gain one and
the node adds its own `δ`. -/
theorem norm_nodeValues_run_le {c : Shape} {frac : ℕ} {R T δ : ℝ}
    (hW : 0 < W) (parent : Plan (a+1) W W)
    (child : NodeAccurate hW parent frac c R T δ)
    {x : Data c} {M : ℝ} (hM : ‖nodeValues (a+1) frac c x‖ ≤ M) (hb : R*(M+1) ≤ T) :
    ‖nodeValues (a+1) frac c (run hW parent c x)‖ ≤ M + δ := by
  obtain ⟨-, err⟩ := child x M hM hb
  have h := norm_le_norm_sub_add (nodeValues (a+1) frac c (run hW parent c x))
    (nodeTarget (a+1) frac c x)
  rw [norm_nodeTarget] at h
  linarith

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

variable {a W : ℕ}

namespace Reached

/-- **The child envelope of a shape**: the active norm of a row read at any of
the shape's children.  The choice of axis is irrelevant
(`norm_nodeValues_descend_eq`). -/
noncomputable def childValues (frac : ℕ) (s : Shape) (y : Data s) : ℝ :=
  ‖nodeValues (a+1) frac (descend (a+1) W (0 : Fin (a+1)) s) y‖

theorem childValues_eq {frac : ℕ} {s : Shape} (hl : 0 < s.level)
    (α : Fin (a+1)) (y : Data s) :
    childValues (a := a) (W := W) frac s y =
      ‖nodeValues (a+1) frac (descend (a+1) W α s) y‖ :=
  norm_nodeValues_descend_eq (W := W) frac hl 0 α y

variable (hw : 0 < W) (parent : Plan (a+1) W W)

/-- **Magnitude-and-readiness transfer at positive child levels.**  At a shape
with `2 ≤ s.level` every child of the axis chain again has positive level, so
the chain's guard at each axis is the parent contract at that child shape.  A
`NodeAccurate` bundle at the child shapes, plus the explicit prefix budget
`R * (M + t * δ + 1) ≤ T` for every number `t` of already-applied axes, gives:

* the active norm of the row after the whole chain is at most `M + length * δ`
  (one additive cascade per node, no multiplicative growth), and
* the reached readiness of the whole chain (`leafChain`), i.e. the parent
  contract at each reached child input. -/
theorem chain_transfer_pos {k : ℕ} {s : Shape} (hpos : 2 ≤ s.level)
    (axs : List (Fin (a+1))) (y : Data s) {R T δ M : ℝ} (_hR : 0 < R) (_hδ : 0 ≤ δ)
    (child : ∀ α : Fin (a+1),
      NodeAccurate hw parent (FixedPoint.fractionBits k) (descend (a+1) W α s) R T δ)
    (hM : childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y ≤ M)
    (budget : ∀ t ≤ axs.length, R * (M + (t : ℝ) * δ + 1) ≤ T) :
    childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (applyAxes hw parent s axs y) ≤ M + (axs.length : ℝ) * δ ∧
      leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v))
        axs s (fun _ => y) := by
  induction axs generalizing y with
  | nil =>
    refine ⟨?_, trivial⟩
    rw [show applyAxes hw parent s ([] : List (Fin (a+1))) y = y from rfl]
    simpa using hM
  | cons b rest ih =>
    have hlen : rest.length ≤ (b :: rest).length := by simp
    have hl : 0 < s.level := by omega
    obtain ⟨henv, hchain⟩ := ih y hM (fun t ht => budget t (ht.trans hlen))
    have hM' : ‖nodeValues (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
        (applyAxes hw parent s rest y)‖ ≤ M + (rest.length : ℝ) * δ := by
      rw [← childValues_eq (a := a) (W := W) (frac := FixedPoint.fractionBits k) hl b]
      exact henv
    have hb : R * ((M + (rest.length : ℝ) * δ) + 1) ≤ T := by
      have := budget rest.length (by simp)
      linarith
    obtain ⟨good, -⟩ := child b (applyAxes hw parent s rest y) _ hM' hb
    refine ⟨?_, ?_⟩
    · have hstep := norm_nodeValues_run_le hw parent (child b) hM' hb
      have hlens : (((b :: rest).length : ℕ) : ℝ) = ((rest.length : ℕ) : ℝ) + 1 := by
        simp
      rw [show applyAxes hw parent s (b :: rest) y
          = run hw parent (descend (a+1) W b s) (applyAxes hw parent s rest y) from rfl]
      unfold childValues
      have hswap : ‖nodeValues (a+1) (FixedPoint.fractionBits k) (descend (a+1) W 0 s)
            (run hw parent (descend (a+1) W b s) (applyAxes hw parent s rest y))‖
          = ‖nodeValues (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
            (run hw parent (descend (a+1) W b s) (applyAxes hw parent s rest y))‖ :=
        norm_nodeValues_descend_eq (W := W) (FixedPoint.fractionBits k) hl 0 b _
      rw [hswap, hlens]
      linarith
    · refine (leafChain_cons (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v)) b rest s
        (fun _ => y)).mpr ⟨hchain, ?_⟩
      rw [applyPlan_fullConversion]
      exact good

end Reached

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

variable {a W : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)

/-! ## The child instance of the pinned recursive contract -/

/-- **The pinned contract at a reached child shape.**  `RunAccurateAt hw parent
k` is specialised here to the exact child the conversion reaches: its active
width is the parent's, its prefix divisibility and depth are those of
`descend`, and its volume is one lane of the parent's active field
(`child_count`, `laneCount_le_count`).  The constants are explicit:
`R = 2^(17k)+1`, `T = R^2`, `δ = 1/2^(68k)`. -/
theorem nodeAccurate_of_runAccurateAt {k : ℕ} (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hws : s.w = FixedPoint.componentBits k)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (α : Fin (a+1)) :
    NodeAccurate hw parent (FixedPoint.fractionBits k) (descend (a+1) W α s)
      ((2:ℝ)^(17*k)+1) (((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1)) (1/(2:ℝ)^(68*k)) := by
  intro x M hM hb
  have hl : 0 < s.level := by omega
  have hlev : (descend (a+1) W α s).level = s.level - 1 := rfl
  have hwc : (descend (a+1) W α s).w = FixedPoint.componentBits k := hws
  have hdivc := child_divisible (W := W) s α hl hd
  have hdc : 2^(descend (a+1) W α s).level ≤ k := by
    rw [hlev]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hdepth
  have hvc : count (a+1) (descend (a+1) W α s) ≤ 2^(2*k) := by
    rw [child_count s α hl]
    exact (laneCount_le_count hw hl hd).trans hvol
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hMle : M ≤ (2:ℝ)^(17*k) := by
    have h1 : M + 1 ≤ (2:ℝ)^(17*k)+1 := le_of_mul_le_mul_left hb hR
    linarith
  exact hacc _ hwc hdivc hdc hvc x (hM.trans hMle)

/-! ## Readiness of the conversion at every positive depth -/

/-- **Readiness of the check-width moment conversion at any depth `≥ 2`.**  At
such a shape the conversion's child obligations are `Ready` at the child shapes;
they are supplied by the parent's own recursive contract, invoked at the exact
reached child inputs (same width, inherited divisibility, one-lane volume,
depth `2^(level-1) ≤ k`).  The axis chain transfers the active envelope with
one additive cascade per axis, so the only remaining hypothesis is the explicit
magnitude
`childValues row + (a+1) * 1/2^(68k) ≤ 2^(17k)` of the row that reaches the
children. -/
theorem walshForwardMomentConversion_readyAt_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x) := by
  refine (Reached.walshForwardMomentConversion_readyAt hw parent width x).mpr (fun l => ?_)
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (walshForwardMomentPacketData (a := a) (W := W) s width x l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv l
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  exact htrans.2

/-- The reached-readiness form of the previous theorem: at any depth `≥ 2` every
axis of the conversion is handed a good input of the exact child shape, in the
order the axis chain runs them. -/
theorem momentChildChain_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (l : Fin (walshRepairChecks k)) :
    Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v))
      (List.finRange (a+1)) s
      (fun _ => walshForwardMomentPacketData (a := a) (W := W) s width x l) :=
  ((Reached.walshForwardMomentConversion_readyAt hw parent width x).mp
    (walshForwardMomentConversion_readyAt_of_childEnvelope hw parent hacc hpos hd hdepth
      hvol width x henv)) l

/-! ## The magnitude gap at positive depth, checked -/

/-- The active norm of a row is at most `sqrt n` times a pointwise record
envelope: the `ℓ²` norm of the active field against the `ℓ∞` envelope. -/
theorem norm_atWidth_le {n : ℕ} {v : IdealRow} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin n, ‖v i.val‖ ≤ B) : ‖atWidth n v‖ ≤ Real.sqrt n * B := by
  have hsq : ‖atWidth n v‖^2 = ∑ i : Fin n, ‖v i.val‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [atWidth, WithLp.ofLp_toLp]
  have h3 : ∑ i : Fin n, ‖v i.val‖^2 ≤ n * B^2 := by
    calc ∑ i : Fin n, ‖v i.val‖^2 ≤ ∑ _i : Fin n, B^2 :=
          Finset.sum_le_sum fun i _ => by
            have := hv i
            nlinarith [norm_nonneg (v i.val)]
      _ = n * B^2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ‖atWidth n v‖ ≤ Real.sqrt ((n : ℝ) * B^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (atWidth n v))]
    exact Real.sqrt_le_sqrt (by rw [hsq]; exact_mod_cast h3)
  rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hB] at h4

/-- **The active field of the live moment lane from its per-record headroom.**
Every record of the forward moment row is inside `2^(24k)`, so the child
envelope of the row is at most `sqrt (laneCount) * 2^(24k)`, and with the pinned
volume bound `laneCount ≤ 2^(2k)` this is `2^(25k)`. -/
theorem childValues_le_of_record_bound {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2^(2*k)) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hrec : ∀ n, ‖Grid.meaning (FixedPoint.fractionBits k) s.w
      (walshForwardMomentPacketData (a := a) (W := W) s width x l n)‖ ≤ (2:ℝ)^(24*k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x l) ≤ (2:ℝ)^(25*k) := by
  have hcv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x l)
      = ‖atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (walshForwardMomentPacketData (a := a) (W := W) s width x l))‖ := by
    rw [Reached.childValues]
    unfold nodeValues
    exact atWidth_norm_congr (child_count s (0 : Fin (a+1)) hl) _
  have hmain := norm_atWidth_le (n := laneCount a W s) (v := meaningRow (FixedPoint.fractionBits k)
      (walshForwardMomentPacketData (a := a) (W := W) s width x l))
    (B := (2:ℝ)^(24*k)) (by positivity) (fun i => hrec i.val)
  rw [hcv]
  refine hmain.trans ?_
  have hs : Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ (2:ℝ)^k := by
    have h2 : ((laneCount a W s : ℕ) : ℝ) ≤ ((2:ℝ)^k)^2 := by
      have hsq : ((2:ℝ)^k)^2 = (2:ℝ)^(2*k) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hsq]
      exact_mod_cast hvol
    calc Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ Real.sqrt (((2:ℝ)^k)^2) :=
          Real.sqrt_le_sqrt h2
      _ = (2:ℝ)^k := Real.sqrt_sq (by positivity)
  calc Real.sqrt ((laneCount a W s : ℕ) : ℝ) * (2:ℝ)^(24*k)
      ≤ (2:ℝ)^k * (2:ℝ)^(24*k) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (2:ℝ)^(25*k) := by
        rw [← pow_add]
        congr 1
        ring

/-- **The gap at positive depth.**  The live forward row bound `MomentRowBound`
puts the whole moment lane inside `2^(25k)` in active norm, while the parent
contract accepts active fields inside `2^(17k)`; the difference is a factor
`2^(8k)` that no per-record estimate can remove.  So the child-envelope
hypothesis of `walshForwardMomentConversion_readyAt_of_childEnvelope` is not a
consequence of the forward sweep's own row bound. -/
theorem momentChildEnvelope_of_rowBound {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2^(2*k)) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (budget : ∀ l : Fin (walshRepairChecks k), Reached.MomentRowBound width x l)
    (l : Fin (walshRepairChecks k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x l) ≤ (2:ℝ)^(25*k) :=
  childValues_le_of_record_bound hl hvol width x l
    (fun n => momentPacket_meaning_le width x l (budget l) n)

/-- The gap in bits: at positive check width the per-record envelope bound
`2^(25k)` strictly exceeds the contract envelope `2^(17k)`. -/
theorem envelope_gap {k : ℕ} (hk : 0 < k) :
    (2:ℝ)^(17*k) < (2:ℝ)^(25*k) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.norm_nodeTarget
#print axioms AdaptiveTape.count_descend_eq
#print axioms AdaptiveTape.norm_nodeValues_descend_eq
#print axioms AdaptiveTape.laneCount_le_count
#print axioms AdaptiveTape.sum_count_descend
#print axioms AdaptiveTape.total_child_size
#print axioms AdaptiveTape.total_child_size_le
#print axioms AdaptiveTape.norm_nodeValues_run_le
#print axioms AdaptiveTape.Reached.childValues
#print axioms AdaptiveTape.Reached.chain_transfer_pos
#print axioms AdaptiveTape.nodeAccurate_of_runAccurateAt
#print axioms AdaptiveTape.walshForwardMomentConversion_readyAt_of_childEnvelope
#print axioms AdaptiveTape.momentChildChain_of_childEnvelope
#print axioms AdaptiveTape.norm_atWidth_le
#print axioms AdaptiveTape.childValues_le_of_record_bound
#print axioms AdaptiveTape.momentChildEnvelope_of_rowBound
#print axioms AdaptiveTape.envelope_gap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
