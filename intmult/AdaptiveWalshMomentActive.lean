/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentScaled

/-! # The active norm of the moment lane from the bank's own norm

`AdaptiveWalshMomentDepth` compares two *sufficient worst-case budgets* at
positive depth: the per-record check headroom `2 ^ (24k)` pushed through the
`l¹ → l²` estimate gives `sqrt (laneCount) * 2 ^ (24k) ≤ 2 ^ (25k)`, while the
pinned child envelope accepts `2 ^ (17k)`.  That comparison only says that the
per-record bound is too weak; it does not say that the reachable inputs miss the
child envelope.  This file replaces the pointwise record envelope by the exact
quantity that the endpoint supplies about the source bank — its **active norm** —
and bounds the lane by the weighted column that the moment weights really
produce.

## The direct bound

The moment row is the weighted sum `∑ j, j ^ l • x j` plus the fold's rounding,
so the active norm of the lane is a triangle inequality *over the bank*:

`‖lane‖ ≤ ∑ j, j ^ l * ‖x j‖ + sqrt (laneCount) * (J / 2 ^ (70k))`

(`laneError_of_budget`, `laneNorm_le_bankWeighted`), where `‖x j‖` is the active
norm of the source row `j` (a prefix norm, so it is *not* the `2 ^ (24k)`
per-record envelope) and the last term is the fold's absolute charge accumulated
over the lane.  Writing `S` for the bank envelope and
`column k l = ∑ j, j ^ l` for the weighted column (`momentLaneColumn`), the whole
magnitude hypothesis of the positive-depth conversion becomes the single
inequality

`S * column k l + (2 ^ k) * (J / 2 ^ (70k)) + (a + 1) / 2 ^ (68k) ≤ 2 ^ (17k)`

(`childEnvelope_of_bankNorm`), and with the pinned source envelope `S = 2 ^ (17k)`
the bank norm is *not* an extra hypothesis: `RunAccurateAt` already bounds the
active norm of every source row, and a lane is a prefix of the active field
(`laneBankNorm_le_endpoint`, `norm_atWidth_mono`), giving
`childEnvelope_of_endpointNorm` and the unconditional lane bound
`childValues_le_endpointNorm`:

`‖lane‖ ≤ 2 ^ (17k) * column k l + (2 ^ k) * (J / 2 ^ (70k))`.

Compared with `momentChildEnvelope_of_rowBound` (`2 ^ (25k)`), this is smaller
exactly while `6 * deg ^ 2 * (l + 1) ≤ 8k` (`bankWeighted_le_recordRoute`,
`J = 2 ^ (6 * deg ^ 2)`); beyond that the per-record budget is the sharper
constraint and the two bounds are simply combined by taking the minimum.

## The small scaling

A dyadic normalization moves `log₂ column` bits off the lane and costs `d` bits
of amplified accuracy in compensation, so the direct bound turns the earlier
"one-for-one" trade into a two-sided interval:

* **sufficient** (`smallScale_headroom`): a scale of `d` bits closes the
  `2 ^ (17k)` guard and keeps the pinned target as soon as
  `6 * deg ^ 2 * (l + 1) + 1 ≤ d` (`two_mul_momentLaneColumn_le_two_pow`,
  `bankScale_sufficient`) and `d + 6 * deg ^ 2 ≤ 3k`
  (`target_of_accuracy_cap`);
* **necessary** (`scale_forces_column`, `column_lower`,
  `accuracy_caps_exponent_exact`): the guard forces `column k l ≤ 2 ^ d`, hence
  `(6 * deg ^ 2 - 1) * (l + 1) ≤ d`, while the amplified fold charge must stay
  inside the target, which forces `d + 6 * deg ^ 2 ≤ 3k`; the two together are
  `no_scale_of_largeDegree`.

So the criterion is `6 * deg ^ 2 * (l + 1) ≲ d ≲ 3k - 6 * deg ^ 2`, two-sided and
matching up to lower-order terms.  In particular a *small* scaling, far inside
the `3k`-bit accuracy budget, closes the guard for every moment degree with
`l ≲ k / (6 * deg ^ 2)`, and no scaling does so for the top degrees.  Two
honest caveats.  First, the accuracy cap here is the one imposed by *this row's*
fold charge alone (the downstream chain adds its own, so the true cap is
tighter, cf. `AdaptiveWalshMomentScaled.chain_caps_exponent`), which makes the
necessity statement conservative in the right direction.  Second, the
obstruction is a statement about this *sufficient budget*: it says that the
bank-norm criterion cannot be met for large `l` at any admissible scale, not that
every reachable bank misses the guard — a bank whose high moments are tiny in the
`l¹` row sense is invisible to the column estimate, and excluding or exhibiting
that case is the remaining open problem.  Since `deg = walshShiftDegree k` is
polylogarithmic in `k`, the weight logarithm `6 * deg ^ 2 * (l + 1)` is `o(k)`
precisely while `l = o(k / (log log k) ^ 4)`.  No endpoint, arena ledger,
supplied bank or child contract is touched.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket
open private fromRecord from AdaptiveWalshMomentPacket
open private record_roundtrip from AdaptiveWalshMomentPacket
open private momentRow from AdaptiveWalshMomentSweep

variable {a W : ℕ}

/-! ## The weighted column of the shift bank -/

/-- The weighted column `∑ j, j ^ l` of the shift bank: the multiplier that the
moment weights put in front of one source row norm. -/
noncomputable def momentLaneColumn (k l : ℕ) : ℝ :=
  ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l

/-- The column as a range sum. -/
theorem momentLaneColumn_eq_range (k l : ℕ) :
    momentLaneColumn k l = ∑ j ∈ Finset.range (walshShiftCount k), (j : ℝ) ^ l := by
  unfold momentLaneColumn
  exact Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) ^ l) _

/-- The column is dominated by `(max j) ^ (l + 1)`, exactly as in
`AdaptiveWalshMomentScale`. -/
theorem momentLaneColumn_le_pow (k l : ℕ) :
    momentLaneColumn k l ≤ (walshShiftCount k : ℝ) ^ (l + 1) :=
  momentColumn_le_pow

/-- The shift bank has at least two rows, so the column is at least `1`. -/
theorem one_le_momentLaneColumn (k l : ℕ) : 1 ≤ momentLaneColumn k l := by
  have hJ : 2 ≤ walshShiftCount k := by
    rw [shiftCount_eq_two_pow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (6 * walshShiftDegree k ^ 2) :=
          Nat.pow_le_pow_right (by decide) (by
            have := two_le_shiftDegree k
            nlinarith)
  have hmem : (⟨1, by omega⟩ : Fin (walshShiftCount k)) ∈ Finset.univ := Finset.mem_univ _
  have hterm : (1 : ℝ) ≤ ((⟨1, by omega⟩ : Fin (walshShiftCount k)).val : ℝ) ^ l := by
    norm_num
  exact hterm.trans (Finset.single_le_sum (f := fun j : Fin (walshShiftCount k) =>
    (j.val : ℝ) ^ l) (fun i _ => by positivity) hmem)

/-- The weighted column in powers of the shift count. -/
theorem momentLaneColumn_le_two_pow (k l : ℕ) :
    momentLaneColumn k l ≤ (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1)) := by
  refine (momentLaneColumn_le_pow k l).trans_eq ?_
  rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

/-! ## Linear combinations of ideal rows -/

/-- `atWidth` is additive. -/
theorem atWidth_add {m : ℕ} (f g : IdealRow) :
    atWidth m (fun n => f n + g n) = atWidth m f + atWidth m g := rfl

/-- `atWidth` is `ℂ`-linear over a finite weighted sum. -/
theorem atWidth_weightedSum {m : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → IdealRow) :
    atWidth m (fun n => ∑ i, c i * f i n) = ∑ i, c i • atWidth m (f i) := by
  have hsum : (fun j : Fin m => ∑ i, c i * f i j.val)
      = ∑ i, (fun j : Fin m => c i * f i j.val) := by
    funext j
    simp
  show WithLp.toLp 2 (fun j : Fin m => ∑ i, c i * f i j.val)
      = ∑ i, c i • WithLp.toLp 2 (fun j : Fin m => f i j.val)
  rw [hsum, WithLp.toLp_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← WithLp.toLp_smul]
    rfl

/-- **The weighted ideal lane.**  The active norm of `∑ j, j ^ l • x j` is at
most the weighted sum of the source row norms, with the weights `j ^ l` of the
moment column — no `ℓ¹` record envelope and no `sqrt` factor. -/
theorem norm_atWidth_weightedSum_le {k m : ℕ} (f : Fin (walshShiftCount k) → IdealRow) (l : ℕ)
    (S : ℝ) (hS : ∀ j, ‖atWidth m (f j)‖ ≤ S) :
    ‖atWidth m (fun n => ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ l * f j n)‖
      ≤ momentLaneColumn k l * S := by
  rw [atWidth_weightedSum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin (walshShiftCount k),
      ‖(j.val : ℂ) ^ l • atWidth m (f j)‖ = (j.val : ℝ) ^ l * ‖atWidth m (f j)‖ := by
    intro j
    rw [norm_smul, norm_pow, Complex.norm_natCast]
  calc ∑ j : Fin (walshShiftCount k), ‖(j.val : ℂ) ^ l • atWidth m (f j)‖
      = ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l * ‖atWidth m (f j)‖ :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ ≤ ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l * S :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hS j) (by positivity)
    _ = momentLaneColumn k l * S := by
        rw [← Finset.sum_mul]
        rfl

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.IntegerMultiplication.Code
open private asRecord from AdaptiveWalshMomentPacket
open private fromRecord from AdaptiveWalshMomentPacket
open private record_roundtrip from AdaptiveWalshMomentPacket
open private momentRow from AdaptiveWalshMomentSweep

variable {a W : ℕ}

/-- The moment lane extent of the packet is exactly the active field of one
child: the two definitions differ only in their namespace. -/
theorem momentLaneLength_eq_laneCount (a W : ℕ) (s : Shape) :
    walshMomentLaneLength a W s = laneCount a W s := rfl

/-! ## The emitted lane against the ideal weighted lane -/

/-- **The actual emitted records, read against the weighted ideal.**  The live
forward sweep's committed error (`walshForwardMomentRow_accuracy`) applies
record by record on the packet's own lane: at every stored ordinal the emitted
record differs from `∑ j, j ^ l • x j` by at most the fold's absolute charge
`J / 2 ^ (70k)`. -/
theorem laneError_of_budget {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ∀ n : ℕ, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)) :
    ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardMomentPacketData (a := a) (W := W) s width x l n) -
        ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          FixedPoint.value k (asRecord width (x j n))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro n hn
  set z : FixedPoint.Record k :=
    momentRow (fun j => walshMomentWeight (tally l.val, walshPackedRowTag k j))
      (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
      (fun _ => 0) ⟨n, hn⟩ with hz
  have hdata : walshForwardMomentPacketData (a := a) (W := W) s width x l n
      = fromRecord width z := by
    simp only [walshForwardMomentPacketData, dite_eq_left hn]
    rw [hz]
  have hval : Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardMomentPacketData (a := a) (W := W) s width x l n)
      = FixedPoint.value k z := by
    rw [hdata, ← value_asRecord width (fromRecord width z), record_roundtrip]
  rw [hval]
  exact walshForwardMomentRow_accuracy
    (x := fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val)) l
    (fun c => by simpa only using budget c.val) ⟨n, hn⟩

/-! ## The active norm of the lane from the bank norm -/

/-- **The direct active-norm bound on the emitted lane.**  The lane factor and
the weighted column are the only things that multiply the bank norms: the
`ℓ¹ → ℓ²` record estimate `sqrt (laneCount) * 2 ^ (24k)` is replaced by
`∑ j, j ^ l * ‖x j‖ + sqrt (laneCount) * (J / 2 ^ (70k))`, where `‖x j‖` is the
active norm of the `j`-th source row, so the whole bank enters through `S` only
once instead of `J` times. -/
theorem laneNorm_le_bankWeighted {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (herr : ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardMomentPacketData (a := a) (W := W) s width x l n) -
        ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          FixedPoint.value k (asRecord width (x j n))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardMomentPacketData (a := a) (W := W) s width x l)
      ≤ momentLaneColumn k l.val * S +
        Real.sqrt (walshMomentLaneLength a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  have hcv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x l)
      = ‖atWidth (walshMomentLaneLength a W s)
          (meaningRow (FixedPoint.fractionBits k)
            (walshForwardMomentPacketData (a := a) (W := W) s width x l))‖ := by
    rw [Reached.childValues]
    unfold nodeValues
    rw [momentLaneLength_eq_laneCount]
    exact atWidth_norm_congr (child_count s (0 : Fin (a+1)) hl) _
  set I : IdealRow := fun n => ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
    FixedPoint.value k (asRecord width (x j n)) with hI
  have hsplit : atWidth (walshMomentLaneLength a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (walshForwardMomentPacketData (a := a) (W := W) s width x l))
      = atWidth (walshMomentLaneLength a W s) I +
        atWidth (walshMomentLaneLength a W s)
          (fun n => meaningRow (FixedPoint.fractionBits k)
            (walshForwardMomentPacketData (a := a) (W := W) s width x l) n - I n) := by
    rw [← atWidth_add]
    congr 1
    funext n
    ring
  have h1 : ‖atWidth (walshMomentLaneLength a W s) I‖ ≤ momentLaneColumn k l.val * S :=
    norm_atWidth_weightedSum_le (k := k) (m := walshMomentLaneLength a W s)
      (f := fun j : Fin (walshShiftCount k) =>
        fun n => FixedPoint.value k (asRecord width (x j n))) l.val S hS
  have h2 : ‖atWidth (walshMomentLaneLength a W s)
      (fun n => meaningRow (FixedPoint.fractionBits k)
        (walshForwardMomentPacketData (a := a) (W := W) s width x l) n - I n)‖
      ≤ Real.sqrt (walshMomentLaneLength a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
    refine norm_atWidth_le (B := (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      (by positivity) (fun i => ?_)
    exact herr i.val i.isLt
  rw [hcv, hsplit]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2])

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

variable {a W : ℕ}

/-- The `ℓ²` norm of an active row grows with the active width. -/
theorem norm_sq_atWidth_range (n : ℕ) (v : IdealRow) :
    ‖atWidth n v‖ ^ 2 = ∑ i ∈ Finset.range n, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ‖v i‖ ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by rw [atWidth, WithLp.ofLp_toLp]

/-- **Restricting a row to a prefix cannot increase its active norm.** -/
theorem norm_atWidth_mono {n m : ℕ} (hn : n ≤ m) (v : IdealRow) :
    ‖atWidth n v‖ ≤ ‖atWidth m v‖ := by
  have h2 : ‖atWidth n v‖ ^ 2 ≤ ‖atWidth m v‖ ^ 2 := by
    rw [norm_sq_atWidth_range, norm_sq_atWidth_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ => by positivity)
  nlinarith only [norm_nonneg (atWidth n v), norm_nonneg (atWidth m v), h2]

/-- **The pinned endpoint envelope, read as a bank norm.**  `RunAccurateAt`
bounds the active norm of every source row by `2 ^ (17k)`; the moment lane is a
prefix of that active field, so every source row's lane norm is inside the same
envelope.  This is the exact form of the endpoint hypothesis that the direct
bound consumes: one number per row, not one number per record. -/
theorem laneBankNorm_le_endpoint {k : ℕ} {s : Shape} (hw : 0 < W) (hl : 0 < s.level)
    (hd : W ^ s.level ∣ s.pref) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ (2 : ℝ) ^ (17 * k) := by
  intro j
  have hpoint : (fun c => FixedPoint.value k (asRecord width (x j c)))
      = meaningRow (FixedPoint.fractionBits k) (x j) := by
    funext c
    exact value_asRecord width (x j c)
  calc ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖
      = ‖atWidth (laneCount a W s)
          (fun c => FixedPoint.value k (asRecord width (x j c)))‖ := by
        rw [momentLaneLength_eq_laneCount]
    _ ≤ ‖atWidth (count (a+1) s)
          (fun c => FixedPoint.value k (asRecord width (x j c)))‖ :=
        norm_atWidth_mono (laneCount_le_count hw hl hd) _
    _ = ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ := by
        rw [hpoint]
        rfl
    _ ≤ (2 : ℝ) ^ (17 * k) := hsrc j

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

variable {a W : ℕ}

/-- **The magnitude hypothesis of the positive-depth conversion, from the bank
norm.**  Substituting the direct lane bound into the child envelope: the whole
charge is `S * column k l` (the bank norm times the weighted column) plus the
lane's `sqrt`-accumulated fold error plus the axis cascade. -/
theorem childEnvelope_of_bankNorm {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (budget : Reached.MomentRowBound width x l)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (hcrit : S * momentLaneColumn k l.val +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hrho : (0 : ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by positivity
  have hlane := laneNorm_le_bankWeighted hl width x l S hS
    (laneError_of_budget (a := a) (W := W) width x l budget)
  have hsqrt : Real.sqrt (walshMomentLaneLength a W s) ≤ (2 : ℝ) ^ k := by
    rw [momentLaneLength_eq_laneCount]
    have h2 : ((laneCount a W s : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have hsq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hsq]
      exact_mod_cast hvol
    calc Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ k) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
  have hstep : Real.sqrt (walshMomentLaneLength a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      ≤ (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :=
    mul_le_mul_of_nonneg_right hsqrt hrho
  linarith only [hlane, hstep, hcrit]

/-- **The child envelope from the pinned endpoint envelope.**  The bank norm is
not a new hypothesis: the recursive contract already bounds every source row's
active norm by `2 ^ (17k)` (`laneBankNorm_le_endpoint`).  So the only remaining
charge at positive depth is the explicit inequality
`2 ^ (17k) * column k l + (2 ^ k) * (J / 2 ^ (70k)) + (a+1) / 2 ^ (68k) ≤ 2 ^ (17k)`
on the weighted column and the fold's charge. -/
theorem childEnvelope_of_endpointNorm {k : ℕ} {s : Shape} (hw : 0 < W) (hl : 0 < s.level)
    (hd : W ^ s.level ∣ s.pref) (hvol : laneCount a W s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hcrit : (2 : ℝ) ^ (17 * k) * momentLaneColumn k l.val +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardMomentPacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) :=
  childEnvelope_of_bankNorm hl hvol width x l ((2 : ℝ) ^ (17 * k)) budget
    (laneBankNorm_le_endpoint hw hl hd width x hsrc) hcrit

/-- The lane factor: `sqrt` of the active lane count is at most `2 ^ k`. -/
theorem sqrt_momentLane_le {k : ℕ} {s : Shape} (hvol : laneCount a W s ≤ 2 ^ (2 * k)) :
    Real.sqrt (walshMomentLaneLength a W s) ≤ (2 : ℝ) ^ k := by
  rw [momentLaneLength_eq_laneCount]
  have h2 : ((laneCount a W s : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    have hsq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hsq]
    exact_mod_cast hvol
  calc Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ k) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)

/-- **The lane bound from the pinned endpoint envelope, with no pointwise
record estimate.**  This is the direct replacement of
`momentChildEnvelope_of_rowBound`: the same `RunAccurateAt` source envelope and
the same per-record budget, but the lane is estimated through the bank norms and
the weighted column, so the emitted lane is inside
`2 ^ (17k) * column k l + (2 ^ k) * (J / 2 ^ (70k))`. -/
theorem childValues_le_endpointNorm {k : ℕ} {s : Shape} (hw : 0 < W) (hl : 0 < s.level)
    (hd : W ^ s.level ∣ s.pref) (hvol : laneCount a W s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : Reached.MomentRowBound width x l)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardMomentPacketData (a := a) (W := W) s width x l)
      ≤ (2 : ℝ) ^ (17 * k) * momentLaneColumn k l.val +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  have hrho : (0 : ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by positivity
  have hlane := laneNorm_le_bankWeighted hl width x l ((2 : ℝ) ^ (17 * k))
    (laneBankNorm_le_endpoint hw hl hd width x hsrc)
    (laneError_of_budget (a := a) (W := W) width x l budget)
  have hstep := mul_le_mul_of_nonneg_right (sqrt_momentLane_le (W := W) hvol) hrho
  linarith only [hlane, hstep]

/-- **The direct bound beats the record route below `8k` bits of weight.**  Where
the weighted column stays inside `2 ^ (8k)`, the bank-norm bound is strictly
better than the `2 ^ (25k)` of `momentChildEnvelope_of_rowBound`; beyond it the
per-record budget is the sharper constraint, and both routes are available at
once (take the minimum). -/
theorem bankWeighted_le_recordRoute {k l : ℕ}
    (h : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤ 8 * k) :
    (2 : ℝ) ^ (17 * k) * momentLaneColumn k l ≤ (2 : ℝ) ^ (25 * k) := by
  have h1 := momentLaneColumn_le_two_pow k l
  have h2 : (2 : ℝ) ^ (17 * k) *
        (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1)) ≤ (2 : ℝ) ^ (25 * k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

/-- **Readiness at positive depth from the bank norm.**  This is
`walshForwardMomentConversion_readyAt_of_childEnvelope` with its magnitude
hypothesis supplied by the direct lane bound instead of the per-record
headroom: the bank enters once, through `S` and the weighted column. -/
theorem readyAt_of_bankNorm {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W ^ s.level ∣ s.pref) (hdepth : 2 ^ s.level ≤ k)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (S : ℝ)
    (budget : ∀ l : Fin (walshRepairChecks k), Reached.MomentRowBound width x l)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (hcrit : ∀ l : Fin (walshRepairChecks k), S * momentLaneColumn k l.val +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardMomentPacketData (a := a) (W := W) s width x) := by
  have hl : 0 < s.level := by omega
  refine walshForwardMomentConversion_readyAt_of_childEnvelope hw parent hacc hpos hd hdepth
    hvol width x (fun l => ?_)
  exact childEnvelope_of_bankNorm hl ((laneCount_le_count hw hl hd).trans hvol) width x l S
    (budget l) hS (hcrit l)

end AdaptiveTape

namespace AdaptiveTape

/-! ## The weighted column, quantified -/

/-- The elementary division cancellation used by the exchange-rate estimates. -/
theorem mul_div_pow_cancel (x b : ℝ) (f : ℕ) :
    x * (b * (1 / (2 : ℝ) ^ f)) * (2 : ℝ) ^ f = x * b := by
  have h : b * (1 / (2 : ℝ) ^ f) * (2 : ℝ) ^ f = b := by
    rw [mul_one_div, div_mul_cancel₀ b (by positivity)]
  calc x * (b * (1 / (2 : ℝ) ^ f)) * (2 : ℝ) ^ f
      = x * (b * (1 / (2 : ℝ) ^ f) * (2 : ℝ) ^ f) := by rw [mul_assoc]
    _ = x * b := by rw [h]

/-- A lower bound on the weighted column: all but the first half of the shift
indices contribute at least the half-index power. -/
theorem div_two_pow_le_sum_range (J l : ℕ) :
    ((J / 2 : ℕ) : ℝ) ^ l * ((J / 2 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range J, (j : ℝ) ^ l := by
  set K := J / 2 with hK
  have hKJ : K ≤ J := Nat.div_le_self J 2
  have hKK : K ≤ J - K := by
    have h2 : K * 2 ≤ J := by
      rw [hK]
      exact Nat.div_mul_le_self J 2
    omega
  have hsplit : ∑ j ∈ Finset.range J, (j : ℝ) ^ l
      = ∑ j ∈ Finset.range (J - K), (j : ℝ) ^ l +
        ∑ j ∈ Finset.range K, ((J - K + j : ℕ) : ℝ) ^ l := by
    conv_lhs => rw [show J = (J - K) + K from (Nat.sub_add_cancel hKJ).symm]
    rw [Finset.sum_range_add]
  have htail : (K : ℝ) ^ l * (K : ℝ)
      ≤ ∑ j ∈ Finset.range K, ((J - K + j : ℕ) : ℝ) ^ l := by
    have hb : ∀ j ∈ Finset.range K, (K : ℝ) ^ l ≤ ((J - K + j : ℕ) : ℝ) ^ l := by
      intro j hj
      have hle : K ≤ J - K + j := by omega
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) l
    calc (K : ℝ) ^ l * (K : ℝ) = ∑ _j ∈ Finset.range K, (K : ℝ) ^ l := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.range K, ((J - K + j : ℕ) : ℝ) ^ l := Finset.sum_le_sum hb
  rw [hsplit]
  exact htail.trans (le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => by positivity))

/-- Halving the dyadic shift bank costs exactly one bit of its exponent. -/
theorem shiftCount_div_two (k : ℕ) :
    walshShiftCount k / 2 = 2 ^ (6 * walshShiftDegree k ^ 2 - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, 6 * walshShiftDegree k ^ 2 = m + 1 :=
    ⟨6 * walshShiftDegree k ^ 2 - 1, by
      have h2 : 2 ≤ walshShiftDegree k := two_le_shiftDegree k
      have h3 : 1 ≤ walshShiftDegree k ^ 2 := by nlinarith only [h2]
      omega⟩
  rw [shiftCount_eq_two_pow, hm, show m + 1 - 1 = m from by omega, pow_succ,
    Nat.mul_div_cancel _ (by norm_num)]

/-- **The weighted column is at least `2 ^ ((6 deg ^ 2 - 1) (l + 1))`.**  Half of
the shift indices contribute at least their own power, which pins the column to
within a factor `l + 1` of its trivial upper bound. -/
theorem column_lower (k l : ℕ) :
    (2 : ℝ) ^ ((6 * walshShiftDegree k ^ 2 - 1) * (l + 1)) ≤ momentLaneColumn k l := by
  rw [momentLaneColumn_eq_range]
  have h := div_two_pow_le_sum_range (walshShiftCount k) l
  rw [shiftCount_div_two] at h
  have hcast : ((2 ^ (6 * walshShiftDegree k ^ 2 - 1) : ℕ) : ℝ)
      = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast] at h
  have heq : ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 - 1)) ^ l *
        (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 - 1)
      = ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 - 1)) ^ (l + 1) :=
    (pow_succ ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 - 1)) l).symm
  rw [heq] at h
  rw [← pow_mul] at h
  exact h

/-! ## The two sides of the small scaling -/

/-- **The sufficient side of the small scaling.**  A weighted column inside
`2 ^ d` (with one bit to spare) leaves the emitted lane inside `2 ^ (17k - 1)` at
the source scale, and the residual — the fold's charge through the lane plus the
axis cascade — fits the other half. -/
theorem bankScale_sufficient {k d : ℕ} {S c R : ℝ} (hk : 1 ≤ k)
    (hS : S ≤ (2 : ℝ) ^ (17 * k)) (hS0 : 0 ≤ S)
    (hsmall : c * 2 ≤ (2 : ℝ) ^ d)
    (hR : R ≤ (2 : ℝ) ^ (16 * k)) :
    S * c / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k) := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hsplit : (2 : ℝ) ^ (17 * k) = (2 : ℝ) ^ (17 * k - 1) * 2 := by
    conv_lhs => rw [show 17 * k = (17 * k - 1) + 1 from by omega]
    rw [pow_succ]
  have hc' : c / (2 : ℝ) ^ d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]
    linarith only [hsmall]
  have h1 : S * c / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (17 * k - 1) := by
    rw [mul_div_assoc]
    have h2 : S * (c / (2 : ℝ) ^ d) ≤ S * (1 / 2) :=
      mul_le_mul_of_nonneg_left hc' hS0
    have h3 : S * (1 / 2) ≤ (2 : ℝ) ^ (17 * k - 1) := by
      have h4 : S * (1 / 2) ≤ (2 : ℝ) ^ (17 * k) * (1 / 2) :=
        mul_le_mul_of_nonneg_right hS (by norm_num)
      have h5 : (2 : ℝ) ^ (17 * k) * (1 / 2) = (2 : ℝ) ^ (17 * k - 1) := by
        rw [hsplit]
        ring
      linarith only [h4, h5.le, h5.ge]
    exact h2.trans h3
  have hRle : R ≤ (2 : ℝ) ^ (17 * k - 1) :=
    hR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsum : (2 : ℝ) ^ (17 * k - 1) + (2 : ℝ) ^ (17 * k - 1) = (2 : ℝ) ^ (17 * k) := by
    rw [hsplit]
    ring
  linarith only [h1, hRle, hsum]

/-- The small column bound in terms of the weighted column itself. -/
theorem two_mul_momentLaneColumn_le_two_pow {k l d : ℕ}
    (h : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ d) :
    momentLaneColumn k l * 2 ≤ (2 : ℝ) ^ d := by
  have h1 : momentLaneColumn k l ≤ (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1)) :=
    momentLaneColumn_le_two_pow k l
  have h2 : (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1)) * 2 ≤ (2 : ℝ) ^ d := by
    have heq : (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1)) * 2
        = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2 * (l + 1) + 1) :=
      (pow_succ (2 : ℝ) (6 * walshShiftDegree k ^ 2 * (l + 1))).symm
    rw [heq]
    exact pow_le_pow_right₀ (by norm_num) h
  exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans h2

/-- **The accuracy side, exactly as far as this row's charge goes.**  The
compensated row multiplies the fold's absolute charge by `2 ^ d`; the pinned
target is `1 / 2 ^ (67k)` and the fold's charge is `J / 2 ^ (70k)`, so *this*
charge fits exactly while `d + 6 deg ^ 2 ≤ 3k` — sharper than the `d ≤ 3k` that
only uses `J ≥ 1`.  The downstream chain contributes its own nodes' charges
(`AdaptiveWalshMomentScaled.chain_caps_exponent`), which only tighten the cap, so
the estimate here is conservative for the necessity direction. -/
theorem target_of_accuracy_cap {d k : ℕ} (h : d + 6 * walshShiftDegree k ^ 2 ≤ 3 * k) :
    (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      ≤ walshPinnedTarget k := by
  have hJ : (walshShiftCount k : ℝ) = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  unfold walshPinnedTarget
  rw [hJ]
  have h1 : (2 : ℝ) ^ d * (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2)
      ≤ (2 : ℝ) ^ (3 * k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h
  have h2 : (2 : ℝ) ^ d * ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) *
        (1 / (2 : ℝ) ^ (70 * k)))
      = ((2 : ℝ) ^ d * (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2)) *
        (1 / (2 : ℝ) ^ (70 * k)) := by ring
  rw [h2]
  have h3 : (2 : ℝ) ^ (3 * k) * (1 / (2 : ℝ) ^ (70 * k))
      = 1 / (2 : ℝ) ^ (67 * k) := by
    field_simp
    rw [← pow_add]
    congr 1
    omega
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h3

/-- The accuracy cap in the direction the obstruction needs. -/
theorem accuracy_caps_exponent_exact {d k : ℕ}
    (h : (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      ≤ walshPinnedTarget k) :
    d + 6 * walshShiftDegree k ^ 2 ≤ 3 * k := by
  have hJ : (walshShiftCount k : ℝ) = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  unfold walshPinnedTarget at h
  rw [hJ] at h
  have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (70 * k))
  have hl := mul_div_pow_cancel ((2 : ℝ) ^ d) ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2)) (70 * k)
  have hr : 1 / (2 : ℝ) ^ (67 * k) * (2 : ℝ) ^ (70 * k) = (2 : ℝ) ^ (3 * k) := by
    have hs : (1 : ℝ) / (2 : ℝ) ^ (67 * k) * (2 : ℝ) ^ (70 * k)
        = (2 : ℝ) ^ (70 * k) / (2 : ℝ) ^ (67 * k) := by
      rw [div_mul_eq_mul_div, one_mul]
    rw [hs]
    rw [div_eq_iff (by positivity : ((2 : ℝ) ^ (67 * k)) ≠ 0), ← pow_add]
    congr 1
    omega
  rw [hl] at hmul
  rw [hr, ← pow_add] at hmul
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hmul

/-- **The concrete small-scaling headroom criterion.**  A scaling of `d` bits
closes the `2 ^ (17k)` guard *and* keeps the pinned final target as soon as

`6 * deg ^ 2 * (l + 1) + 1 ≤ d` (headroom)  and  `d + 6 * deg ^ 2 ≤ 3k` (accuracy),

where `walshShiftCount k = 2 ^ (6 * deg ^ 2)`.  Both are bounds on the weight
logarithm, so a scaling well inside `3k` bits suffices on the bottom moment
degrees. -/
theorem smallScale_headroom {k l d : ℕ} {S R : ℝ} (hk : 1 ≤ k)
    (hS : S ≤ (2 : ℝ) ^ (17 * k)) (hS0 : 0 ≤ S) (hR : R ≤ (2 : ℝ) ^ (16 * k))
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ d)
    (hcap : d + 6 * walshShiftDegree k ^ 2 ≤ 3 * k) :
    S * momentLaneColumn k l / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k) ∧
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
        ≤ walshPinnedTarget k :=
  ⟨bankScale_sufficient hk hS hS0
    (two_mul_momentLaneColumn_le_two_pow hsmall) hR,
   target_of_accuracy_cap hcap⟩

/-- **Every moment degree has an admissible scale once the criterion holds.**  If
`6 * deg ^ 2 * walshRepairChecks k + 1 + 6 * deg ^ 2 ≤ 3k` — an arithmetic
obligation on the width alone, since `walshRepairChecks k ≤ 2 ^ (6 * deg ^ 2)` —
then the explicit scale `d = 6 * deg ^ 2 * (l + 1) + 1` works for *every* moment
degree `l`: it closes the guard and keeps the pinned target.  (Whether that
criterion holds is a separate arithmetic question; at the pinned small widths it
fails, because `2 ^ (17k)` leaves no room above the source scale, and the above
inequality needs `k` large compared with `6 * deg ^ 2 * walshRepairChecks k`.) -/
theorem exists_scale_of_criterion {k : ℕ} (hk : 1 ≤ k) {S R : ℝ}
    (hS : S ≤ (2 : ℝ) ^ (17 * k)) (hS0 : 0 ≤ S) (hR : R ≤ (2 : ℝ) ^ (16 * k))
    (h : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ 3 * k)
    (l : Fin (walshRepairChecks k)) :
    ∃ d : ℕ, S * momentLaneColumn k l.val / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k) ∧
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
        ≤ walshPinnedTarget k := by
  refine ⟨6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1, ?_⟩
  have hcap : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 +
      6 * walshShiftDegree k ^ 2 ≤ 3 * k := by
    have h1 : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
      Nat.mul_le_mul_left _ l.isLt
    omega
  exact smallScale_headroom hk hS hS0 hR le_rfl hcap

/-- **The necessary side.**  Meeting the `2 ^ (17k)` guard at scale `d` forces the
weighted column inside `2 ^ d`: the bank already sits at the envelope, so every
bit of the lane above `2 ^ (17k)` has to come out of the column. -/
theorem scale_forces_column {k d : ℕ} {S c R : ℝ} (hS : 0 < S)
    (hSle : (2 : ℝ) ^ (17 * k) ≤ S) (hR : 0 ≤ R)
    (h : S * c / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k)) :
    c ≤ (2 : ℝ) ^ d := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h1 : S * c / (2 : ℝ) ^ d ≤ S := by
    have h2 : S * c / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (17 * k) := by linarith only [h, hR]
    exact h2.trans hSle
  rw [div_le_iff₀ hd] at h1
  have h3 : c * S ≤ (2 : ℝ) ^ d * S := by
    rw [mul_comm c S, mul_comm ((2 : ℝ) ^ d) S]
    exact h1
  exact le_of_mul_le_mul_right h3 hS

/-- **The exact obstruction for the direct bound.**  Suppose a scale `d` both
meets the guard (`hscale`) and keeps the pinned target (`hacc`).  The weighted
column is then squeezed between its exact lower bound
`2 ^ ((6 deg ^ 2 - 1) (l + 1))` and `2 ^ d`, while the accuracy cap bounds `d` by
`3k - 6 deg ^ 2`, so the moment degree must satisfy

`(6 * deg ^ 2 - 1) * (l + 1) + 6 * deg ^ 2 ≤ 3k`.

Together with `smallScale_headroom` this brackets the admissible degrees to
within lower-order terms: for the top moment degrees no scale, small or large,
satisfies the bank-norm criterion together with the pinned target.  The
statement is about this *sufficient budget*, not about the reachable banks: a
bank whose high moments are small in the `l¹` row sense satisfies the guard
without meeting the column estimate. -/
theorem no_scale_of_largeDegree {k l d : ℕ} {S R : ℝ} (hS : 0 < S)
    (hSle : (2 : ℝ) ^ (17 * k) ≤ S) (hR : 0 ≤ R)
    (hscale : S * momentLaneColumn k l / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k))
    (hacc : (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      ≤ walshPinnedTarget k) :
    (6 * walshShiftDegree k ^ 2 - 1) * (l + 1) + 6 * walshShiftDegree k ^ 2 ≤ 3 * k := by
  have hcol : momentLaneColumn k l ≤ (2 : ℝ) ^ d :=
    scale_forces_column hS hSle hR hscale
  have hd : (2 : ℝ) ^ ((6 * walshShiftDegree k ^ 2 - 1) * (l + 1)) ≤ (2 : ℝ) ^ d :=
    (column_lower k l).trans hcol
  have hdge : (6 * walshShiftDegree k ^ 2 - 1) * (l + 1) ≤ d :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hd
  have hcap := accuracy_caps_exponent_exact hacc
  omega

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.momentLaneColumn
#print axioms AdaptiveTape.momentLaneColumn_eq_range
#print axioms AdaptiveTape.momentLaneColumn_le_pow
#print axioms AdaptiveTape.one_le_momentLaneColumn
#print axioms AdaptiveTape.momentLaneColumn_le_two_pow
#print axioms AdaptiveTape.atWidth_add
#print axioms AdaptiveTape.atWidth_weightedSum
#print axioms AdaptiveTape.norm_atWidth_weightedSum_le
#print axioms AdaptiveTape.momentLaneLength_eq_laneCount
#print axioms AdaptiveTape.laneError_of_budget
#print axioms AdaptiveTape.laneNorm_le_bankWeighted
#print axioms AdaptiveTape.norm_sq_atWidth_range
#print axioms AdaptiveTape.norm_atWidth_mono
#print axioms AdaptiveTape.laneBankNorm_le_endpoint
#print axioms AdaptiveTape.childEnvelope_of_bankNorm
#print axioms AdaptiveTape.childEnvelope_of_endpointNorm
#print axioms AdaptiveTape.sqrt_momentLane_le
#print axioms AdaptiveTape.childValues_le_endpointNorm
#print axioms AdaptiveTape.bankWeighted_le_recordRoute
#print axioms AdaptiveTape.readyAt_of_bankNorm
#print axioms AdaptiveTape.mul_div_pow_cancel
#print axioms AdaptiveTape.div_two_pow_le_sum_range
#print axioms AdaptiveTape.shiftCount_div_two
#print axioms AdaptiveTape.column_lower
#print axioms AdaptiveTape.bankScale_sufficient
#print axioms AdaptiveTape.two_mul_momentLaneColumn_le_two_pow
#print axioms AdaptiveTape.target_of_accuracy_cap
#print axioms AdaptiveTape.accuracy_caps_exponent_exact
#print axioms AdaptiveTape.smallScale_headroom
#print axioms AdaptiveTape.scale_forces_column
#print axioms AdaptiveTape.exists_scale_of_criterion
#print axioms AdaptiveTape.no_scale_of_largeDegree
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
