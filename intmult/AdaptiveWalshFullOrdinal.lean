/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAxisOrdinal
import AdaptiveWalshMomentConversion

/-!
# The full axis chain is the pinned spectral conversion

`AdaptiveWalshAxisOrdinal` proved that the lane's ideal axis chain
(`AdaptiveWalshScaledForwardError.idealChain`) over an arbitrary axis list is the
ordered product of the per-axis coefficients in the parent's address space
(`idealChain_axis_matrix`), but it left the coefficient of the *full* axis list
symbolic.  This file identifies it with the pinned spectral matrix.

## What is proved

* `walshAxisCoeff_eq_childEval`: the per-axis coefficient is the `(0,·,0,·)`
  entry of the pinned child plan `KernelPass.Plan.eval h (.child b)`.
* `walshAxisChain_eq_oneRow`: the whole chain over any axis list is the single
  row of the pinned full conversion `KernelPass.fullConversion axes`, i.e.
  `oneRow ((fullConversion axes).eval h)`.  This is an induction on the axis
  list: the chain's intermediate sum *is* the matrix product, and
  `KernelPass.oneRow_mul` says the single row of a product is the product of the
  single rows.
* `walshAxisChain_finRange`: over **all** axes the chain is the pinned frequency
  matrix `walshMatrix (a+1) h`, via the upstream certificate
  `KernelPass.fullConversion_correct` (`Correct (fullConversion (finRange A))`)
  and `walshMatrix_eq_prod`.
* `idealChain_finRange`: **the full ordinal identity.**  For an arbitrary shape
  `s`, an arbitrary row `v`, and the spectators parked (`g` and `t` fixed), the
  chain over `List.finRange (a+1)` at the ordinal `rowPos a s g z t` is the
  frequency-local weighted sum
  `∑ u, walshMatrix (a+1) ((a+1)^(s.level-1)) z u * v (rowPos a s g u t)`.
  There are **no hypotheses** on `W`, the level or the divisibility.
* `idealChain_finRange_chart`: the same at an arbitrary *stored lane ordinal*,
  through the pinned `chart` decomposition.  Its hypotheses are exactly
  `chart`'s (`0 < s.level`, `W ^ s.level ∣ s.pref`), so every ordinal a lane can
  actually read is covered.
* `idealChain_scaledIdealLane`: the identity applied to the **scaled ideal
  lane** `AdaptiveWalshScaledForwardError.scaledIdealLane`, i.e. to the actual
  weighted moment column of the live lane: the chain is `2 ^ (-d)` times the
  Vandermonde-weighted, frequency-local sum of the actual records of the
  parent's address block, with the two finite sums commuted.
  `idealChain_scaledIdealLane_moments` is the same sum read *moments first*, the
  shape of `AdaptiveWalshMomentConversion.walshMomentBank`.
* `walshOrdinalBankRe` / `walshOrdinalBankIm`, `walshOrdinalValue_eq`: the live
  record bank of one lane at one fixed spectator pair.  The pinned conversion
  acts on `KernelPass.Bank`, i.e. on rational rows, so a complex record
  contributes two rows; `AdaptiveWalshLiveSampleBank`'s decoder identifies each
  of them with a part of `FixedPoint.value`, and `walshOrdinalValue_eq` says the
  record is exactly those two rows recombined.
* `idealChain_scaledIdealLane_banks`: the chain as the complex check sample of
  those two rows — the pinned `walshCheckSample` of the real row plus `I` times
  the pinned check sample of the imaginary row.
* `idealChain_scaledIdealLane_convert`: the same, written as `2 ^ (-d)` times
  the **pinned conversion plan** (`KernelPass.Plan.convertBank`) applied to the
  Vandermonde moment bank of the two rows, i.e. the left-hand side of
  `AdaptiveWalshMomentConversion.walshMomentBank_convert`
  (`walshMomentCheck_eq`).  The degree index `l` is a check counter and `z` is
  the frequency; no shift-bank position is involved.
* `idealChain_scaledIdealLane_compensated`: multiplying by `2 ^ d` lands exactly
  on the check vector, with no residual factor — the mathematical content of the
  per-degree compensation.

## What is not claimed

* No supplied bank, no positional shift-bank read, no `Fin` injection: the
  frequency is the layout's own address (`walshAxis_decode`) and every
  coefficient is a product of the pinned `KernelPass.childEntry` factors.
* No physical error, envelope, readiness, repair accuracy or margin is claimed
  here; this file is an identity about the *ideal* row and the pinned plan.
* The chain is flattened over the *axis list* at one fixed shape (as in
  `AdaptiveWalshAxisOrdinal`), not over the *level* recursion inside one axis.
* The identity is pointwise at one stored ordinal (`idealChain_finRange`,
  `idealChain_finRange_chart`).  No lane-level equality is stated: the two
  finite sums are commuted and the check vector identified at each ordinal, but
  the lane is not repackaged into one `atWidth` comparison.
* No `2 ^ d` compensation is claimed as a tape operation: `…_compensated` is the
  mathematical rescaling of the deviation only.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open private asRecord from AdaptiveWalshMomentPacket
open private oneRow_identity from OAI.Computability.NearSquareRoot.KernelPassAxes
open scoped BigOperators

variable {a W : ℕ}

/-! ## 1. The chain of a full axis list is the pinned conversion -/

/-- The per-axis coefficient is the `(0,·,0,·)` entry of the pinned child
plan: the child transform of one row. -/
theorem walshAxisCoeff_eq_childEval (a h : ℕ) (b : Fin (a+1)) (z u : Addr (a+1) h) :
    walshAxisCoeff a h b z u = (Plan.eval h (Plan.child b)) (0, z) (0, u) := rfl

/-- The same, in the single-row notation of the pinned conversion. -/
theorem walshAxisCoeff_eq_oneRow_child (a h : ℕ) (b : Fin (a+1)) (z u : Addr (a+1) h) :
    walshAxisCoeff a h b z u = oneRow (Plan.eval h (Plan.child b)) z u := rfl

/-- **The chain over an axis list is one row of the pinned full conversion.**
Axis by axis, the lane's coefficient product is the matrix product of the
pinned child plans, and `oneRow_mul` transports that to the single row. -/
theorem walshAxisChain_eq_oneRow (a h : ℕ) (axes : List (Fin (a+1)))
    (z u : Addr (a+1) h) :
    walshAxisChain a h axes z u = oneRow ((fullConversion axes).eval h) z u := by
  induction axes generalizing z u with
  | nil =>
    rw [walshAxisChain_nil]
    have hid : oneRow ((fullConversion ([] : List (Fin (a+1)))).eval h)
        = (1 : Matrix (Addr (a+1) h) (Addr (a+1) h) ℚ) := by
      rw [show fullConversion ([] : List (Fin (a+1))) = identity (A := a+1) from rfl]
      exact oneRow_identity h
    rw [hid, Matrix.one_apply]
  | cons b rest ih =>
    rw [walshAxisChain_cons]
    have hseq : fullConversion (b :: rest) = Plan.seq (Plan.child b) (fullConversion rest) := rfl
    rw [hseq]
    show (∑ m, walshAxisCoeff a h b z m * walshAxisChain a h rest m u) =
      oneRow (Plan.eval h (Plan.child b) * Plan.eval h (fullConversion rest)) z u
    rw [oneRow_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← walshAxisCoeff_eq_oneRow_child, ← ih]

/-- **Over all axes the chain is the pinned frequency matrix.**  The upstream
certificate `fullConversion_correct` identifies the single row of the full
conversion with the pinned target, and `walshMatrix_eq_prod` reads that product
as the normalized frequency matrix. -/
theorem walshAxisChain_finRange (a h : ℕ) (z u : Addr (a+1) h) :
    walshAxisChain a h (List.finRange (a+1)) z u = walshMatrix (a+1) h z u := by
  rw [walshAxisChain_eq_oneRow]
  have hc : ((fullConversion (List.finRange (a+1))).eval h) = target (a+1) 1 h :=
    fullConversion_correct (a+1) h
  rw [hc, oneRow, target, walshMatrix_eq_prod]
  simp

/-! ## 2. The full ordinal identity at an arbitrary shape -/

/-- **The full ideal chain at a stored ordinal, spectators parked.**  The ideal
chain over *all* `a+1` axes, read at the parent's ordinal `rowPos a s g z t`, is
the frequency-local weighted sum of the row at the same parked prefix group and
the same trailing spectator.  No hypotheses on `W`, the level, or divisibility:
`descend`, `idealRow` and `rowPos` are total. -/
theorem idealChain_finRange (s : Shape) (v : IdealRow) (g : ℕ) (t : Fin s.suff)
    (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1)) v (rowPos a s g z t) =
      ∑ u : NodeAddress a s,
        ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) * v (rowPos a s g u t) := by
  rw [idealChain_axis_matrix]
  exact Finset.sum_congr rfl fun u _ => by rw [walshAxisChain_finRange]

/-- **The full ideal chain at an arbitrary stored lane ordinal.**  Through the
pinned `chart` decomposition of the lane; the hypotheses are exactly `chart`'s
(`0 < s.level`, `W ^ s.level ∣ s.pref`). -/
theorem idealChain_finRange_chart (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (v : IdealRow) (g : Fin (groups W s)) (lane : Fin W) (t : Fin s.suff)
    (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1)) v
        ((chart a W s hl hd).symm ((g, lane, t), z)) =
      ∑ u : NodeAddress a s,
        ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          v ((chart a W s hl hd).symm ((g, lane, t), u)) := by
  have hsub : ∀ w : NodeAddress a s,
      (((chart a W s hl hd).symm ((g, lane, t), w) : Fin (PhysicalWalshNode.count (a+1) s)) : ℕ)
        = rowPos a s (g.val*W + lane.val) w t :=
    fun w => chart_symm_val a W s hl hd g lane t w
  simp only [hsub]
  exact idealChain_finRange s v (g.val*W + lane.val) t z

/-! ## 3. The scaled ideal lane as the frequency-local moment bank -/

/-- **The full chain on the scaled ideal lane, sums commuted.**  At every stored
ordinal the ideal chain of the row `2 ^ (-d)` times the weighted moment column of
the live lane is `2 ^ (-d)` times the Vandermonde-weighted, frequency-local sum
of the actual records of the parent's address block: the degree `l` is a check
counter (a shift slice), `z` is the frequency, and the two finite sums commute.
This is the lane's `scaledIdealLane` read through the full axis identity. -/
theorem idealChain_scaledIdealLane {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      (((2 : ℝ) ^ d)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          ∑ u : NodeAddress a s,
            ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
              FixedPoint.value k (asRecord width (x j (rowPos a s g u t))) := by
  rw [idealChain_finRange]
  simp only [scaledIdealLane_def, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by ring

/-- **The same row read as moments first.**  Interchanging the two sums shows the
chain as `2 ^ (-d)` times the frequency sum of the Vandermonde *moments* of the
lane at each address: at every address `u` the moment `∑ j, j ^ l * x j u`, then
the frequency weight of `z`.  This is the shape of
`AdaptiveWalshMomentConversion.walshMomentBank`. -/
theorem idealChain_scaledIdealLane_moments {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      (((2 : ℝ) ^ d)⁻¹ : ℂ) *
        ∑ u : NodeAddress a s,
          ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
            ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
              FixedPoint.value k (asRecord width (x j (rowPos a s g u t))) := by
  rw [idealChain_scaledIdealLane]
  refine congrArg (fun y => (((2 : ℝ) ^ d)⁻¹ : ℂ) * y) ?_
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### The live component banks

The pinned conversion acts on `KernelPass.Bank`, i.e. on rational numbers: one
row per numerical component and the frequency as the address.  A stored record
is complex, so it contributes two rows, its real and its imaginary component.
`AdaptiveWalshLiveSampleBank.walshLiveSampleRecord_value_real` (and `…_im`)
identify each of those rows with the corresponding part of `FixedPoint.value`,
so the complex row is exactly the sum of the two converted real rows. -/

/-- **The real-part live bank of one lane at one spectator pair**: the rational
component word of each record of the address block, read by the Hermite
consumer's own fraction decoder. -/
noncomputable def walshOrdinalBankRe {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (g : ℕ) (t : Fin s.suff) :
    Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k) :=
  fun j u => hermiteFractionValue (walshLiveSampleFraction
    (walshLiveSampleDenominator (Code.tally (FixedPoint.fractionBits k)))
    (Dusk.mark (asRecord width (x j (rowPos a s g u t)))).1)

/-- **The imaginary-part live bank of one lane at one spectator pair.** -/
noncomputable def walshOrdinalBankIm {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (g : ℕ) (t : Fin s.suff) :
    Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k) :=
  fun j u => hermiteFractionValue (walshLiveSampleFraction
    (walshLiveSampleDenominator (Code.tally (FixedPoint.fractionBits k)))
    (Dusk.mark (asRecord width (x j (rowPos a s g u t)))).2)

/-- **A stored record is its two live components.**  The complex fixed-point
value of a record is the sum of its real and imaginary live samples, the two
rational rows the pinned conversion consumes. -/
theorem walshOrdinalValue_eq {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (g : ℕ) (t : Fin s.suff)
    (j : Fin (walshShiftCount k)) (u : NodeAddress a s) :
    FixedPoint.value k (asRecord width (x j (rowPos a s g u t))) =
      ((walshOrdinalBankRe (a := a) width x g t j u : ℚ) : ℂ) +
        Complex.I * ((walshOrdinalBankIm (a := a) width x g t j u : ℚ) : ℂ) := by
  have hre := walshLiveSampleRecord_value_real k
    (asRecord width (x j (rowPos a s g u t)))
  have him := walshLiveSampleRecord_value_real_im k
    (asRecord width (x j (rowPos a s g u t)))
  have hre' : ((walshOrdinalBankRe (a := a) width x g t j u : ℚ) : ℂ) =
      ((FixedPoint.value k (asRecord width (x j (rowPos a s g u t)))).re : ℂ) := by
    rw [walshOrdinalBankRe]
    exact_mod_cast hre
  have him' : ((walshOrdinalBankIm (a := a) width x g t j u : ℚ) : ℂ) =
      ((FixedPoint.value k (asRecord width (x j (rowPos a s g u t)))).im : ℂ) := by
    rw [walshOrdinalBankIm]
    exact_mod_cast him
  conv_lhs => rw [← Complex.re_add_im (FixedPoint.value k (asRecord width (x j (rowPos a s g u t))))]
  rw [← hre', ← him']
  ring

/-- **The chain as the converted live record bank.**  The frequency-local sum of
the live records at one stored ordinal is the complex check sample of the two
component banks: the pinned check sample of the real row plus `I` times the
pinned check sample of the imaginary row. -/
theorem idealChain_scaledIdealLane_banks {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      (((2 : ℝ) ^ d)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          (((walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z : ℚ) : ℂ) +
            Complex.I * ((walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z
              : ℚ) : ℂ)) := by
  have hsum : ∀ j : Fin (walshShiftCount k),
      (∑ u : NodeAddress a s,
          ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
            FixedPoint.value k (asRecord width (x j (rowPos a s g u t)))) =
        ((walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z : ℚ) : ℂ) +
          Complex.I * ((walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z
            : ℚ) : ℂ) := by
    intro j
    rw [walshCheckSample_eq_sum, walshCheckSample_eq_sum]
    conv_rhs => rw [Rat.cast_sum, Rat.cast_sum]
    simp only [Rat.cast_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [walshOrdinalValue_eq]
    ring
  rw [idealChain_scaledIdealLane]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [hsum j])

/-- **The chain as the pinned conversion of the Vandermonde moment banks.**  The
right-hand side is `AdaptiveWalshMomentConversion.walshMomentBank_convert`
(`walshMomentCheck_eq`) at the two component banks: the pinned full conversion
(`KernelPass.Plan.convertBank`, one child per axis and per component) of the
moment bank `∑ j, j ^ l * ·`.  So the ideal chain carries exactly the check
vector the Hermite correction consumes, split into its two real rows; the degree
`l` is a check counter and `z` is the frequency. -/
theorem idealChain_scaledIdealLane_convert {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : ℕ) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      (((2 : ℝ) ^ d)⁻¹ : ℂ) * (
        (((walshConversionPlan (a+1) (walshShiftCount k)).applyAt
            ((a+1)^(s.level-1))
            (walshMomentBank (walshShiftCount k) (fun j => (j.val : ℚ))
              (walshOrdinalBankRe (a := a) width x g t))
            ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z : ℚ) : ℂ) +
          Complex.I * (((walshConversionPlan (a+1) (walshShiftCount k)).applyAt
            ((a+1)^(s.level-1))
            (walshMomentBank (walshShiftCount k) (fun j => (j.val : ℚ))
              (walshOrdinalBankIm (a := a) width x g t))
            ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z : ℚ) : ℂ)) := by
  have hq : ∀ X : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k),
      (walshConversionPlan (a+1) (walshShiftCount k)).applyAt ((a+1)^(s.level-1))
        (walshMomentBank (walshShiftCount k) (fun j => (j.val : ℚ)) X)
        ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z =
        ∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val * walshCheckSample X j z :=
    fun X => walshMomentCheck_eq (A := a+1) (h := (a+1)^(s.level-1)) (R := walshShiftCount k)
      (s := walshShiftCount k) (fun j => (j.val : ℚ)) X
      ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z
  have hpush : ∀ X : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k),
      (∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          ((walshCheckSample X j z : ℚ) : ℂ)) =
        ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
          walshCheckSample X j z : ℚ) : ℂ) := by
    intro X
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  have hsplit : (∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
        (((walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z : ℚ) : ℂ) +
          Complex.I * ((walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z
            : ℚ) : ℂ))) =
      ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
          walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z : ℚ) : ℂ) +
        Complex.I * ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
          walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z : ℚ) : ℂ) := by
    rw [← hpush, ← hpush]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [idealChain_scaledIdealLane_banks, hsplit, ← hq, ← hq]

/-- **The compensation lands exactly on the check vector.**  Multiplying the
chain by `2 ^ d` cancels the scale of the scaled ideal lane with no residual
factor: the mathematical content of the per-degree compensation, at the
frequency-local moments the correction consumes. -/
theorem idealChain_scaledIdealLane_compensated {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    (2 : ℂ) ^ d *
        idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
        ∑ u : NodeAddress a s,
          ((walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
            FixedPoint.value k (asRecord width (x j (rowPos a s g u t))) := by
  rw [idealChain_scaledIdealLane]
  have h2 : (2 : ℂ) ^ d * (((2 : ℝ) ^ d)⁻¹ : ℂ) = 1 := by
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℂ) ≠ 0))
  rw [← mul_assoc, h2, one_mul]

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshAxisCoeff_eq_childEval
#print axioms AdaptiveTape.walshAxisCoeff_eq_oneRow_child
#print axioms AdaptiveTape.walshAxisChain_eq_oneRow
#print axioms AdaptiveTape.walshAxisChain_finRange
#print axioms AdaptiveTape.idealChain_finRange
#print axioms AdaptiveTape.idealChain_finRange_chart
#print axioms AdaptiveTape.walshOrdinalBankRe
#print axioms AdaptiveTape.walshOrdinalBankIm
#print axioms AdaptiveTape.walshOrdinalValue_eq
#print axioms AdaptiveTape.idealChain_scaledIdealLane_moments
#print axioms AdaptiveTape.idealChain_scaledIdealLane_banks
#print axioms AdaptiveTape.idealChain_scaledIdealLane
#print axioms AdaptiveTape.idealChain_scaledIdealLane_convert
#print axioms AdaptiveTape.idealChain_scaledIdealLane_compensated
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
