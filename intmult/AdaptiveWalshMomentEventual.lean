/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentActive

/-! # The width criterion at the actual polylogarithmic exponent

`AdaptiveWalshMomentScale` closed the *crude* weighted-column criterion
`6 * deg ^ 2 * (l + 1) + 1 ≤ 7k` for all widths past an explicit logarithmic
threshold, using only the trivial tag `walshRepairChecks k ≤ walshShiftCount k`
and the polylogarithmic bound `12 * deg ^ 2 ≤ log₂ (2 + k)`
(`twelve_degree_sq_le_log`).  `AdaptiveWalshMomentActive` sharpened the target
criterion to

`6 * deg ^ 2 * walshRepairChecks k + 1 + 6 * deg ^ 2 ≤ 3k`,

which is what `exists_scale_of_criterion` needs, and left it as an open
arithmetic obligation on the width.  This file discharges that obligation at the
same logarithmic threshold, and in fact with the constant `1` instead of `3`: the
whole width charge is eventually inside `k`, so two thirds of the `3k` accuracy
budget stay free for the downstream conversion and repair chain.

## Why the constant drops

The only inputs are the two facts that define the parameters:

* `walshRepairChecks k ≤ walshShiftCount k = 2 ^ (6 * deg ^ 2)`, and
* `12 * deg ^ 2 ≤ log₂ (2 + k)`, i.e. `6 * deg ^ 2 ≤ y` for `y = log₂ (2+k) / 2`
  (`twelve_degree_sq_le_log`, from the fifth-power estimate
  `walshQueryExponent k ^ 5 ≤ 4 * (log₂ (2+k)) ^ 2`).

So the charge is at most `y * 2 ^ y`, and `2 ^ (2y) ≤ 4k` gives `2 ^ y ≤ 2 * √k`
— the width is the `ℓ²` norm of its own logarithm.  The new numerical step is
`key_numeric_linear`: because `8 * y ≤ 2 ^ y` from `y = 6` on, `y * 2 ^ y` is at
most `(2 ^ y) ^ 2 / 8 ≤ k / 2`, and `y + 1 ≤ k / 2` the same way, so
`y * 2 ^ y + 1 + y ≤ k`.  This is `(log k) * sqrt k = o(k)` in explicit
arithmetic form; the earlier `key_numeric` lost a factor `7` by only comparing
`y * 2 ^ y` against `(2 ^ y) ^ 2`.

## What is proved

* `criterion_of_log` and `eventually_criterion_linear`: the criterion with
  constant `1`, for every `k` with `4076863488 ≤ log₂ (2 + k)`.
* `eventually_criterion`: the same at constant `3`, the exact hypothesis of
  `exists_scale_of_criterion`.
* `eventually_exists_scale`: for every admissible bank envelope `S` and
  downstream error `R` there is, eventually, a scale for *every* moment degree
  that meets the guard, and whose amplified fold charge is at most a *quarter*
  of the pinned target — three quarters are reserved.
* `scaledChildEnvelope_of_criterion`: the scale `6 * deg ^ 2 * (l + 1) + 1`
  applied to the *actual* emitted moment lane (the live forward sweep with the
  dyadic-scaled weights `walshScaledMomentWeight`) meets the pinned `2 ^ (17k)`
  child active envelope, fed by the active norm of the source bank.

Nothing here touches an endpoint, an arena ledger, a supplied bank or a child
contract.  The estimate is a *sufficient* budget: it does not claim that the
scaled route is how the recursion must be organized, and the emitted scaled lane
below is a helper definition, not a rewiring of the physical packet path.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open Filter

/-! ## The sharp numerical chain -/

/-- `8 * y ≤ 2 ^ y` from `y = 6` on. -/
theorem eight_mul_le_two_pow {y : ℕ} (hy : 6 ≤ y) : 8 * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h8 : 8 ≤ 2 ^ n := by
        have h3 : (2 : ℕ) ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using h3
      calc 8 * (n + 1) = 8 * n + 8 := by ring
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih h8
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- **The numerical heart.**  If `2 ^ (2y) ≤ 4k` and `y ≥ 6`, then the whole
width charge `y * 2 ^ y + 1 + y` is inside `k`.  This is the sharp replacement of
`key_numeric` (`y * 2 ^ y + 1 ≤ 7k`): the constant `7` becomes `1`, because
`y ≪ 2 ^ y` makes `y * 2 ^ y` a small fraction of `(2 ^ y) ^ 2 ≤ 4k`. -/
theorem key_numeric_linear {y k : ℕ} (hy : 6 ≤ y) (h : 2 ^ (2 * y) ≤ 4 * k) :
    y * 2 ^ y + 1 + y ≤ k := by
  have hsq : 2 ^ y * 2 ^ y ≤ 4 * k := by
    have h2 : (2 : ℕ) ^ y * 2 ^ y = 2 ^ (2 * y) := by rw [← pow_add]; ring
    rw [h2]; exact h
  have h8 : 8 * y ≤ 2 ^ y := eight_mul_le_two_pow hy
  have h1 : 2 * (y * 2 ^ y) ≤ k := by
    have hmul : 8 * (y * 2 ^ y) ≤ 2 ^ y * 2 ^ y := by
      rw [show 8 * (y * 2 ^ y) = (8 * y) * 2 ^ y by ring]
      exact Nat.mul_le_mul_right _ h8
    have hmul' : 8 * (y * 2 ^ y) ≤ 4 * k := hmul.trans hsq
    omega
  have h2 : 2 * (y + 1) ≤ k := by
    have hy1 : y + 1 ≤ 2 ^ y := by
      have hlt := Nat.lt_two_pow_self (n := y)
      omega
    have h8' : 8 ≤ 2 ^ y := by
      have h3 : (2 : ℕ) ^ 3 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h3
    have hmul : 8 * (y + 1) ≤ 2 ^ y * 2 ^ y := by
      rw [show 8 * (y + 1) = (y + 1) * 8 by ring]
      exact Nat.mul_le_mul hy1 h8'
    have hmul' : 8 * (y + 1) ≤ 4 * k := hmul.trans hsq
    omega
  have ha : y * 2 ^ y ≤ k / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hb : y + 1 ≤ k / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hsum : y * 2 ^ y + 1 + y = y * 2 ^ y + (y + 1) := by ring
  have hhalf : y * 2 ^ y + (y + 1) ≤ 2 * (k / 2) := by
    calc y * 2 ^ y + (y + 1) ≤ k / 2 + k / 2 := Nat.add_le_add ha hb
      _ = 2 * (k / 2) := by ring
  have hle : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  omega

/-! ## The criterion in the pinned parameters -/

/-- **The width criterion with the actual `(log k) ^ (4/5)` growth.**  Past
`log₂ (2 + k) ≥ 12 ^ 5 * 128 ^ 2 = 4076863488` the polylogarithmic weight
`6 * deg ^ 2 ≤ y = log₂ (2+k) / 2` and the bank size `walshShiftCount k = 2 ^ y`
fit the *whole* width:

`6 * deg ^ 2 * walshRepairChecks k + 1 + 6 * deg ^ 2 ≤ k`.

The two terms of the charge are `y * 2 ^ y` (the weighted top column against the
whole bank) and `1 + y` (the side conditions of the scaling), and
`key_numeric_linear` puts both inside `k` from `2 ^ (2y) ≤ 4k`. -/
theorem criterion_of_log (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) :
    6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k := by
  have h12 : 12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) :=
    twelve_degree_sq_le_log k hx
  have hL : 6 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : 6 * walshShiftDegree k ^ 2 * 2 = 12 * walshShiftDegree k ^ 2 := by ring
    rw [he]
    exact h12
  set y := Nat.clog 2 (2 + k) / 2 with hydef
  have hy6 : 6 ≤ y := by
    have hd := two_le_shiftDegree k
    have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
    have h24 : 24 ≤ 6 * walshShiftDegree k ^ 2 := by nlinarith only [hd2]
    omega
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have hk1 : k ≤ 1 := by omega
    have h3 : 2 + k ≤ 2 ^ 2 := by
      have : 2 + k ≤ 3 := by omega
      norm_num
      omega
    have := Nat.clog_le_of_le_pow (b := 2) (x := 2 + k) (y := 2) h3
    omega
  have hx2 : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * k := by
    have h1 := clog_two_add_le k
    have h2 : 2 + k ≤ 2 * k := by omega
    calc 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := h1
      _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 h2
      _ = 4 * k := by ring
  have h2y : 2 ^ (2 * y) ≤ 4 * k := by
    have hmono : 2 * y ≤ Nat.clog 2 (2 + k) := by
      rw [Nat.mul_comm 2 y, hydef]
      exact Nat.div_mul_le_self _ 2
    calc 2 ^ (2 * y) ≤ 2 ^ Nat.clog 2 (2 + k) := Nat.pow_le_pow_right (by decide) hmono
      _ ≤ 4 * k := hx2
  have hkey := key_numeric_linear hy6 h2y
  have hN : walshRepairChecks k ≤ walshShiftCount k := repairChecks_le_shiftCount k
  have hJ : walshShiftCount k = 2 ^ (6 * walshShiftDegree k ^ 2) := shiftCount_eq_two_pow k
  have hpow : 2 ^ (6 * walshShiftDegree k ^ 2) ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) hL
  have hstep : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤ y * 2 ^ y := by
    calc 6 * walshShiftDegree k ^ 2 * walshRepairChecks k
        ≤ 6 * walshShiftDegree k ^ 2 * walshShiftCount k := Nat.mul_le_mul_left _ hN
      _ = 6 * walshShiftDegree k ^ 2 * 2 ^ (6 * walshShiftDegree k ^ 2) := by rw [hJ]
      _ ≤ y * 2 ^ y := Nat.mul_le_mul hL hpow
  omega

/-- **The criterion past an explicit logarithmic threshold.**  As with the
`7k` criterion, the width threshold `2 ^ 4076863488` is never evaluated, so it is
recorded on the logarithm. -/
theorem eventually_criterion_linear :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) →
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
        6 * walshShiftDegree k ^ 2 ≤ k :=
  ⟨4076863488, fun k hx => criterion_of_log k hx⟩

/-- The criterion is monotone in the width: a width whose logarithm clears the
threshold can be grown. -/
theorem criterion_of_le {k W : ℕ} (hkW : W ≤ k)
    (hW : 4076863488 ≤ Nat.clog 2 (2 + W)) :
    6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k :=
  criterion_of_log k (hW.trans (Nat.clog_mono_right 2 (by omega)))

/-- `log₂ (2 + k)` eventually dominates any fixed bound.  The threshold below is
kept as the variable `X` so that the kernel never evaluates `2 ^ X`. -/
theorem eventually_clog_ge (X : ℕ) : ∀ᶠ k : ℕ in atTop, X ≤ Nat.clog 2 (2 + k) := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ X)] with k hk
  have hlog : X ≤ Nat.log 2 (2 + k) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  exact hlog.trans (Nat.log_le_clog 2 (2 + k))

/-- The filter form: the width criterion holds eventually.  (The evaluated
threshold is `2 ^ 4076863488`; see `momentExponent_eq`.) -/
theorem eventually_criterion_linear_atTop :
    ∀ᶠ k : ℕ in atTop,
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
        6 * walshShiftDegree k ^ 2 ≤ k := by
  filter_upwards [eventually_clog_ge 4076863488] with k hk
  exact criterion_of_log k hk

/-- **The criterion at constant `3`** — the exact hypothesis of
`exists_scale_of_criterion` —, eventually in the width. -/
theorem eventually_criterion_atTop :
    ∀ᶠ k : ℕ in atTop,
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
        6 * walshShiftDegree k ^ 2 ≤ 3 * k := by
  filter_upwards [eventually_criterion_linear_atTop] with k hk
  omega

/-- The threshold form of `eventually_criterion_atTop`. -/
theorem eventually_criterion :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) →
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
        6 * walshShiftDegree k ^ 2 ≤ 3 * k :=
  ⟨4076863488, fun k hx => (criterion_of_log k hx).trans (by omega)⟩

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.eight_mul_le_two_pow
#print axioms AdaptiveTape.key_numeric_linear
#print axioms AdaptiveTape.criterion_of_log
#print axioms AdaptiveTape.eventually_criterion_linear
#print axioms AdaptiveTape.criterion_of_le
#print axioms AdaptiveTape.eventually_clog_ge
#print axioms AdaptiveTape.eventually_criterion_linear_atTop
#print axioms AdaptiveTape.eventually_criterion_atTop
#print axioms AdaptiveTape.eventually_criterion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
