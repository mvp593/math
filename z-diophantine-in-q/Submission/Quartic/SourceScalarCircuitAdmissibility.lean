/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessScalarCircuit
import Quartic.SourceScalarWitnessPreparation

/-!
# Admissibility of the scalar circuit pole

`Quartic/SourceCompletenessScalarCircuit.lean` builds the seventeen elliptic
scalar rows from six side conditions (`ScalarCircuitSideConditions`) and has to
carry, as a separate hypothesis of `SourceRowsCompleteBeforeContactInput`, the
number-theoretic admissibility of the pole it *constructs* at coordinate `170`
(`SourcePoleAdmissible (scalarCircuitAssign c x 170)`).  This file closes both
of those steps as far as the source allows:

## 1. The chart side conditions are *derived*, not assumed

`scalarCircuitSideConditions_of_domain` replaces the six side conditions by
five primitive conditions on the reference and subtraction data:

* `c ≠ 0` (the coefficient parameter),
* `c·x183 ≠ 0`, i.e. the physical scalar `R_s = c·x183` is nonzero (the source
  has `R_s > 0` since all five factors of `r_s` are positive),
* the guard determinant is nonzero, i.e. `8·(x_P·h_S² + D) ≠ 0`
  (`x_P·x_S·j_S ≠ 0` in the source chart),
* the node determinant is nonzero (`D_S ≠ 0`, the source's "no remaining zero
  denominator" of the fixed-subtraction formula),
* the *numerator* of the reciprocal gauge is nonzero (the retained inverse
  witness of the rational component of `g_S`).

In particular the two nonvanishing conditions on the scalar normalizer
`x166` and on `1 + 149²·x166` are *consequences* of `c·x183 ≠ 0` rather than
extra hypotheses, because the scale `x183 = 149·c·x166/(1+149²·x166)` has both
of them in its own denominator and numerator.

## 2. The real-size estimate `0 < b_s < 17` for the constructed pole

The circuit defines `x170 = R(R+9792)·x177²` (`R = c·x183`), with the two
source norm equations

`A = (Z₀² + R·Z₁²)/R⁴`,  `W_s = (A² + R·F²)/R⁴`

read off rows `119` and `113`.  The manuscript's *Simultaneous completeness*
paragraph derives `A ≤ 2R_s^{-3}` and `W_s ≤ 4R_s^{-10} + R_s^{-3}/49 < 5R_s^{-3}`
from `|Z₀|,|Z₁| ≤ 1` and `|F| ≤ 1/7` (small real neighbourhoods of the identity
and of the reference point), and then

`0 < b_s ≤ 25(R_s+9792)/R_s^5 < 17`  for `R_s ≥ 10`.

`sourceScalarChartA_abs_le`, `sourceScalarChartW_abs_lt`,
`sourceScalarPole_le_seventeen` and `sourceScalarPole_real_size` formalize
exactly this chain with the manuscript's constants, and
`scalarCircuitPole_real_size` transfers it to the graph-defined quantities at
coordinates `175`, `177` and `170` (rows `119`, `113` and `106`).

## 3. The exclusion of negative odd orders from a square denominator

`SourceScalarWitnessPreparation.sourceScalarR_poleFactor_den_square` shows that
the reduced denominator of `b_s = R_s(R_s+9792)W_s²` is a square.  Every prime
dividing the denominator of a *reduced* fraction to an odd power divides it to a
negative odd order, so a square reduced denominator gives the manuscript's
exclusion of negative odd orders automatically:
`sourceNot_negativeOdd_of_den_square` (the converse of
`SourceDetectorPoleInputPreparation.even_multiplicity_den_of_no_negativeOdd`).
With this step `sourcePoleAdmissible_of_square_den` turns "the reduced
denominator is a square" into the last field of `SourcePoleAdmissible`, and
`sourceScalarPoleInput_admissible` assembles the admissibility of the prepared
scalar pole input `b_s = R_s(R_s+9792)W_s²` directly from the finite scalar
packet `SourceScalarPreparedData`.

## 4. The consequence for the circuit

`scalarCircuitPole_admissible_of_data` and
`scalarCircuitPole_admissible_of_prepared` conclude
`SourcePoleAdmissible (scalarCircuitAssign c x 170)` — the exact clause carried
by `SourceRowsCompleteBeforeContactInput` — from the explicit reference and
subtraction data and the finite scalar preparation, with the pole *identified*
with the source's `b_s` through the two norm rows.

## What is and is not claimed

Everything is unconditional algebra and `p`-adic bookkeeping over `ℚ`: no
`sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.  What is
*not* produced here is the existence of the reference point and of the scalar
scale realising the real bounds (`|Z₀|,|Z₁| ≤ 1`, `|F| ≤ 1/7`, `R_s ≥ 10`):
those are the source's compact-real-group and progression inputs, which the
local development does not construct.  Likewise the two local square classes
and the three valuation bounds at `2, 3, 17` are consumed as the arithmetic data
supplied by `SourceScalarPreparedData`, not reproved here.
-/

namespace Quartic

open Quartic.Detector

noncomputable section

/-! ## 1. The chart side conditions from the primitive domain data -/

/-- A nonzero physical scalar `R_s = c·x183` forces the scalar normalizer
`x166` to be nonzero: the scale has `x166` in its numerator. -/
theorem scX166_ne_zero_of_scalarScale {c : ℚ} {x : Fin 258 → ℚ} (_hc : c ≠ 0)
    (hR : c * scX183 c x ≠ 0) : scX166 x ≠ 0 := by
  intro h
  exact hR (by simp [scX183, h])

/-- A nonzero physical scalar `R_s = c·x183` forces the displayed denominator
`1 + 149²·x166` of the scale to be nonzero: a vanishing denominator makes the
scale itself vanish. -/
theorem scX166_den_ne_zero_of_scalarScale {c : ℚ} {x : Fin 258 → ℚ} (_hc : c ≠ 0)
    (hR : c * scX183 c x ≠ 0) : 1 + 22201 * scX166 x ≠ 0 := by
  intro h
  exact hR (by simp [scX183, h])

/-- **The chart side conditions from the primitive domain data.**

The six nonvanishing conditions of `ScalarCircuitSideConditions` follow from
five conditions on the reference point, the subtraction point and the scalar
scale:

* `c ≠ 0`, and the physical scalar `c·x183 = R_s` is nonzero,
* the guard determinant `scGuardDet` (the norm of the cleared guard weight
  `8·(x_P·h_S²+D)`) is nonzero,
* the node determinant `scNodeDet` (the scalar denominator `D_S`) is nonzero,
* the numerator of the reciprocal gauge `g_S` is nonzero (the source's retained
  inverse witness for the rational component).

The two conditions on the scalar normalizer are *derived* from `c·x183 ≠ 0`,
not assumed. -/
theorem scalarCircuitSideConditions_of_domain {c : ℚ} {x : Fin 258 → ℚ} (hc : c ≠ 0)
    (hR : c * scX183 c x ≠ 0) (hguard : scGuardDet x ≠ 0)
    (hnode : scNodeDet x ≠ 0)
    (hgauge : scGuardA x * scGuardP x + scGuardB x * scGuardQ x ≠ 0) :
    ScalarCircuitSideConditions c x where
  c_ne_zero := hc
  x166_ne_zero := scX166_ne_zero_of_scalarScale hc hR
  den_ne_zero := scX166_den_ne_zero_of_scalarScale hc hR
  det_guard_ne_zero := hguard
  det_node_ne_zero := hnode
  gauge_ne_zero := by
    have hnum : scX178 x * scGuardDet x =
        scGuardA x * scGuardP x + scGuardB x * scGuardQ x := by
      simp only [scX178]
      exact div_mul_cancel₀ _ hguard
    intro hz
    exact hgauge (by rw [← hnum, hz, zero_mul])

/-! ## 2. The two scalar norm rows as graph equations

The seventeen stored coordinates are defined triangularly, so the source's two
norm equations are *identities* in the graph variables.  We record them with
the physical scalar `R = c·x183` and with the fourth power `R⁴ = c·x182` in the
denominator, which is the form in which the manuscript states them
(`eq:scalarnorm`). -/

/-- `c·x182 = R⁴`: the stored fourth scale power carries the fourth power of the
physical scalar. -/
theorem scX182_scalarScale {c : ℚ} (x : Fin 258 → ℚ) :
    c * scX182 c x = (c * scX183 c x) ^ 4 := by
  simp only [scX182, scX181]
  ring

/-- Row `119`: the scalar node numerator is `(Z₀² + R·Z₁²)/R⁴`. -/
theorem scX175_eq_scalarNorm {c : ℚ} (x : Fin 258 → ℚ) :
    scX175 c x = (scX167 x ^ 2 + (c * scX183 c x) * scX168 x ^ 2) /
      (c * scX183 c x) ^ 4 := by
  simp only [scX175, scX174, scX182_scalarScale]
  ring

/-- Row `113`: the scalar scale is `(A² + R·F²)/R⁴` for `A = x175` and
`F² = x176`. -/
theorem scX177_eq_scalarNorm {c : ℚ} (x : Fin 258 → ℚ) :
    scX177 c x = (scX175 c x ^ 2 + (c * scX183 c x) * scX176 x) /
      (c * scX183 c x) ^ 4 := by
  simp only [scX177, scX182_scalarScale]
  ring

/-- Row `106`: the scalar pole is `R(R+9792)·W_s²`. -/
theorem scX170_eq_scalarPole {c : ℚ} (x : Fin 258 → ℚ) :
    scX170 c x = (c * scX183 c x) * ((c * scX183 c x) + 9792) * scX177 c x ^ 2 := by
  simp only [scX170, scX169, scX181]
  ring

/-! ## 3. The real-size estimate of the scalar pole -/

/-- **`A ≤ 2R^{-3}`.**  The first norm equation together with
`|Z₀|, |Z₁| ≤ 1` bounds the node numerator by `2R^{-3}` as soon as `R ≥ 1`. -/
theorem sourceScalarChartA_abs_le {R Z0 Z1 : ℚ} (hR : 1 ≤ R) (h0 : |Z0| ≤ 1)
    (h1 : |Z1| ≤ 1) : |(Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4| ≤ 2 / R ^ 3 := by
  have hRpos : (0 : ℚ) < R := lt_of_lt_of_le zero_lt_one hR
  have hR4 : (0 : ℚ) < R ^ 4 := by positivity
  have hZ0 : Z0 ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg Z0) h0 2
    simpa [sq_abs] using h
  have hZ1 : Z1 ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg Z1) h1 2
    simpa [sq_abs] using h
  have hnum0 : (0 : ℚ) ≤ Z0 ^ 2 + R * Z1 ^ 2 := by positivity
  have hnum : Z0 ^ 2 + R * Z1 ^ 2 ≤ 2 * R := by nlinarith
  rw [abs_div, abs_of_pos hR4]
  have habs : |Z0 ^ 2 + R * Z1 ^ 2| ≤ 2 * R := by
    rw [abs_of_nonneg hnum0]
    exact hnum
  calc |Z0 ^ 2 + R * Z1 ^ 2| / R ^ 4 ≤ (2 * R) / R ^ 4 :=
        div_le_div_of_nonneg_right habs hR4.le
    _ = 2 / R ^ 3 := by
        field_simp

/-- **`W_s < 5R^{-3}`.**  The second norm equation together with `|A| ≤ 2R^{-3}`
and `|F| ≤ 1/7` bounds the scalar scale by `4R^{-10} + R^{-3}/49 < 5R^{-3}`. -/
theorem sourceScalarChartW_abs_lt {R A F : ℚ} (hR : 1 ≤ R) (hA : |A| ≤ 2 / R ^ 3)
    (hF : |F| ≤ 1 / 7) : |(A ^ 2 + R * F ^ 2) / R ^ 4| < 5 / R ^ 3 := by
  have hRpos : (0 : ℚ) < R := lt_of_lt_of_le zero_lt_one hR
  have hR3 : (0 : ℚ) < R ^ 3 := by positivity
  have hR4 : (0 : ℚ) < R ^ 4 := by positivity
  have hA2 : A ^ 2 ≤ 4 / R ^ 6 := by
    have h := pow_le_pow_left₀ (abs_nonneg A) hA 2
    have heq : (2 / R ^ 3) ^ 2 = 4 / R ^ 6 := by
      field_simp
      ring
    simpa [sq_abs, heq] using h
  have hF2 : F ^ 2 ≤ 1 / 49 := by
    have h := pow_le_pow_left₀ (abs_nonneg F) hF 2
    rw [sq_abs] at h
    calc F ^ 2 ≤ ((1 : ℚ) / 7) ^ 2 := h
      _ = 1 / 49 := by norm_num
  have hnum0 : (0 : ℚ) ≤ A ^ 2 + R * F ^ 2 := by positivity
  have hnum : A ^ 2 + R * F ^ 2 ≤ 4 / R ^ 6 + R / 49 := by
    have hmul : R * F ^ 2 ≤ R * (1 / 49) := mul_le_mul_of_nonneg_left hF2 hRpos.le
    nlinarith
  have hkey : (4 / R ^ 6 + R / 49) / R ^ 4 < 5 / R ^ 3 := by
    have h1 : (4 / R ^ 6) / R ^ 4 = 4 / R ^ 10 := by
      field_simp
    have h2 : (R / 49) / R ^ 4 = 1 / (49 * R ^ 3) := by
      field_simp
    have h3 : (4 : ℚ) / R ^ 10 ≤ 4 / R ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) hR3 (pow_le_pow_right₀ hR (by norm_num))
    have h4 : (1 : ℚ) / (49 * R ^ 3) ≤ (1 / 4) / R ^ 3 := by
      calc (1 : ℚ) / (49 * R ^ 3) = (1 / 49) / R ^ 3 := by
            field_simp
        _ ≤ (1 / 4) / R ^ 3 :=
            div_le_div_of_nonneg_right (by norm_num : (1 : ℚ) / 49 ≤ 1 / 4) hR3.le
    have h5 : (4 : ℚ) / R ^ 3 + (1 / 4) / R ^ 3 = (17 / 4) / R ^ 3 := by
      field_simp
      ring
    have h6 : (17 / 4 : ℚ) / R ^ 3 < 5 / R ^ 3 :=
      div_lt_div_of_pos_right (by norm_num) hR3
    rw [add_div, h1, h2]
    linarith
  rw [abs_div, abs_of_pos hR4]
  have habs : |A ^ 2 + R * F ^ 2| ≤ 4 / R ^ 6 + R / 49 := by
    rw [abs_of_nonneg hnum0]
    exact hnum
  calc |A ^ 2 + R * F ^ 2| / R ^ 4 ≤ (4 / R ^ 6 + R / 49) / R ^ 4 :=
        div_le_div_of_nonneg_right habs hR4.le
    _ < 5 / R ^ 3 := hkey

/-- **`25(R+9792)/R⁵ < 17` for `R ≥ 10`**: the manuscript's numerical bound on
the pole, with the displayed rational function decreasing on `(0,∞)`. -/
theorem sourceScalarPole_le_seventeen {R : ℚ} (hR : 10 ≤ R) :
    25 * (R + 9792) / R ^ 5 < 17 := by
  have hRpos : (0 : ℚ) < R := by linarith
  have hR4 : (0 : ℚ) < R ^ 4 := by positivity
  have hR5 : (0 : ℚ) < R ^ 5 := by positivity
  have hnum : R + 9792 ≤ (4901 / 5) * R := by nlinarith
  have hR4big : (10 : ℚ) ^ 4 ≤ R ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 10) hR 4
    simpa using h
  calc 25 * (R + 9792) / R ^ 5 ≤ 25 * ((4901 / 5) * R) / R ^ 5 := by
        apply div_le_div_of_nonneg_right _ hR5.le
        nlinarith
    _ = 24505 / R ^ 4 := by
        field_simp
        ring
    _ ≤ 24505 / 10 ^ 4 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR4big
    _ < 17 := by norm_num

/-- **The real size of the scalar pole.**  From the two norm equations, the
reference bounds `|Z₀|, |Z₁| ≤ 1`, `|F| ≤ 1/7`, `F ≠ 0` and `R ≥ 10`, the pole
input `b_s = R(R+9792)W_s²` is a positive rational below `17`. -/
theorem sourceScalarPole_real_size {R Z0 Z1 F W : ℚ} (hR : 10 ≤ R)
    (hZ0 : |Z0| ≤ 1) (hZ1 : |Z1| ≤ 1) (hF0 : F ≠ 0) (hF : |F| ≤ 1 / 7)
    (hW : W = (((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4) :
    0 < R * (R + 9792) * W ^ 2 ∧ R * (R + 9792) * W ^ 2 < 17 := by
  have hR1 : 1 ≤ R := by linarith
  have hRpos : (0 : ℚ) < R := by linarith
  have hR4 : (0 : ℚ) < R ^ 4 := by positivity
  have hA : |(Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4| ≤ 2 / R ^ 3 :=
    sourceScalarChartA_abs_le hR1 hZ0 hZ1
  have hWb : |(((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4| < 5 / R ^ 3 :=
    sourceScalarChartW_abs_lt hR1 hA hF
  -- the two basic facts about the graph quantity `V = W`
  have hnumpos : (0 : ℚ) < ((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2 := by
    have h1 : (0 : ℚ) < R * F ^ 2 := mul_pos hRpos (by positivity)
    have h2 : (0 : ℚ) ≤ ((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 := sq_nonneg _
    linarith
  have hVpos : (0 : ℚ) <
      (((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4 :=
    div_pos hnumpos hR4
  have hVle : (((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4 ≤ 5 / R ^ 3 :=
    le_of_lt (abs_lt.mp hWb).2
  constructor
  · rw [hW]
    exact mul_pos (by positivity) (pow_pos hVpos 2)
  · rw [hW]
    have hc : (0 : ℚ) < 5 / R ^ 3 := by positivity
    have hsq : ((((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4) ^ 2 ≤
        (5 / R ^ 3) ^ 2 := by
      have hmul := mul_le_mul hVle hVle hVpos.le hc.le
      simpa [pow_two] using hmul
    have hsq5 : (5 / R ^ 3) ^ 2 = 25 / R ^ 6 := by
      field_simp
      ring
    rw [hsq5] at hsq
    have hstep : R * (R + 9792) *
        ((((Z0 ^ 2 + R * Z1 ^ 2) / R ^ 4) ^ 2 + R * F ^ 2) / R ^ 4) ^ 2 ≤
        R * (R + 9792) * (25 / R ^ 6) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hrewrite : R * (R + 9792) * (25 / R ^ 6) = 25 * (R + 9792) / R ^ 5 := by
      field_simp
    rw [hrewrite] at hstep
    exact lt_of_le_of_lt hstep (sourceScalarPole_le_seventeen hR)

/-! ## 4. The exclusion of negative odd orders from a square denominator -/

/-- **A square reduced denominator excludes negative odd orders.**  If the
denominator of `q` is a perfect square, every prime dividing it does so to an
even power, hence the `p`-adic valuation of `q` is either nonnegative or a
negative *even* integer.  This is the converse of
`Quartic.even_multiplicity_den_of_no_negativeOdd` and is the manuscript's step
"the reduced denominator of `b_s` is a square, so at every prime outside
`{2,3,17}` the valuation of `b_s` is even". -/
theorem sourceNot_negativeOdd_of_den_square {q : ℚ} {k : ℕ} (hk : q.den = k ^ 2)
    {p : ℕ} [hp : Fact p.Prime] :
    ¬ (padicValRat p q < 0 ∧ Odd (padicValRat p q)) := by
  have hp' : p.Prime := hp.out
  have hden0 : q.den ≠ 0 := q.den_pos.ne'
  have hmult : multiplicity p q.den = 2 * multiplicity p k := by
    rw [hk]
    have hpow := multiplicity_pow (α := ℕ) hp'.prime (a := k) (k := 2)
    rw [hpow]
  rintro ⟨_hneg, hodd⟩
  have hv := padicValRat.multiplicity_sub_multiplicity (p := p) (q := q)
  -- a negative valuation forces the prime into the denominator
  have hm : multiplicity p q.den ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero, sub_zero] at hv
    have hnn : (0 : ℤ) ≤ (multiplicity (p : ℤ) q.num : ℤ) := by
      exact_mod_cast Nat.zero_le _
    omega
  have hpdvd : p ∣ q.den := (dvd_iff_multiplicity_ne_zero hden0).mpr hm
  -- hence the prime does not divide the reduced numerator
  have hnotdvd : ¬ p ∣ q.num.natAbs := by
    intro hpd
    have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpd hpdvd
    rw [Rat.reduced q] at h1
    exact hp'.not_dvd_one h1
  have hnotdvdZ : ¬ (p : ℤ) ∣ q.num := by
    intro hd
    exact hnotdvd ((Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := q.num)).mpr hd)
  have hnumzero : multiplicity (p : ℤ) q.num = 0 :=
    multiplicity_eq_zero_of_not_dvd hnotdvdZ
  -- so the valuation is minus an even multiplicity
  have hval : padicValRat p q = -(2 * (multiplicity p k : ℤ)) := by
    rw [hv, hnumzero, hmult]
    push_cast
    ring
  obtain ⟨c, hc⟩ := hodd
  omega

/-- **Admissibility from a square reduced denominator.**  The whole list of
`SourcePoleAdmissible` conditions except the negative-odd-order exclusion is
taken as data; the exclusion follows from the reduced denominator being a
perfect square. -/
theorem sourcePoleAdmissible_of_square_den {b : ℚ} (h0 : 0 < b) (h17 : b < 17)
    (hs2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hs3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hs17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) {k : ℕ} (hk : b.den = k ^ 2) :
    SourcePoleAdmissible b :=
  { b_pos := h0
    b_lt := h17
    b_sq_two := hs2
    b_sq_three := hs3
    b_sq_seventeen := hs17
    val_two := hv2
    val_three := hv3
    val_seventeen := hv17
    val_excl := fun _ _ _ _ _ => sourceNot_negativeOdd_of_den_square hk }

/-! ## 5. The prepared scalar pole input is admissible -/

/-- **The scalar pole input of the finite preparation is admissible.**  This
supplies the `SourcePoleAdmissible` clause for the pole `b_s = R_s(R_s+9792)W_s²`
of the source's *Simultaneous completeness* section from the packet
`SourceScalarPreparedData`, using the square reduced denominator for the
negative-odd-order exclusion. -/
theorem sourceScalarPoleInput_admissible {N : ℕ} {z : ℤ} (D : SourceScalarPreparedData N z) :
    SourcePoleAdmissible (sourceScalarPoleInput N z D.W) := by
  obtain ⟨k, hk⟩ := D.poleInput_den_square
  exact sourcePoleAdmissible_of_square_den D.poleInput_pos D.poleInput_lt
    D.poleInput_square_two D.poleInput_square_three D.poleInput_square_seventeen
    D.poleInput_val_two D.poleInput_val_three D.poleInput_val_seventeen hk

/-! ## 6. The constructed pole at coordinate `170` -/

/-- **The real size of the constructed pole at coordinate `170`.**  Reading
rows `119`, `113` and `106` as the source's two norm equations and the pole
definition, the real bounds on the node coordinates and on `F` give
`0 < x170 < 17` at the circuit scale `R = c·x183`. -/
theorem scalarCircuitPole_real_size {c : ℚ} {x : Fin 258 → ℚ} {F : ℚ}
    (hR : 10 ≤ c * scX183 c x) (h167 : |scX167 x| ≤ 1) (h168 : |scX168 x| ≤ 1)
    (hF0 : F ≠ 0) (hF : |F| ≤ 1 / 7) (hFsq : scX176 x = F ^ 2) :
    0 < scalarCircuitAssign c x 170 ∧ scalarCircuitAssign c x 170 < 17 := by
  have h175 := scX175_eq_scalarNorm (c := c) x
  have h177 := scX177_eq_scalarNorm (c := c) x
  have h170 := scX170_eq_scalarPole (c := c) x
  have hW : scX177 c x =
      (((scX167 x ^ 2 + (c * scX183 c x) * scX168 x ^ 2) /
        (c * scX183 c x) ^ 4) ^ 2 + (c * scX183 c x) * F ^ 2) /
        (c * scX183 c x) ^ 4 := by
    rw [h177, h175, hFsq]
  obtain ⟨hpos, hlt⟩ := sourceScalarPole_real_size (R := c * scX183 c x)
    (Z0 := scX167 x) (Z1 := scX168 x) (F := F) (W := scX177 c x)
    hR h167 h168 hF0 hF hW
  rw [scalarCircuitAssign_170, h170]
  exact ⟨hpos, hlt⟩

/-- **Admissibility of the constructed pole at coordinate `170`.**  The real
size is derived from the reference bounds; the local square classes and the
three valuation bounds at `2, 3, 17` are the arithmetic preparation data, and
the negative-odd-order exclusion follows from the square reduced denominator. -/
theorem scalarCircuitPole_admissible_of_data {c : ℚ} {x : Fin 258 → ℚ} {F : ℚ}
    (hR : 10 ≤ c * scX183 c x) (h167 : |scX167 x| ≤ 1) (h168 : |scX168 x| ≤ 1)
    (hF0 : F ≠ 0) (hF : |F| ≤ 1 / 7) (hFsq : scX176 x = F ^ 2)
    (hs2 : IsSquare (algebraMap ℚ (Padic 2) (scX170 c x)))
    (hs3 : IsSquare (algebraMap ℚ (Padic 3) (scX170 c x)))
    (hs17 : IsSquare (algebraMap ℚ (Padic 17) (scX170 c x)))
    (hv2 : 3 ≤ padicValRat 2 (scX170 c x))
    (hv3 : 1 ≤ padicValRat 3 (scX170 c x))
    (hv17 : 2 ≤ padicValRat 17 (scX170 c x)) {k : ℕ} (hk : (scX170 c x).den = k ^ 2) :
    SourcePoleAdmissible (scalarCircuitAssign c x 170) := by
  obtain ⟨hpos, hlt⟩ := scalarCircuitPole_real_size hR h167 h168 hF0 hF hFsq
  rw [scalarCircuitAssign_170] at hpos hlt ⊢
  exact sourcePoleAdmissible_of_square_den hpos hlt hs2 hs3 hs17 hv2 hv3 hv17 hk

/-- **Admissibility of the constructed pole from the finite scalar packet.**
Once the constructed pole is identified with the source's pole input
`b_s = R_s(R_s+9792)W_s²`, the packet `SourceScalarPreparedData` makes it
admissible.  This is the exact clause carried by
`SourceRowsCompleteBeforeContactInput`. -/
theorem scalarCircuitPole_admissible_of_prepared {N : ℕ} {z : ℤ} {c : ℚ}
    {x : Fin 258 → ℚ} (D : SourceScalarPreparedData N z)
    (hbridge : scalarCircuitAssign c x 170 = sourceScalarPoleInput N z D.W) :
    SourcePoleAdmissible (scalarCircuitAssign c x 170) := by
  rw [hbridge]
  exact sourceScalarPoleInput_admissible D

/-- The pole coordinate of the filled assignment is the graph value, so the
bridge hypothesis can also be given at `scX170`. -/
theorem scalarCircuitPole_admissible_of_prepared' {N : ℕ} {z : ℤ} {c : ℚ}
    {x : Fin 258 → ℚ} (D : SourceScalarPreparedData N z)
    (hbridge : scX170 c x = sourceScalarPoleInput N z D.W) :
    SourcePoleAdmissible (scalarCircuitAssign c x 170) :=
  scalarCircuitPole_admissible_of_prepared D (by rw [scalarCircuitAssign_170, hbridge])

/-- **Unconditional scalar preparation of the pole.**  For every integer input
the source's scalar pole input `b_s = R_s(R_s+9792)W_s²` is admissible: the
finite packet is produced by `sourceScalarWitnessPreparation_of_int` with no
hypothesis at all. -/
theorem sourceScalarPoleInput_admissible_of_int (N : ℕ) (hN : 1 ≤ N) (z : ℤ) :
    SourcePoleAdmissible
      (sourceScalarPoleInput N z (sourceScalarWitnessPreparation_of_int N hN z).W) :=
  sourceScalarPoleInput_admissible _

/-- **The two scalar clauses of `SourceRowsCompleteBeforeContactInput`.**
Given the geometric bridge identifying the constructed pole at coordinate `170`
with the admissible scalar pole input, and the primitive nonvanishing domain
data, both scalar clauses of the weakened witness requirement hold:

* `ScalarCircuitSideConditions` — derived from `c ≠ 0`, `c·x183 ≠ 0`, and the
  three determinant/gauge nonvanishing conditions;
* `SourcePoleAdmissible (scalarCircuitAssign c x 170)` — derived from the
  finite scalar packet and the square reduced denominator. -/
theorem sourceScalarCircuit_clauses {N : ℕ} {z : ℤ} {c : ℚ} {x : Fin 258 → ℚ}
    (D : SourceScalarPreparedData N z) (hc : c ≠ 0) (hR : c * scX183 c x ≠ 0)
    (hguard : scGuardDet x ≠ 0) (hnode : scNodeDet x ≠ 0)
    (hgauge : scGuardA x * scGuardP x + scGuardB x * scGuardQ x ≠ 0)
    (hbridge : scX170 c x = sourceScalarPoleInput N z D.W) :
    SourcePoleAdmissible (scalarCircuitAssign c x 170) ∧
      ScalarCircuitSideConditions c x :=
  ⟨scalarCircuitPole_admissible_of_prepared' D hbridge,
    scalarCircuitSideConditions_of_domain hc hR hguard hnode hgauge⟩

/-- The same pair of scalar clauses for the exact v45 parameter `149^9682`,
with the finite scalar packet produced unconditionally. -/
theorem sourceScalarCircuit_clauses_parameter {z : ℤ} {x : Fin 258 → ℚ}
    (hc : (parameter : ℚ) ≠ 0)
    (hR : (parameter : ℚ) * scX183 (parameter : ℚ) x ≠ 0)
    (hguard : scGuardDet x ≠ 0) (hnode : scNodeDet x ≠ 0)
    (hgauge : scGuardA x * scGuardP x + scGuardB x * scGuardQ x ≠ 0)
    (hbridge : scX170 (parameter : ℚ) x =
      sourceScalarPoleInput 9682 z
        (sourceScalarWitnessPreparation_of_int 9682 (by norm_num) z).W) :
    SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) x 170) ∧
      ScalarCircuitSideConditions (parameter : ℚ) x :=
  sourceScalarCircuit_clauses _ hc hR hguard hnode hgauge hbridge


end

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
