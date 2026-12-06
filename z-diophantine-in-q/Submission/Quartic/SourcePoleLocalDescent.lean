/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePoleDescentToPreparation

/-!
# Local solubility of the two source pole coverings

## What this file does

`Quartic.SourcePoleDescentToPreparation` reduced the manuscript's
`lem:original-seven-simultaneous-realization` to the existence of two rational
points, one on `E_n : y² = x (x - n)(x + 3n)` with abscissa in the square class
of `B = 17 b` and one on `E_{nθ}` with abscissa in the class of `B s²`.  The
points themselves are produced in the source by a `2`-descent (Kummer map)
argument whose *local* input is a set of square-class conditions, and whose
global output is a rational point.

This file isolates the local half, which is elementary and unconditional, and
proves it as a statement about the **two-covering spaces** themselves: for a
descent class `(a, c)` in `ℚ^{×}/ℚ^{×2}`, the covering of
`E_l : y² = x (x - l)(x + 3l)` is the pair of equations

* `a u² - c v² = 4 l` (the conic of the `2`-covering), and
* `w² = a c (a u² - 3 l)` (the quadratic condition),

in the two descent coordinates `x + 3 l = a u²`, `x - l = c v²` of a point of
`E_l`.  `sourcePoleTwoCovering a c l` is the assertion that this system has a
point over the base field, and `sourcePoleTwoCovering_iff_classPoint` is the
exact dictionary with points of `E_l` whose descent coordinates have classes
`a`, `c`.

The results are:

* **Archimedean place** (`sourcePoleTwoCovering_real`): for `a > 0`, `c > 0`,
  `l > 0` the covering is soluble over `ℝ`, unconditionally and with an explicit
  witness `(√((c + 4l)/a), 1, √(a c (c + l)))`.  Since the source classes are
  positive (`B = 17 b > 0`, `θ > 0`, and the curve parameters `n`, `nθ` are
  positive), the real place is never an obstruction.
* **Finite places away from `6 l`** (`sourcePoleTwoCovering_padic_valuation_even`):
  if `p ∤ 6 l` is a prime and the covering at `(a, c)` has a point over `ℚ_p`,
  then `v_p a` and `v_p c` are **even**.  Equivalently
  (`sourcePoleTwoCovering_padic_not`): a class with odd `p`-valuation is *not*
  locally soluble at `p`.  This is exactly the source's prime-factor condition:
  the support of the squarefree representative `β` of `B` has to be contained in
  the support of `l` together with `{2, 3}` — every `p | β` must divide `l`
  (`sourcePoleTwoCovering_betaOne_dvd_l`).  The proof is a `p`-adic valuation
  case analysis on the dictionary point: for `v_p x` negative, zero and
  positive, the three `p`-adic orders `v_p x`, `v_p(x - l)`, `v_p(x + 3 l)`
  have a constrained parity pattern.
* Concrete instances (`sourcePoleTwoCovering_seventeen_not`, `..._hundred` etc.)
  show that the obstruction is not vacuous: the source class `(17, 1)` on
  `E₁` has no `ℚ₁₇`-point.

The remaining gap to the manuscript's lemma is therefore precisely the
**positive** finite-place input (local solubility at the primes dividing `2`, `3`
and `l`, i.e. the quadratic-symbol conditions that the source establishes by
quotient-valuation computations); the archimedean place and all primes away from
`6 l` are settled here, and the latter are settled in the direction that the
source actually uses them.
-/

namespace Quartic

/-! ## §1. The two-covering space and its dictionary with points of `E_l` -/

variable {K : Type*} [Field K]

/-- The `2`-covering of the source family `E_l : y² = x (x - l)(x + 3l)` at the
descent class `(a, c)`, written in the descent coordinates
`x + 3 l = a u²`, `x - l = c v²`: a triple `(u, v, w)` of nonzero elements with
`a u² - c v² = 4 l` and `w² = a c (a u² - 3 l)`. -/
def sourcePoleTwoCovering (a c l : K) : Prop :=
  ∃ u v w : K, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    a * u ^ 2 - c * v ^ 2 = 4 * l ∧ w ^ 2 = a * c * (a * u ^ 2 - 3 * l)

/-- A point of `E_l : y² = x (x - l)(x + 3l)`, non-`2`-torsion, whose descent
coordinate `x - l` lies in the square class of `c` and whose descent coordinate
`x + 3l` lies in the square class of `a`. -/
def sourcePoleClassPoint (a c l : K) : Prop :=
  ∃ x y u v : K, y ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
    y ^ 2 = x * (x - l) * (x + 3 * l) ∧ x - l = c * v ^ 2 ∧ x + 3 * l = a * u ^ 2

/-- **Dictionary.**  The covering space is soluble over `K` exactly when `E_l`
carries a non-`2`-torsion `K`-point whose descent coordinates `x - l`,
`x + 3l` have square classes `c`, `a`.  The two directions are the classical
`s ↦ (x, y) = (a u² - 3l, u v w)` and `(x, y) ↦ (u, v, w) = (u, v, y / (u v))`. -/
theorem sourcePoleTwoCovering_iff_classPoint (a c l : K) :
    sourcePoleTwoCovering a c l ↔ sourcePoleClassPoint a c l := by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hconic, hquad⟩
    have h4 : a * u ^ 2 - 3 * l - l = c * v ^ 2 := by linear_combination hconic
    refine ⟨a * u ^ 2 - 3 * l, u * v * w, u, v, ?_, hu, hv, ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero hu hv) hw
    · rw [mul_pow, mul_pow, hquad, h4]; ring
    · linear_combination hconic
    · ring
  · rintro ⟨x, y, u, v, hy, hu, hv, hcurve, hxl, hx3l⟩
    have huv : u * v ≠ 0 := mul_ne_zero hu hv
    refine ⟨u, v, y / (u * v), hu, hv, div_ne_zero hy huv, ?_, ?_⟩
    · have h1 : a * u ^ 2 = x + 3 * l := hx3l.symm
      have h2 : c * v ^ 2 = x - l := hxl.symm
      rw [h1, h2]; ring
    · have hx : x = a * u ^ 2 - 3 * l := by linear_combination hx3l
      have hkey : y ^ 2 = a * c * (a * u ^ 2 - 3 * l) * (u * v) ^ 2 := by
        rw [hcurve, hxl, hx3l, hx]; ring
      rw [div_pow, hkey]
      exact mul_div_cancel_right₀ _ (pow_ne_zero 2 huv)

/-- The covering space over `ℚ` for the class `(B, 1)` is exactly the project's
`sourcePoleBetaOnePoint`: the point whose `x - l` is a nonzero square and whose
`x + 3l` is `B` times a nonzero square. -/
theorem sourcePoleBetaOnePoint_iff_twoCovering (B l : ℚ) :
    sourcePoleBetaOnePoint B l ↔ sourcePoleTwoCovering (K := ℚ) B 1 l := by
  rw [sourcePoleTwoCovering_iff_classPoint]
  constructor
  · rintro ⟨x, y, z, w, hy, hz, hw, hcurve, hxl, hx3l⟩
    exact ⟨x, y, w, z, hy, hw, hz, hcurve, by rw [hxl, one_mul], hx3l⟩
  · rintro ⟨x, y, u, v, hy, hu, hv, hcurve, hxl, hx3l⟩
    exact ⟨x, y, v, u, hy, hv, hu, hcurve, by rw [hxl, one_mul], hx3l⟩

/-- Covering solubility is invariant under multiplying the two classes by
nonzero squares (the passage from a squarefree representative to the class it
represents). -/
theorem sourcePoleTwoCovering_mul_sq {a c l : K} (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    sourcePoleTwoCovering (a * s ^ 2) (c * t ^ 2) l ↔ sourcePoleTwoCovering a c l := by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hconic, hquad⟩
    refine ⟨s * u, t * v, w / (s * t), mul_ne_zero hs hu, mul_ne_zero ht hv,
      div_ne_zero hw (mul_ne_zero hs ht), ?_, ?_⟩
    · linear_combination hconic
    · have hst : (s * t) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hs ht)
      have hkey : w ^ 2 = a * c * (a * (s * u) ^ 2 - 3 * l) * (s * t) ^ 2 := by
        rw [hquad]; ring
      rw [div_pow, hkey, mul_div_cancel_right₀ _ hst]
  · rintro ⟨u, v, w, hu, hv, hw, hconic, hquad⟩
    refine ⟨u / s, v / t, s * t * w, div_ne_zero hu hs, div_ne_zero hv ht,
      mul_ne_zero (mul_ne_zero hs ht) hw, ?_, ?_⟩
    · field_simp
      linear_combination hconic
    · have hkey : (s * t * w) ^ 2 = a * c * (a * u ^ 2 - 3 * l) * (s * t) ^ 2 := by
        rw [mul_pow, mul_pow, hquad]; ring
      rw [hkey]
      field_simp

/-- Covering solubility is functorial: a `K`-point pushes forward along any ring
homomorphism, in particular from `ℚ` to `ℚ_p` or to `ℝ`.  So a *global* rational
point of the covering produces a local point at every place. -/
theorem sourcePoleTwoCovering.map {L : Type*} [Field L] (f : K →+* L) {a c l : K}
    (h : sourcePoleTwoCovering a c l) :
    sourcePoleTwoCovering (f a) (f c) (f l) := by
  obtain ⟨u, v, w, hu, hv, hw, hconic, hquad⟩ := h
  refine ⟨f u, f v, f w, (map_ne_zero (f := f)).mpr hu, (map_ne_zero (f := f)).mpr hv,
    (map_ne_zero (f := f)).mpr hw, ?_, ?_⟩
  · have := congrArg f hconic
    simp only [map_sub, map_mul, map_pow, map_ofNat] at this
    simpa using this
  · have := congrArg f hquad
    simp only [map_sub, map_mul, map_pow, map_ofNat] at this
    simpa using this

/-! ## §2. The archimedean place -/

/-- **Real local solubility.**  For positive classes and a positive curve
parameter the covering is soluble over `ℝ`; the witness is
`(√((c + 4l)/a), 1, √(a c (c + l)))`. -/
theorem sourcePoleTwoCovering_real {a c l : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) :
    sourcePoleTwoCovering a c l := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have h1 : 0 < (c + 4 * l) / a := div_pos (by linarith) ha
  have h2 : 0 < a * c * (c + l) := by positivity
  refine ⟨Real.sqrt ((c + 4 * l) / a), 1, Real.sqrt (a * c * (c + l)),
    (Real.sqrt_pos.2 h1).ne', one_ne_zero, (Real.sqrt_pos.2 h2).ne', ?_, ?_⟩
  · rw [Real.sq_sqrt (le_of_lt h1), one_pow, mul_one]
    field_simp
    ring
  · rw [Real.sq_sqrt (le_of_lt h2)]
    have hsq : a * (Real.sqrt ((c + 4 * l) / a)) ^ 2 = c + 4 * l := by
      rw [Real.sq_sqrt (le_of_lt h1)]
      field_simp
    rw [hsq]
    ring

/-- Real local solubility of the covering in the point form of `E_l`. -/
theorem sourcePoleClassPoint_real {a c l : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) :
    sourcePoleClassPoint a c l :=
  (sourcePoleTwoCovering_iff_classPoint a c l).mp (sourcePoleTwoCovering_real ha hc hl)

/-- Real local solubility for the source's own class `(B, 1)` with `B = 17 b > 0`
and a positive curve parameter (`l = n` or `l = n θ`). -/
theorem sourcePoleTwoCovering_real_seventeen_mul {b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    sourcePoleTwoCovering (17 * b) 1 l :=
  sourcePoleTwoCovering_real (by positivity) one_pos hl

/-! ## §3. Finite places away from `6 l`: the prime-factor obstruction

The remaining three sections prove that a point of the covering at `(a, c)` over
`ℚ_p`, for `p` a prime with `p ∤ 6 l`, forces `v_p a` and `v_p c` to be even.
The mechanism is entirely `p`-adic: writing the dictionary point of `E_l` as
`(x, y)`, the three orders `v_p x`, `v_p(x - l)`, `v_p(x + 3 l)` satisfy
`v_p x + v_p(x - l) + v_p(x + 3 l) = 2 v_p y`, and comparison with the unit
`v_p l = 0` pins down each of them modulo `2`. -/

section Padic

/-- `Even (z - 2 w)` whenever `z` is even. -/
theorem sourceEven_sub_two_mul {z w : ℤ} (h : Even z) : Even (z - 2 * w) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k - w, by omega⟩

/-- Negation preserves the `p`-adic order. -/
theorem sourcePadic_valuation_neg {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    (-x).valuation = x.valuation := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · have hm : (-1 : ℚ_[p]) ≠ 0 := by norm_num
    have hv1 : (-1 : ℚ_[p]).valuation = 0 := by
      rw [show (-1 : ℚ_[p]) = ((-1 : ℚ) : ℚ_[p]) by norm_num,
        Padic.valuation_ratCast, padicValRat.neg, padicValRat.one]
    have h := Padic.valuation_mul (x := (-1 : ℚ_[p])) (y := x) hm hx
    rw [hv1, zero_add, neg_one_mul] at h
    exact h

/-- Adding a term of strictly larger `p`-adic order does not change the order. -/
theorem sourcePadic_valuation_add_eq_of_lt {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x.valuation < y.valuation) :
    (x + y).valuation = x.valuation := by
  have hmv : ∀ z : ℚ_[p], z ≠ 0 → Padic.mulValuation z = WithZero.exp (-z.valuation) := by
    intro z hz
    rw [Padic.mulValuation_toFun, if_neg hz]
  have hlt : Padic.mulValuation y < Padic.mulValuation x := by
    rw [hmv y hy, hmv x hx, WithZero.exp_lt_exp]
    omega
  have hsum : Padic.mulValuation (x + y) = Padic.mulValuation x :=
    Valuation.map_add_eq_of_lt_left (v := Padic.mulValuation) hlt
  have hsum0 : x + y ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hsum
    have hne : Padic.mulValuation x ≠ 0 := by
      rw [hmv x hx]
      exact (WithZero.exp_pos (a := -x.valuation)).ne'
    exact hne hsum.symm
  have hEq : WithZero.exp (-(x + y).valuation) = WithZero.exp (-x.valuation) := by
    rw [← hmv (x + y) hsum0, ← hmv x hx]
    exact hsum
  have h1 : -(x + y).valuation ≤ -x.valuation := WithZero.exp_le_exp.mp hEq.le
  have h2 : -x.valuation ≤ -(x + y).valuation := WithZero.exp_le_exp.mp hEq.ge
  omega

/-- Adding a rational unit of order `0` to an element of positive order keeps
order `0`. -/
theorem sourcePadic_valuation_add_unit_of_pos {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} {w : ℚ}
    (hx : x ≠ 0) (hw : w ≠ 0) (hwv : (((w : ℚ)) : ℚ_[p]).valuation = 0)
    (hpos : 0 < x.valuation) : (x + (((w : ℚ)) : ℚ_[p])).valuation = 0 := by
  have hwK : (((w : ℚ)) : ℚ_[p]) ≠ 0 := by simpa using hw
  have h := sourcePadic_valuation_add_eq_of_lt (x := (((w : ℚ)) : ℚ_[p])) (y := x) hwK hx
    (by rw [hwv]; exact hpos)
  rw [add_comm] at h
  rw [h, hwv]

/-- Adding a rational unit of order `0` to an element of negative order keeps the
(negative) order. -/
theorem sourcePadic_valuation_add_unit_of_neg {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} {w : ℚ}
    (hx : x ≠ 0) (hw : w ≠ 0) (hwv : (((w : ℚ)) : ℚ_[p]).valuation = 0)
    (hneg : x.valuation < 0) : (x + (((w : ℚ)) : ℚ_[p])).valuation = x.valuation :=
  sourcePadic_valuation_add_eq_of_lt hx (by simpa using hw) (by rw [hwv]; exact hneg)

/-- `v_p 4 = 0` for `p ≠ 2`. -/
theorem sourcePadicValRat_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    padicValRat p (4 : ℚ) = 0 := by
  have h2 : padicValRat p (2 : ℚ) = 0 := sourcePadicValRat_prime_eq_zero (n := 2)
    (by decide) hp2.symm
  have h4 : (4 : ℚ) = 2 * 2 := by norm_num
  rw [h4, padicValRat.mul (by norm_num) (by norm_num), h2]
  ring

/-- `v_p 3 = 0` for `p ≠ 3`. -/
theorem sourcePadicValRat_three {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    padicValRat p (3 : ℚ) = 0 :=
  sourcePadicValRat_prime_eq_zero (n := 3) (by decide) hp3.symm

/-- **Prime-factor obstruction at a finite place.**  Let `p ≠ 2, 3` be a prime
with `v_p l = 0` (so `p` does not divide `l`).  If `E_l` carries a `ℚ_p`-point,
non-`2`-torsion, whose descent coordinates have square classes `c`, `a`, then
`v_p a` and `v_p c` are both even. -/
theorem sourcePoleClassPoint_padic_valuation_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {a c l : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) (hl0 : l ≠ 0)
    (hl : padicValRat p l = 0)
    (h : sourcePoleClassPoint (K := ℚ_[p]) (a : ℚ_[p]) (c : ℚ_[p]) (l : ℚ_[p])) :
    Even (padicValRat p a) ∧ Even (padicValRat p c) := by
  obtain ⟨x, y, u, v, hy, hu, hv, hcurve, hxl, hx3l⟩ := h
  have haK : (((a : ℚ)) : ℚ_[p]) ≠ 0 := by simpa using ha
  have hcK : (((c : ℚ)) : ℚ_[p]) ≠ 0 := by simpa using hc
  have hlK : (((l : ℚ)) : ℚ_[p]) ≠ 0 := by simpa using hl0
  -- the two descent coordinates as elements of `ℚ_[p]`
  have hX0 : x - (l : ℚ_[p]) ≠ 0 := by
    rw [hxl]; exact mul_ne_zero hcK (pow_ne_zero 2 hv)
  have hZ0 : x + 3 * (l : ℚ_[p]) ≠ 0 := by
    rw [hx3l]; exact mul_ne_zero haK (pow_ne_zero 2 hu)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_mul] at hcurve
    exact hy (by simpa [pow_two] using hcurve.symm)
  -- orders of the descent coordinates
  have hvalX : (x - (l : ℚ_[p])).valuation = padicValRat p c + 2 * v.valuation := by
    rw [hxl, Padic.valuation_mul hcK (pow_ne_zero 2 hv), Padic.valuation_pow,
      Padic.valuation_ratCast]
    norm_num
  have hvalZ : (x + 3 * (l : ℚ_[p])).valuation = padicValRat p a + 2 * u.valuation := by
    rw [hx3l, Padic.valuation_mul haK (pow_ne_zero 2 hu), Padic.valuation_pow,
      Padic.valuation_ratCast]
    norm_num
  -- the product relation `y² = x (x - l)(x + 3l)`
  have hkey : 2 * y.valuation = x.valuation + (x - (l : ℚ_[p])).valuation
      + (x + 3 * (l : ℚ_[p])).valuation := by
    have hpy : (y ^ 2).valuation = 2 * y.valuation := by
      rw [pow_two, Padic.valuation_mul hy hy]; ring
    rw [← hpy, hcurve, Padic.valuation_mul (mul_ne_zero hx0 hX0) hZ0,
      Padic.valuation_mul hx0 hX0]
  -- rational units at `p`
  have hnegl : (((-l : ℚ)) : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_ratCast, padicValRat.neg, hl]
  have h3l : (((3 * l : ℚ)) : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_ratCast, padicValRat.mul (by norm_num) hl0, sourcePadicValRat_three hp3,
      zero_add, hl]
  have h4l : (((4 * l : ℚ)) : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_ratCast, padicValRat.mul (by norm_num) hl0, sourcePadicValRat_four hp2,
      zero_add, hl]
  have hnegl_ne : (-l : ℚ) ≠ 0 := neg_ne_zero.mpr hl0
  have h3l_ne : (3 * l : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hl0
  have h4l_ne : (4 * l : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hl0
  -- `x - l` and `x + 3l` written as `x` plus a rational unit
  have hXeq : x + (((-l : ℚ)) : ℚ_[p]) = x - (l : ℚ_[p]) := by push_cast; ring
  have hZeq : x + (((3 * l : ℚ)) : ℚ_[p]) = x + 3 * (l : ℚ_[p]) := by push_cast; ring
  have hmain : Even (x - (l : ℚ_[p])).valuation ∧ Even (x + 3 * (l : ℚ_[p])).valuation := by
    rcases lt_trichotomy x.valuation 0 with hvx | hvx | hvx
    · -- negative order at `x`: both descent coordinates have order `v_p x`
      have hXv : (x - (l : ℚ_[p])).valuation = x.valuation := by
        rw [← hXeq]
        exact sourcePadic_valuation_add_unit_of_neg hx0 hnegl_ne hnegl hvx
      have hZv : (x + 3 * (l : ℚ_[p])).valuation = x.valuation := by
        rw [← hZeq]
        exact sourcePadic_valuation_add_unit_of_neg hx0 h3l_ne h3l hvx
      have hthree : 2 * y.valuation = 3 * x.valuation := by
        rw [hkey, hXv, hZv]; ring
      have heven : Even x.valuation := by
        refine ⟨y.valuation - x.valuation, ?_⟩
        omega
      exact ⟨by rw [hXv]; exact heven, by rw [hZv]; exact heven⟩
    · -- zero order at `x`: both descent coordinates have nonnegative order and
      -- cannot both be odd, because then `4 l = (x + 3l) - (x - l)` would have
      -- positive order.
      have hXnn : 0 ≤ (x - (l : ℚ_[p])).valuation := by
        have hne : x + (((-l : ℚ)) : ℚ_[p]) ≠ 0 := by rw [hXeq]; exact hX0
        have hle := Padic.le_valuation_add hne (x := x) (y := (((-l : ℚ)) : ℚ_[p]))
        rw [hnegl, hvx, min_self] at hle
        rw [← hXeq]
        exact hle
      have hZnn : 0 ≤ (x + 3 * (l : ℚ_[p])).valuation := by
        have hne : x + (((3 * l : ℚ)) : ℚ_[p]) ≠ 0 := by rw [hZeq]; exact hZ0
        have hle := Padic.le_valuation_add hne (x := x) (y := (((3 * l : ℚ)) : ℚ_[p]))
        rw [h3l, hvx, min_self] at hle
        rw [← hZeq]
        exact hle
      have hnotodd : ¬ (Odd (x - (l : ℚ_[p])).valuation ∧ Odd (x + 3 * (l : ℚ_[p])).valuation) := by
        rintro ⟨ho1, ho2⟩
        have h1 : 1 ≤ (x - (l : ℚ_[p])).valuation := by obtain ⟨k, hk⟩ := ho1; omega
        have h2 : 1 ≤ (x + 3 * (l : ℚ_[p])).valuation := by obtain ⟨k, hk⟩ := ho2; omega
        have hsplit : (x + 3 * (l : ℚ_[p])) + (-(x - (l : ℚ_[p]))) = (((4 * l : ℚ)) : ℚ_[p]) := by
          push_cast; ring
        have hne : (x + 3 * (l : ℚ_[p])) + (-(x - (l : ℚ_[p]))) ≠ 0 := by
          rw [hsplit]; simpa using h4l_ne
        have hle := Padic.le_valuation_add hne (x := x + 3 * (l : ℚ_[p]))
          (y := -(x - (l : ℚ_[p])))
        rw [sourcePadic_valuation_neg, hsplit, h4l] at hle
        have hmin : 1 ≤ min (x + 3 * (l : ℚ_[p])).valuation (x - (l : ℚ_[p])).valuation :=
          le_min h2 h1
        omega
      have hkey' : 2 * y.valuation
          = (x - (l : ℚ_[p])).valuation + (x + 3 * (l : ℚ_[p])).valuation := by
        rw [hkey, hvx]; ring
      rcases Int.even_or_odd (x - (l : ℚ_[p])).valuation with heX | hoX
      · obtain ⟨k, hk⟩ := heX
        exact ⟨⟨k, hk⟩, ⟨y.valuation - k, by omega⟩⟩
      · exfalso
        obtain ⟨k, hk⟩ := hoX
        have hoZ : Odd (x + 3 * (l : ℚ_[p])).valuation :=
          ⟨y.valuation - k - 1, by omega⟩
        exact hnotodd ⟨⟨k, hk⟩, hoZ⟩
    · -- positive order at `x`: both descent coordinates are units
      have hXv : (x - (l : ℚ_[p])).valuation = 0 := by
        rw [← hXeq]
        exact sourcePadic_valuation_add_unit_of_pos hx0 hnegl_ne hnegl hvx
      have hZv : (x + 3 * (l : ℚ_[p])).valuation = 0 := by
        rw [← hZeq]
        exact sourcePadic_valuation_add_unit_of_pos hx0 h3l_ne h3l hvx
      exact ⟨by rw [hXv]; exact ⟨0, by ring⟩, by rw [hZv]; exact ⟨0, by ring⟩⟩
  have hpvr_a : padicValRat p a = (x + 3 * (l : ℚ_[p])).valuation - 2 * u.valuation := by
    rw [hvalZ]; ring
  have hpvr_c : padicValRat p c = (x - (l : ℚ_[p])).valuation - 2 * v.valuation := by
    rw [hvalX]; ring
  exact ⟨by rw [hpvr_a]; exact sourceEven_sub_two_mul hmain.2,
    by rw [hpvr_c]; exact sourceEven_sub_two_mul hmain.1⟩

/-- **Prime-factor obstruction for the covering space.**  A point of the covering
of `E_l` at the class `(a, c)` over `ℚ_p`, with `p ∤ 6 l`, forces `v_p a` and
`v_p c` to be even. -/
theorem sourcePoleTwoCovering_padic_valuation_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {a c l : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) (hl0 : l ≠ 0)
    (hl : padicValRat p l = 0)
    (h : sourcePoleTwoCovering (K := ℚ_[p]) (a : ℚ_[p]) (c : ℚ_[p]) (l : ℚ_[p])) :
    Even (padicValRat p a) ∧ Even (padicValRat p c) :=
  sourcePoleClassPoint_padic_valuation_even hp2 hp3 ha hc hl0 hl
    ((sourcePoleTwoCovering_iff_classPoint _ _ _).mp h)

/-- **No local solubility at a prime of odd class valuation.**  If `v_p a` is odd
and `p ∤ 6 l`, then the covering at `(a, c)` has no `ℚ_p`-point: the class is not
locally soluble at `p`. -/
theorem sourcePoleTwoCovering_padic_not {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {a c l : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) (hl0 : l ≠ 0) (hl : padicValRat p l = 0)
    (hodd : Odd (padicValRat p a)) :
    ¬ sourcePoleTwoCovering (K := ℚ_[p]) (a : ℚ_[p]) (c : ℚ_[p]) (l : ℚ_[p]) := by
  intro h
  obtain ⟨he, -⟩ := sourcePoleTwoCovering_padic_valuation_even hp2 hp3 ha hc hl0 hl h
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := he
  omega

/-- **The prime-factor condition of the source.**  For the source class `(B, 1)`
on `E_l`, every prime `p ≠ 2, 3` at which `B` has odd order must divide `l`:
otherwise there is no `ℚ_p`-point, so the class would fail local solubility at `p`.
This is the local statement behind the source's "the primes of `β` divide `l`"
bookkeeping. -/
theorem sourcePoleTwoCovering_betaOne_dvd_l {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {B l : ℚ} (hB : B ≠ 0) (hl0 : l ≠ 0) (hodd : Odd (padicValRat p B))
    (h : sourcePoleTwoCovering (K := ℚ_[p]) (B : ℚ_[p]) 1 (l : ℚ_[p])) :
    padicValRat p l ≠ 0 := by
  intro hl
  exact sourcePoleTwoCovering_padic_not hp2 hp3 hB one_ne_zero hl0 hl hodd h

/-- The same statement for the source's actual class `(17 b, 1)`: a prime
`p ∉ {2, 3, 17}` of odd `b`-order must divide the curve parameter `l`. -/
theorem sourcePoleTwoCovering_seventeen_mul_padic_not {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp17 : p ≠ 17) {b l : ℚ} (hb : b ≠ 0) (hl0 : l ≠ 0)
    (hl : padicValRat p l = 0) (hbodd : Odd (padicValRat p b)) :
    ¬ sourcePoleTwoCovering (K := ℚ_[p]) ((17 : ℚ) * b : ℚ_[p]) 1 (l : ℚ_[p]) := by
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (n := 17) (by decide) hp17.symm
  have hB0 : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hBodd : Odd (padicValRat p ((17 : ℚ) * b)) := by
    rw [padicValRat.mul (by norm_num) hb, h17, zero_add]
    exact hbodd
  intro h
  exact sourcePoleTwoCovering_padic_not hp2 hp3 hB0 one_ne_zero hl0 hl hBodd (by
    simpa using h)

set_option linter.concreteInstances false in
/-- Concrete instance: the source class `(17, 1)` on `E₁` has **no** `ℚ₁₇`-point,
so it is not locally soluble at `17`.  This is the obstruction that forces the
source to move to the curve parameter `l = B h` (a multiple of the primes of the
class). -/
theorem sourcePoleTwoCovering_seventeen_one_not [Fact (Nat.Prime 17)] :
    ¬ sourcePoleTwoCovering (K := ℚ_[17]) (17 : ℚ_[17]) 1 (1 : ℚ_[17]) := by
  have hval : padicValRat 17 (17 : ℚ) = 1 := by
    change padicValRat 17 ((17 : ℕ) : ℚ) = 1
    rw [padicValRat.of_nat, Nat.Prime.multiplicity_self]
    norm_num
  have hodd : Odd (padicValRat 17 (17 : ℚ)) := ⟨0, by rw [hval]; norm_num⟩
  exact sourcePoleTwoCovering_padic_not (p := 17) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero one_ne_zero (by norm_num) hodd

end Padic

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
