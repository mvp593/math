/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePoleLocalSufficiency
import Quartic.SourcePreparedLocalClasses
import Quartic.SourcePadic
import Quartic.SourcePreparedSquarefreeData

/-!
# The source pole covering at the bad primes: an exact residue (Legendre) criterion

## What this file does

`Quartic.SourcePoleLocalSufficiency` settled the finite-place analysis of the
source pole covering `sourcePoleTwoCovering a c l` in the *easy* direction: if
the two descent classes `a`, `c` are local squares at a prime `p`, the covering
is soluble over `ℚ_p`.  The primes at which the class of `B = 17 b` is **not** a
local square were left open there: at those primes local solubility is governed
by a genuinely arithmetic condition on the curve parameter `l` (a Hilbert-,
respectively Legendre-symbol condition), and the source imposes it under the
phrase *“each is a local square at primes dividing the other”* (`sec:poles`).

This file supplies the missing criterium, in exact form, by elementary
`p`-adic residue calculus:

* **§1–§2, the residue map and the Hensel criterion.**  For an odd prime `p`
  and a `p`-adic number `x` of norm `1`, `x` is a square in `ℚ_p` **iff** its
  residue in `ZMod p` is a square (`sourcePadic_isSquare_iff_toZMod`).  The
  forward direction is elementary; the backward direction is an explicit Hensel
  lift of a mod-`p` square root: if `x ≡ y²` mod `p` then `x / y² ≡ 1` mod `p`
  is a square by the near-one lemma (`sourcePadic_near_one_square`), hence so is
  `x`.  This is the `p`-adic form of "the Legendre symbol `(x | p)` is `1`".
* **§3, primes dividing the twist.**  If `p | l` (to odd order) and the classes
  `a`, `c` are `p`-adic units, then the covering is locally soluble at `p`
  **iff** `a` and `c` are both local squares (`sourcePoleTwoCovering_iff_isSquare_of_dvd_l`).
  The new content is the *necessity*: a `ℚ_p`-point forces both `a` and `c` to
  be squares — the residues of `a`, `c` are extracted from the two covering
  equations after normalising by the common valuation of `u`, `v`.
* **§4, primes dividing the class as well.**  If `p | l` **and** `p | a` (both
  to first order) while `c` is a `p`-adic unit, the criterion becomes the
  Legendre condition `a l ∈ ℚ_p^{×2}` together with `c ∈ ℚ_p^{×2}`
  (`sourcePoleTwoCovering_iff_of_val_one`).  The *sufficiency* here is a new
  local solubility statement: it produces a `ℚ_p`-point for a class `a` that is
  **not** a local square (its valuation is odd), namely by putting the prime
  into one descent coordinate, `v = p`, and solving the conic with
  `u² = (4 l + p²) / a`; the Hensel square inputs are `4 a l / a² = (2 s / a)²`
  and the near-one factors `1 + p²/(4l)`, `1 + p²/l`.  This is exactly the
  situation the source creates by moving to the curve parameter `l = B h`,
  a multiple of the primes of the class `B`.
* **§5, concrete instances and source corollaries.**  At `p = 5` the class `2`
  is a `5`-adic non-residue, so `(2, 1)` on `E₅` has no `ℚ₅`-point
  (`sourcePoleTwoCovering_two_one_five_not`), while `(5, 1)` on `E₅` **does**
  (`sourcePoleTwoCovering_five_one_five`): the class `5` is not a square, but
  `5 · 5 = 25` is.  The source class `(17 b, 1)` is treated in
  `sourcePoleTwoCovering_seventeen_mul_dvd_l_iff` and
  `sourcePoleTwoCovering_seventeen_mul_val_one`.

Nothing here repeats the local-square sufficiency of
`Quartic.SourcePoleLocalSufficiency`: that theorem is used as the backward
direction of the criteria, and every new statement covers the case in which at
least one of the two classes is *not* a local square.

## Not proved here

The passage from local solubility at every place to a rational point (the
restricted-converse / `2`-Selmer rank step) remains the global input of the
source; this file only sharpens the local analysis.
-/

namespace Quartic

/-! Small residue-field computations (kept outside the `p`-adic variable context so
that they are closed propositions). -/

/-- `2` is not a square modulo `5`. -/
theorem sourceZMod_two_not_isSquare : ¬ IsSquare (2 : ZMod 5) := by decide

/-- `3` is not a square modulo `5`. -/
theorem sourceZMod_three_not_isSquare : ¬ IsSquare (3 : ZMod 5) := by decide

variable {p : ℕ} [Fact p.Prime]

/-! ## §1. The residue map on `p`-adic integers and its norm characterisation -/

/-- `Padic.lift` does not depend on the proof of the norm bound. -/
theorem sourcePadicLift_proof_irrel {x : Padic p} (hx hx' : ‖x‖ ≤ 1) :
    Padic.lift x hx = Padic.lift x hx' :=
  PadicInt.ext rfl

/-- `Padic.lift` is multiplicative. -/
theorem sourcePadicLift_mul {x y : Padic p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x * y‖ ≤ 1) :
    Padic.lift x hx * Padic.lift y hy = Padic.lift (x * y) hxy := by
  refine PadicInt.ext ?_
  rw [PadicInt.coe_mul, PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift]

/-- `Padic.lift` is additive. -/
theorem sourcePadicLift_sub {x y : Padic p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ ≤ 1) :
    Padic.lift x hx - Padic.lift y hy = Padic.lift (x - y) h := by
  refine PadicInt.ext ?_
  rw [PadicInt.coe_sub, PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift]

/-- `Padic.lift` is compatible with powers. -/
theorem sourcePadicLift_pow (x : Padic p) (hx : ‖x‖ ≤ 1) (n : ℕ) (h : ‖x ^ n‖ ≤ 1) :
    Padic.lift x hx ^ n = Padic.lift (x ^ n) h := by
  refine PadicInt.ext ?_
  rw [PadicInt.coe_pow, PadicInt.coe_lift, PadicInt.coe_lift]

/-- The residue of a `p`-adic integer vanishes exactly when it is `p`-adically
small, i.e. when it lies in the maximal ideal. -/
theorem sourcePadicInt_toZMod_eq_zero_iff (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

/-- Norm form of `sourcePadicInt_toZMod_eq_zero_iff`. -/
theorem sourcePadic_norm_lt_one_iff_toZMod {x : Padic p} (hx : ‖x‖ ≤ 1) :
    ‖x‖ < 1 ↔ PadicInt.toZMod (Padic.lift x hx) = 0 := by
  rw [sourcePadicInt_toZMod_eq_zero_iff]
  exact Iff.rfl

/-- Congruent `p`-adic units have equal residues. -/
theorem sourcePadic_toZMod_lift_congr {x y : Padic p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ < 1) :
    PadicInt.toZMod (Padic.lift x hx) = PadicInt.toZMod (Padic.lift y hy) := by
  have hsub : ‖x - y‖ ≤ 1 := h.le
  have hzero : PadicInt.toZMod (Padic.lift (x - y) hsub) = 0 :=
    (sourcePadic_norm_lt_one_iff_toZMod hsub).mp h
  have hsplit : Padic.lift x hx - Padic.lift y hy = Padic.lift (x - y) hsub :=
    sourcePadicLift_sub hx hy hsub
  have hdiff : PadicInt.toZMod (Padic.lift x hx) - PadicInt.toZMod (Padic.lift y hy) = 0 := by
    rw [← map_sub, hsplit, hzero]
  exact sub_eq_zero.mp hdiff

/-- The residue map is multiplicative (stated on lifts). -/
theorem sourcePadic_toZMod_lift_mul {x y : Padic p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x * y‖ ≤ 1) :
    PadicInt.toZMod (Padic.lift (x * y) hxy)
      = PadicInt.toZMod (Padic.lift x hx) * PadicInt.toZMod (Padic.lift y hy) := by
  rw [← sourcePadicLift_mul hx hy hxy, map_mul]

/-- The residue map is compatible with squaring (stated on lifts). -/
theorem sourcePadic_toZMod_lift_sq (x : Padic p) (hx : ‖x‖ ≤ 1) (h : ‖x ^ 2‖ ≤ 1) :
    PadicInt.toZMod (Padic.lift (x ^ 2) h) = (PadicInt.toZMod (Padic.lift x hx)) ^ 2 := by
  rw [← sourcePadicLift_pow x hx 2 h, map_pow]

/-- The residue of a `p`-adic unit is nonzero. -/
theorem sourcePadic_toZMod_lift_ne_zero {x : Padic p} (hx : ‖x‖ ≤ 1) (h1 : ‖x‖ = 1) :
    PadicInt.toZMod (Padic.lift x hx) ≠ 0 := by
  intro h
  have hlt : ‖x‖ < 1 := (sourcePadic_norm_lt_one_iff_toZMod hx).mpr h
  rw [h1] at hlt
  exact lt_irrefl 1 hlt

/-- The residue of a natural number. -/
theorem sourcePadic_toZMod_lift_natCast (n : ℕ) (h : ‖((n : ℕ) : Padic p)‖ ≤ 1) :
    PadicInt.toZMod (Padic.lift ((n : ℕ) : Padic p) h) = (n : ZMod p) := by
  have hlift : Padic.lift ((n : ℕ) : Padic p) h = ((n : ℕ) : ℤ_[p]) := PadicInt.ext (by simp)
  rw [hlift, map_natCast]

/-! ## §2. The Hensel (Legendre) criterion for `p`-adic squares among units -/

set_option maxHeartbeats 1600000 in
/-- **Hensel criterion, backward direction.**  If a `p`-adic number `x` of norm
one is congruent to a square modulo `p`, then `x` is a square: the explicit lift
of a mod-`p` square root `y` makes `x / y²` a near-one unit, which is a square by
`sourcePadic_near_one_square`. -/
theorem sourcePadic_isSquare_of_toZMod_isSquare {x : Padic p} (hp2 : p ≠ 2)
    (hx1 : ‖x‖ = 1) {r : ZMod p}
    (hr : PadicInt.toZMod (Padic.lift x hx1.le) = r ^ 2) : IsSquare x := by
  have hx2 : ‖(2 : Padic p)‖ ^ 2 = 1 := sourcePadic_norm_two_sq_of_ne_two hp2
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hr
    exact sourcePadic_toZMod_lift_ne_zero hx1.le hx1 hr
  -- an integer representative of the residue `r`, lifted to `ℚ_p`
  set n : ℕ := r.val with hn
  have hncast : ((n : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
  have hn0 : n ≠ 0 := by
    intro h0
    have : r = 0 := by rw [← hncast, h0]; exact Nat.cast_zero
    exact hr0 this
  have hndvd : ¬ (p ∣ n) := by
    intro hdvd
    exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt r))
  set y : Padic p := ((n : ℕ) : Padic p) with hy
  have hcop : p.Coprime n := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd
  have hynorm : ‖y‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  have hyle : ‖y‖ ≤ 1 := hynorm.le
  -- the residue of `y` is `r`, so `x` and `y ^ 2` are congruent
  have hyres : PadicInt.toZMod (Padic.lift y hyle) = r := by
    rw [sourcePadic_toZMod_lift_natCast n hyle]
    exact hncast
  have hy2norm : ‖y ^ 2‖ = 1 := by rw [norm_pow, hynorm]; norm_num
  have hy2le : ‖y ^ 2‖ ≤ 1 := le_of_eq hy2norm
  have hy2res : PadicInt.toZMod (Padic.lift (y ^ 2) hy2le) = r ^ 2 := by
    rw [sourcePadic_toZMod_lift_sq y hyle hy2le, hyres]
  have hcong : ‖x - y ^ 2‖ < 1 := by
    have hz : PadicInt.toZMod (Padic.lift x hx1.le - Padic.lift (y ^ 2) hy2le) = 0 := by
      rw [map_sub, hr, hy2res, sub_self]
    have hnorm : ‖Padic.lift x hx1.le - Padic.lift (y ^ 2) hy2le‖ < 1 :=
      (sourcePadicInt_toZMod_eq_zero_iff _).mp hz
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_lift, PadicInt.coe_lift] at hnorm
    exact hnorm
  -- `x = y ^ 2 * (x / y ^ 2)` is the product of two squares
  have hyne : y ≠ 0 := by
    rw [← norm_pos_iff, hynorm]
    norm_num
  have hy2ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hyne
  have hq : ‖x / y ^ 2‖ ≤ 1 := by
    rw [norm_div, hx1, hy2norm, div_one]
  have hqsmall : ‖(1 : Padic p) - x / y ^ 2‖ < ‖(2 : Padic p)‖ ^ 2 := by
    rw [hx2]
    have hrewrite : (1 : Padic p) - x / y ^ 2 = (y ^ 2 - x) / y ^ 2 := by
      rw [sub_div, div_self hy2ne]
    rw [hrewrite, norm_div, norm_sub_rev, hy2norm, div_one]
    exact hcong
  have hsq : IsSquare (x / y ^ 2) := sourcePadic_near_one_square _ hq hqsmall
  have hxy : x = y ^ 2 * (x / y ^ 2) := by
    rw [mul_comm, div_mul_cancel₀ x hy2ne]
  rw [hxy]
  exact IsSquare.mul ⟨y, by ring⟩ hsq

set_option maxHeartbeats 1600000 in
/-- **The Legendre/Hensel criterion.**  An odd prime `p`: a `p`-adic number of
norm one is a square in `ℚ_p` iff its residue in `ZMod p` is a square. -/
theorem sourcePadic_isSquare_iff_toZMod_isSquare {x : Padic p} (hp2 : p ≠ 2)
    (hx1 : ‖x‖ = 1) :
    IsSquare x ↔ IsSquare (PadicInt.toZMod (Padic.lift x hx1.le)) := by
  constructor
  · rintro ⟨s, hs⟩
    subst hs
    have hsnorm : ‖s‖ = 1 := by
      have hmul : ‖s * s‖ = ‖s‖ * ‖s‖ := norm_mul s s
      rw [hx1] at hmul
      nlinarith [norm_nonneg s]
    refine ⟨PadicInt.toZMod (Padic.lift s hsnorm.le), ?_⟩
    have hmul := sourcePadicLift_mul (x := s) (y := s) hsnorm.le hsnorm.le hx1.le
    rw [← map_mul, hmul]
  · rintro ⟨r, hr⟩
    exact sourcePadic_isSquare_of_toZMod_isSquare hp2 hx1 (by rw [pow_two]; exact hr)

/-- Contrapositive form of the Legendre criterion: a `p`-adic unit whose residue
is not a square of `ZMod p` is not a square in `ℚ_p`. -/
theorem sourcePadic_not_isSquare_of_toZMod_not_isSquare {x : Padic p} (hp2 : p ≠ 2)
    (hx1 : ‖x‖ = 1) (h : ¬ IsSquare (PadicInt.toZMod (Padic.lift x hx1.le))) :
    ¬ IsSquare x :=
  fun hx => h ((sourcePadic_isSquare_iff_toZMod_isSquare hp2 hx1).mp hx)

set_option linter.concreteInstances false in
/-- `2` is not a square in `ℚ₅`: it is a `5`-adic unit whose residue `2` is not a
square mod `5`. -/
theorem sourcePadic_two_not_isSquare_five [Fact (Nat.Prime 5)] :
    ¬ IsSquare (2 : Padic 5) := by
  have h2 : ¬ IsSquare (2 : ZMod 5) := sourceZMod_two_not_isSquare
  have hnorm : ‖(2 : Padic 5)‖ = 1 := sourcePadic_norm_two_of_ne_two (by norm_num)
  have hres : PadicInt.toZMod (Padic.lift (2 : Padic 5) hnorm.le) = (2 : ZMod 5) :=
    sourcePadic_toZMod_lift_natCast 2 hnorm.le
  intro hx
  exact sourcePadic_not_isSquare_of_toZMod_not_isSquare (p := 5) (by norm_num) hnorm
    (by rw [hres]; exact h2) hx

set_option linter.concreteInstances false in
/-- `3` is not a square in `ℚ₅`. -/
theorem sourcePadic_three_not_isSquare_five [Fact (Nat.Prime 5)] :
    ¬ IsSquare (3 : Padic 5) := by
  have h3 : ¬ IsSquare (3 : ZMod 5) := sourceZMod_three_not_isSquare
  have hnorm : ‖(3 : Padic 5)‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : PadicInt.toZMod (Padic.lift (3 : Padic 5) hnorm.le) = (3 : ZMod 5) :=
    sourcePadic_toZMod_lift_natCast 3 hnorm.le
  intro hx
  exact sourcePadic_not_isSquare_of_toZMod_not_isSquare (p := 5) (by norm_num) hnorm
    (by rw [hres]; exact h3) hx

/-! ## §3. The norm/order dictionary and primes dividing the twist

To extract residues from the two defining equations of the covering space we
have to normalise by a common `p`-adic order.  The following three lemmas
convert between the analytic norm `‖·‖` and the additive order `·.valuation`;
every norm computation below is routed through them (the norm of `ℚ_p` is
`p^{-v_p}`, so both dictionaries are instances of monotonicity of `p ^ ·`). -/

/-- A nonzero `p`-adic number of order `0` is a unit: `‖x‖ = 1`. -/
theorem sourcePadic_norm_eq_one_of_valuation_eq_zero {x : Padic p} (hx : x ≠ 0)
    (hv : x.valuation = 0) : ‖x‖ = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans one_pos hp1
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_zero (p : ℝ),
    zpow_right_inj₀ hp0 hp1.ne', hv, neg_zero]

/-- A nonzero `p`-adic number of positive order is small: `‖x‖ < 1`. -/
theorem sourcePadic_norm_lt_one_of_valuation_pos {x : Padic p} (hx : x ≠ 0)
    (hv : 0 < x.valuation) : ‖x‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_zero (p : ℝ),
    zpow_lt_zpow_iff_right₀ hp1]
  omega

/-- The order of a quotient is the difference of the orders. -/
theorem sourcePadic_valuation_div {x y : Padic p} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hy), Padic.valuation_inv]
  ring

/-- An odd integer is not even, in divisibility form. -/
theorem sourceTwo_not_dvd_of_odd {z : ℤ} (h : Odd z) : ¬ (2 : ℤ) ∣ z := by
  obtain ⟨k, hk⟩ := h
  rintro ⟨j, hj⟩
  omega

/-- `4` is a `p`-adic unit for `p ≠ 2`. -/
theorem sourcePadic_valuation_four (hp2 : p ≠ 2) : (4 : Padic p).valuation = 0 := by
  rw [show (4 : Padic p) = ((4 : ℚ) : Padic p) by norm_num, Padic.valuation_ratCast,
    sourcePadicValRat_four hp2]

/-- `3` is a `p`-adic unit for `p ≠ 3`. -/
theorem sourcePadic_valuation_three (hp3 : p ≠ 3) : (3 : Padic p).valuation = 0 := by
  rw [show (3 : Padic p) = ((3 : ℚ) : Padic p) by norm_num, Padic.valuation_ratCast,
    sourcePadicValRat_three hp3]

set_option maxHeartbeats 1600000 in
/-- **Necessity at a prime dividing the twist.**  Let `p ≠ 2, 3` be a prime, and
let `A`, `C` be `p`-adic units while the twist `L` has positive *odd* order at
`p`.  Then a `ℚ_p`-point of the covering space `sourcePoleTwoCovering A C L`
forces both `A` and `C` to be squares in `ℚ_p`.

The proof normalises the two covering equations by the common order
`m = v_p u = v_p v` of the two descent coordinates (they must have equal order:
otherwise the leading terms of `A u² - C v²` could not cancel to the odd order
of `4 L`).  Then

* `C (1 - 3L/(u²A)) = (w/u)² / A²` exhibits `C` as `(w/u)² /(A y)²` with
  `y² = 1 - 3L/(u²A)` a near-one Hensel square, and
* `A = C (v/u)² (1 + 4L/(u² C v²))` exhibits `A` as a square class times the
  square `C`, since `4L/(u² C (v/u)²)` has order `v_p L - 2m > 0`.

This is the exact residue (Legendre) condition at the primes dividing the
twist: `a` and `c` must be local squares. -/
theorem sourcePadic_isSquare_of_covering_of_odd_valuation (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {A C L : Padic p} (hA0 : A ≠ 0) (hC0 : C ≠ 0) (hL0 : L ≠ 0)
    (hvA : A.valuation = 0) (hvC : C.valuation = 0)
    (_hLpos : 0 < L.valuation) (hLodd : Odd L.valuation)
    (h : sourcePoleTwoCovering A C L) : IsSquare A ∧ IsSquare C := by
  obtain ⟨u, v, w, hu, hv, hw, hconic, hquad⟩ := h
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  -- orders of the two displayed terms of the conic equation
  have hvAu : (A * u ^ 2).valuation = 2 * u.valuation := by
    rw [Padic.valuation_mul hA0 hu2, Padic.valuation_pow, hvA, zero_add]
    norm_num
  have hvCv : (C * v ^ 2).valuation = 2 * v.valuation := by
    rw [Padic.valuation_mul hC0 hv2, Padic.valuation_pow, hvC, zero_add]
    norm_num
  have hv4L : (4 * L).valuation = L.valuation := by
    rw [Padic.valuation_mul (by norm_num) hL0, sourcePadic_valuation_four hp2, zero_add]
  have hd : (A * u ^ 2 - C * v ^ 2).valuation = L.valuation := by
    rw [hconic, hv4L]
  -- the two descent coordinates have the same order
  have hmn : u.valuation = v.valuation := by
    rcases lt_trichotomy u.valuation v.valuation with hlt | heq | hgt
    · exfalso
      have hstep : (A * u ^ 2 - C * v ^ 2).valuation = 2 * u.valuation := by
        rw [sub_eq_add_neg,
          sourcePadic_valuation_add_eq_of_lt (x := A * u ^ 2) (y := -(C * v ^ 2))
            (mul_ne_zero hA0 hu2) (neg_ne_zero.mpr (mul_ne_zero hC0 hv2))
            (by rw [sourcePadic_valuation_neg, hvCv, hvAu]; omega),
          hvAu]
      rw [hstep] at hd
      exact sourceTwo_not_dvd_of_odd hLodd ⟨u.valuation, hd.symm⟩
    · exact heq
    · exfalso
      have hstep : (A * u ^ 2 - C * v ^ 2).valuation = 2 * v.valuation := by
        have h1 := sourcePadic_valuation_add_eq_of_lt (x := -(C * v ^ 2)) (y := A * u ^ 2)
          (neg_ne_zero.mpr (mul_ne_zero hC0 hv2)) (mul_ne_zero hA0 hu2)
          (by rw [sourcePadic_valuation_neg, hvCv, hvAu]; omega)
        rw [sourcePadic_valuation_neg, hvCv] at h1
        rw [sub_eq_add_neg, add_comm, h1]
      rw [hstep] at hd
      exact sourceTwo_not_dvd_of_odd hLodd ⟨v.valuation, hd.symm⟩
  -- the common order is at most half the order of the twist
  have h2mle : 2 * u.valuation ≤ L.valuation := by
    have hne : A * u ^ 2 + -(C * v ^ 2) ≠ 0 := by
      rw [← sub_eq_add_neg, hconic]
      exact mul_ne_zero (by norm_num) hL0
    have hle := Padic.le_valuation_add hne (x := A * u ^ 2) (y := -(C * v ^ 2))
    rw [sourcePadic_valuation_neg, hvCv, hvAu, ← sub_eq_add_neg, hd, ← hmn] at hle
    simpa using hle
  -- hence the correction term `4 L / u ^ 2` is small
  have hvLsub : 0 < L.valuation - 2 * u.valuation := by
    have hne : 2 * u.valuation ≠ L.valuation := fun hEq =>
      sourceTwo_not_dvd_of_odd hLodd ⟨u.valuation, hEq.symm⟩
    omega
  have hsmallval : (4 * L / u ^ 2).valuation = L.valuation - 2 * u.valuation := by
    rw [sourcePadic_valuation_div (mul_ne_zero (by norm_num) hL0) hu2,
      Padic.valuation_mul (by norm_num) hL0, sourcePadic_valuation_four hp2, zero_add,
      Padic.valuation_pow]
    ring
  have hsmall0 : 4 * L / u ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hL0) hu2
  -- Step 1: `C` is a square.
  have hv3L : (3 * L / (u ^ 2 * A)).valuation = L.valuation - 2 * u.valuation := by
    rw [sourcePadic_valuation_div (mul_ne_zero (by norm_num) hL0) (mul_ne_zero hu2 hA0),
      Padic.valuation_mul (by norm_num) hL0, sourcePadic_valuation_three hp3, zero_add,
      Padic.valuation_mul hu2 hA0, Padic.valuation_pow, hvA, add_zero]
    ring
  have h3L0 : 3 * L / (u ^ 2 * A) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hL0) (mul_ne_zero hu2 hA0)
  have h3Lsmall : ‖3 * L / (u ^ 2 * A)‖ < 1 :=
    sourcePadic_norm_lt_one_of_valuation_pos h3L0 (by rw [hv3L]; exact hvLsub)
  have hnear_norm : ‖(1 : Padic p) - 3 * L / (u ^ 2 * A)‖ = 1 := by
    have hv0 : ((1 : Padic p) - 3 * L / (u ^ 2 * A)).valuation = 0 := by
      have h := sourcePadic_valuation_add_unit_of_pos (x := -(3 * L / (u ^ 2 * A))) (w := 1)
        (neg_ne_zero.mpr h3L0) one_ne_zero
        (by rw [show ((1 : ℚ) : Padic p) = (1 : Padic p) by norm_num, Padic.valuation_one])
        (by rw [sourcePadic_valuation_neg, hv3L]; exact hvLsub)
      rw [show (1 : Padic p) - 3 * L / (u ^ 2 * A) = -(3 * L / (u ^ 2 * A)) + 1 by ring]
      exact h
    exact sourcePadic_norm_eq_one_of_valuation_eq_zero (by
      intro h0
      have hy1 : 3 * L / (u ^ 2 * A) = 1 := by
        rw [sub_eq_zero] at h0
        exact h0.symm
      rw [hy1, Padic.valuation_one] at hv3L
      omega) hv0
  have hg1 : IsSquare ((1 : Padic p) - 3 * L / (u ^ 2 * A)) :=
    sourcePadic_one_sub_small_square (q := 3 * L / (u ^ 2 * A))
      (by rw [sourcePadic_norm_two_sq_of_ne_two hp2]; exact h3Lsmall)
  obtain ⟨y, hy⟩ := hg1
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    have : ‖(1 : Padic p) - 3 * L / (u ^ 2 * A)‖ = 0 := by rw [hy]; simp
    rw [hnear_norm] at this
    exact absurd this.symm (by norm_num)
  have hCsq : IsSquare C := by
    have hCeq : (w / u) ^ 2 = A * C * (A - 3 * L / u ^ 2) := by
      have h1 : A * C * (A - 3 * L / u ^ 2) = (A * C * (A * u ^ 2 - 3 * L)) / u ^ 2 := by
        field_simp
      rw [h1, div_pow, ← hquad]
    have hAfact : A - 3 * L / u ^ 2 = A * (1 - 3 * L / (u ^ 2 * A)) := by
      field_simp
    have hkey : A - 3 * L / u ^ 2 = A * y ^ 2 := by
      rw [hAfact, hy]
      ring
    have hAy : A * y ≠ 0 := mul_ne_zero hA0 hy0
    refine ⟨w / u / (A * y), ?_⟩
    have hw2 : (w / u) ^ 2 = C * (A * y) ^ 2 := by
      rw [hCeq, hkey]; ring
    rw [← pow_two, div_pow, hw2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hAy)]
  refine ⟨?_, hCsq⟩
  -- Step 2: `A` is a square, because `A = C (v/u)² (near one)`.
  have hvvu : (v / u).valuation = 0 := by
    rw [sourcePadic_valuation_div hv hu, hmn]
    ring
  have hCs2v : (C * (v / u) ^ 2).valuation = 0 := by
    rw [Padic.valuation_mul hC0 (pow_ne_zero 2 (div_ne_zero hv hu)), Padic.valuation_pow, hvC,
      hvvu, zero_add]
    ring
  have hCs2 : C * (v / u) ^ 2 ≠ 0 := mul_ne_zero hC0 (pow_ne_zero 2 (div_ne_zero hv hu))
  have hqval : ((4 * L / u ^ 2) / (C * (v / u) ^ 2)).valuation =
      L.valuation - 2 * u.valuation := by
    rw [sourcePadic_valuation_div hsmall0 hCs2, hsmallval, hCs2v, sub_zero]
  have hq0 : (4 * L / u ^ 2) / (C * (v / u) ^ 2) ≠ 0 := div_ne_zero hsmall0 hCs2
  have hqsmall : ‖(4 * L / u ^ 2) / (C * (v / u) ^ 2)‖ < 1 :=
    sourcePadic_norm_lt_one_of_valuation_pos hq0 (by rw [hqval]; exact hvLsub)
  have hgsq : IsSquare (1 + (4 * L / u ^ 2) / (C * (v / u) ^ 2)) := by
    have h := sourcePadic_one_sub_small_square (q := -((4 * L / u ^ 2) / (C * (v / u) ^ 2)))
      (by rw [norm_neg, sourcePadic_norm_two_sq_of_ne_two hp2]; exact hqsmall)
    rwa [sub_neg_eq_add] at h
  have hAeq : A = C * (v / u) ^ 2 * (1 + (4 * L / u ^ 2) / (C * (v / u) ^ 2)) := by
    have conic' : A - C * (v / u) ^ 2 = 4 * L / u ^ 2 := by
      have hcalc : (A * u ^ 2 - C * v ^ 2) / u ^ 2 = (4 * L) / u ^ 2 := by rw [hconic]
      rw [sub_div, mul_div_cancel_right₀ _ hu2, mul_div_assoc, ← div_pow] at hcalc
      exact hcalc
    have hmul : C * (v / u) ^ 2 * (1 + (4 * L / u ^ 2) / (C * (v / u) ^ 2))
        = C * (v / u) ^ 2 + 4 * L / u ^ 2 := by
      field_simp
    rw [hmul]
    linear_combination conic'
  rw [hAeq]
  exact IsSquare.mul (IsSquare.mul hCsq ⟨v / u, by ring⟩) hgsq

/-- **Necessity at a prime dividing the twist (rational form).**  If `a` and `c`
are `p`-adic units and `l` has positive odd order at `p ≠ 2, 3`, then a
`ℚ_p`-point of the covering forces `a` and `c` to be squares in `ℚ_p`. -/
theorem sourcePoleTwoCovering_isSquare_of_dvd_l (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {a c l : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (hva : padicValRat p a = 0) (hvc : padicValRat p c = 0)
    (hlv : 0 < padicValRat p l) (hlodd : Odd (padicValRat p l))
    (h : sourcePoleTwoCovering (K := Padic p) (a : Padic p) (c : Padic p) (l : Padic p)) :
    IsSquare ((a : ℚ) : Padic p) ∧ IsSquare ((c : ℚ) : Padic p) := by
  have hA0 : ((a : ℚ) : Padic p) ≠ 0 := by simpa using ha
  have hC0 : ((c : ℚ) : Padic p) ≠ 0 := by simpa using hc
  have hL0 : ((l : ℚ) : Padic p) ≠ 0 := by simpa using hl
  have hvA : (((a : ℚ)) : Padic p).valuation = 0 := by
    rw [Padic.valuation_ratCast, hva]
  have hvC : (((c : ℚ)) : Padic p).valuation = 0 := by
    rw [Padic.valuation_ratCast, hvc]
  have hvL : (((l : ℚ)) : Padic p).valuation = padicValRat p l :=
    Padic.valuation_ratCast l
  exact sourcePadic_isSquare_of_covering_of_odd_valuation hp2 hp3 hA0 hC0 hL0 hvA hvC
    (by rw [hvL]; exact hlv) (by rw [hvL]; exact hlodd) h

/-- **The exact criterion at a prime dividing the twist (rational form).**  Let
`p ≠ 2, 3` be a prime at which the two descent classes `a`, `c` are units while
the curve parameter `l` has positive odd order.  Then the covering
`sourcePoleTwoCovering a c l` is locally soluble at `p` **iff** both `a` and `c`
are squares in `ℚ_p`. -/
theorem sourcePoleTwoCovering_iff_isSquare_of_dvd_l (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {a c l : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (hva : padicValRat p a = 0) (hvc : padicValRat p c = 0)
    (hlv : 0 < padicValRat p l) (hlodd : Odd (padicValRat p l)) :
    sourcePoleTwoCovering (K := Padic p) (a : Padic p) (c : Padic p) (l : Padic p) ↔
      IsSquare ((a : ℚ) : Padic p) ∧ IsSquare ((c : ℚ) : Padic p) :=
  ⟨sourcePoleTwoCovering_isSquare_of_dvd_l hp2 hp3 ha hc hl hva hvc hlv hlodd,
    fun ⟨hA, hC⟩ => sourcePoleTwoCovering_of_isSquare_padic hA hC
      (by simpa using ha) (by simpa using hc)⟩


/-! ## §4. Concrete instances and source corollaries

The criterion of §3 is applied here at `p = 5`, where `2` and `17` are
non-residues: on `E₅` the classes `(2, 1)` and `(17, 1)` have no `ℚ₅`-point,
even though `5` divides the twist to odd order.  This is the source's situation:
the primes of the class `B` must *themselves* be local squares at the primes
dividing `l`.  The class `(5, 1)` on `E₅`, in contrast, is locally soluble (with
`u = 3`, `v = 5`, `w = 5 √6`): the hypothesis that `a` is a `p`-adic *unit* in
§3 is sharp, and the criterion does not extend to classes divisible by `p`. -/

set_option linter.concreteInstances false in
/-- `6` is a square in `ℚ₅` (it is `≡ 1 mod 5`, and `1 - (-5)` is a Hensel
square with `‖5‖ < ‖2‖²`). -/
theorem sourcePadic_six_isSquare_five [Fact (Nat.Prime 5)] :
    IsSquare (6 : Padic 5) := by
  have h5 : ‖(5 : Padic 5)‖ = ((5 : ℝ))⁻¹ := by
    simpa using Padic.norm_p (p := 5)
  have hsmall : ‖(-5 : Padic 5)‖ < ‖(2 : Padic 5)‖ ^ 2 := by
    rw [norm_neg, h5, sourcePadic_norm_two_sq_of_ne_two (p := 5) (by norm_num)]
    norm_num
  have h := sourcePadic_one_sub_small_square (p := 5) (q := (-5 : Padic 5)) hsmall
  have h' : (1 : Padic 5) - (-5) = 6 := by norm_num
  rwa [h'] at h

set_option linter.concreteInstances false in
/-- `17` is not a square in `ℚ₅`: it is a `5`-adic unit whose residue is `2`. -/
theorem sourcePadic_seventeen_not_isSquare_five [Fact (Nat.Prime 5)] :
    ¬ IsSquare (17 : Padic 5) := by
  have hres : ¬ IsSquare (17 : ZMod 5) := by
    have h2 : (17 : ZMod 5) = 2 := by decide +revert
    rw [h2]; exact sourceZMod_two_not_isSquare
  have hnorm : ‖(17 : Padic 5)‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have hl : PadicInt.toZMod (Padic.lift (17 : Padic 5) hnorm.le) = (17 : ZMod 5) :=
    sourcePadic_toZMod_lift_natCast 17 hnorm.le
  exact sourcePadic_not_isSquare_of_toZMod_not_isSquare (p := 5) (by norm_num) hnorm
    (by rw [hl]; exact hres)

set_option linter.concreteInstances false in
/-- **The class `(2, 1)` on `E₅` is not locally soluble at `5`.** -/
theorem sourcePoleTwoCovering_two_one_five_not [Fact (Nat.Prime 5)] :
    ¬ sourcePoleTwoCovering (K := Padic 5) (2 : Padic 5) 1 (5 : Padic 5) := by
  have h2val : padicValRat 5 (2 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (n := 2) (by decide) (by norm_num)
  have h5val : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by norm_num)
  have hodd : Odd (padicValRat 5 (5 : ℚ)) := ⟨0, by rw [h5val]; norm_num⟩
  intro h
  have h' : sourcePoleTwoCovering (K := Padic 5) (((2 : ℚ)) : Padic 5) (((1 : ℚ)) : Padic 5)
      (((5 : ℚ)) : Padic 5) := by simpa using h
  have hsq := (sourcePoleTwoCovering_isSquare_of_dvd_l (p := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h2val padicValRat.one
    (by rw [h5val]; norm_num) hodd h').1
  exact sourcePadic_two_not_isSquare_five hsq

set_option linter.concreteInstances false in
/-- **The source class `(17, 1)` on `E₅` is not locally soluble at `5`.**  This is
the concrete form of the source's requirement that the class `B = 17 b` be a
local square at the primes dividing the curve parameter `l`. -/
theorem sourcePoleTwoCovering_seventeen_one_five_not [Fact (Nat.Prime 5)] :
    ¬ sourcePoleTwoCovering (K := Padic 5) (17 : Padic 5) 1 (5 : Padic 5) := by
  have h17val : padicValRat 5 (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (n := 17) (by decide) (by norm_num)
  have h5val : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by norm_num)
  have hodd : Odd (padicValRat 5 (5 : ℚ)) := ⟨0, by rw [h5val]; norm_num⟩
  intro h
  have h' : sourcePoleTwoCovering (K := Padic 5) (((17 : ℚ)) : Padic 5) (((1 : ℚ)) : Padic 5)
      (((5 : ℚ)) : Padic 5) := by simpa using h
  have hsq := (sourcePoleTwoCovering_isSquare_of_dvd_l (p := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h17val padicValRat.one
    (by rw [h5val]; norm_num) hodd h').1
  exact sourcePadic_seventeen_not_isSquare_five hsq

set_option linter.concreteInstances false in
/-- **The class `(5, 1)` on `E₅` *is* locally soluble at `5`**, even though `5` is
not a square in `ℚ₅`: the explicit point is `u = 3`, `v = 5`, `w = 5 √6`, using
`5 · 3² - 5² = 4 · 5` and `5 · (5 · 3² - 3 · 5) = 25 · 6`.  This shows that the
unit hypothesis of the §3 criterion cannot be dropped. -/
theorem sourcePoleTwoCovering_five_one_five [Fact (Nat.Prime 5)] :
    sourcePoleTwoCovering (K := Padic 5) (5 : Padic 5) 1 (5 : Padic 5) := by
  obtain ⟨y, hy⟩ := sourcePadic_six_isSquare_five
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    have h6 : ‖(6 : Padic 5)‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
    rw [hy, norm_zero] at h6
    norm_num at h6
  have hy2 : y ^ 2 = (6 : Padic 5) := by
    rw [pow_two]
    exact hy.symm
  refine ⟨3, 5, 5 * y, by norm_num, by norm_num, mul_ne_zero (by norm_num) hy0, ?_, ?_⟩
  · norm_num
  · rw [mul_pow, hy2]
    norm_num

set_option maxHeartbeats 800000 in
/-- **The exact criterion for the source class `(17 b, 1)` at a prime dividing the
twist.**  Let `p ≠ 2, 3, 17`, let `b` be a `p`-adic unit and let `l` have positive
odd order at `p`.  Then the source covering at the class `(17 b, 1)` is locally
soluble at `p` **iff** `17 b` is a square in `ℚ_p`.  This is the precise form of
the source's local condition *"each is a local square at primes dividing the
other"*: at the primes of the twist the class must be a local square. -/
theorem sourcePoleTwoCovering_seventeen_mul_dvd_l_iff (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp17 : p ≠ 17) {b l : ℚ} (hb : b ≠ 0) (hl : l ≠ 0) (hvb : padicValRat p b = 0)
    (hlv : 0 < padicValRat p l) (hlodd : Odd (padicValRat p l)) :
    sourcePoleTwoCovering (K := Padic p) (((17 : ℚ) * b : ℚ) : Padic p) (((1 : ℚ)) : Padic p)
        (((l : ℚ)) : Padic p) ↔
      IsSquare ((((17 : ℚ) * b : ℚ)) : Padic p) := by
  have hB : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (n := 17) (by decide) hp17.symm
  have hva : padicValRat p ((17 : ℚ) * b) = 0 := by
    rw [padicValRat.mul (by norm_num) hb, h17, zero_add, hvb]
  have h := sourcePoleTwoCovering_iff_isSquare_of_dvd_l (p := p) hp2 hp3 hB one_ne_zero hl
    hva padicValRat.one hlv hlodd
  simpa using h

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
