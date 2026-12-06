/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorHeight
import Quartic.SourceDetectorMobiusRadical

-- The explicit dyadic comparisons below mention `(2 : ℝ) ^ 221231`,
-- `(2 : ℝ) ^ 221232` and `(2 : ℝ) ^ 221274` side by side; elaborating those
-- goals needs a deeper recursion budget than the default.
set_option maxRecDepth 10000

/-!
# The exact `K₂` comparison bound from the sharp base quadratic log bound

`SourceDetectorHeight.lean` derives the sharp detector comparison bound
`h(t) ≤ K₂ · M₂°(t) · (22 + ½ log M₂°(t))²` from the *block* input
`sourceDetectorBlockHeightInput`, i.e. from a quadratic–logarithmic estimate
already stated at each of the two five-contact block radicals. This file
removes that intermediate input: it starts from the manuscript's sharp *base*
estimate `h(u) ≤ C · M₅(u)² · (1 + log M₅(u))²` at the source contact radical,
with `C < 2^221231` (v21, `eq:logbase`), and redoes the two-block amplification
of v21 exactly, carrying the two losses explicitly:

* **the additive height loss of the inverse projective maps.** The chart maps
  are `2 + 1/t` and `2 + 1/(2-t)`; their inverses are the projective maps
  `u ↦ 1/(u-2)` and `u ↦ (2u-5)/(u-2)`, whose integer coefficient matrices
  `[[0,1],[1,-2]]` and `[[2,-5],[1,-2]]` have maximum absolute row sums `3`
  and `7` (v21: "the inverse projective matrices have maximum absolute row
  sums three and seven"). `logHeight₁_projective_le` proves the general
  row-sum height loss, and `logHeight₁_le_sourceMobius_add` /
  `logHeight₁_le_sourceMobius_reflect_add` specialize it to the two chart
  inverses, giving `log 3 < log 7 < 2`.
* **the finite exceptional factor `2029147`.** The source radical at the
  chart point exceeds the corresponding base detector block radical at most by
  this one prime (`sourceContactOddRadical_le_2029147_mul_detectorBlockRadical`),
  which costs `2029147²` multiplicatively and `log 2029147 < 21` additively:
  the latter converts the base shape `(1 + log R)²` into `(22 + log M)²` at
  the block radical `M`, since `log R ≤ 21 + log M`.

The constants are then exactly those of v21: `C ≤ 2^221231`, `log 7 ≤ 2` and
`2029147² < 2^42` give `(C + log 7) · 2029147² < 2^221274 = K₂`, where
`log 7 ≤ 2` pays for the additive row-sum loss of the second block. This is
*not* a weakening: the same `K₂` comes out, so no loss is absorbed into a
sharpened hypothesis. By contrast, first deriving the block input
`M ↦ C' M² (1+log M)²` and then applying `detectorContact_height_le_of_blockInput`
would push the constant above `2^221231` and lose the sharp comparison; the
two-block multiplication has to be performed at the `(1+log)` level, which is
what v21 does and what is formalized here.

Nothing here proves the modular contact-height estimate itself:
`sourceContactQuadraticPremise C` remains the residual arithmetic input.
-/

namespace Quartic

open Quartic.Detector

/-! ## Casts of integer absolute values -/

theorem natAbs_cast_abs (A : ℤ) : ((A.natAbs : ℕ) : ℝ) = |(A : ℝ)| := by
  cases A with
  | ofNat n => simp
  | negSucc n => rw [Int.natAbs_negSucc]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]

theorem natAbs_cast_abs' (A : ℤ) : ((A.natAbs : ℕ) : ℝ) = |((A : ℚ) : ℝ)| := by
  rw [natAbs_cast_abs]; push_cast; ring

/-- The standard height of a rational number as the logarithm of the largest of
the absolute values of an unreduced numerator and denominator. This is the
shapes used for the row-sum height loss. -/
theorem logHeight₁_eq_log_max_abs (u : ℚ) :
    Height.logHeight₁ u = Real.log (max |((u.num : ℚ) : ℝ)| (u.den : ℝ)) := by
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, natAbs_cast_abs']

/-! ## Height loss of the inverse projective maps -/

/-- The standard height of an integer quotient is at most the logarithm of the
largest of the two entries, before reduction. -/
theorem logHeight₁_div_le_nat (A B : ℤ) (hB : B ≠ 0) :
    Height.logHeight₁ ((A : ℚ) / (B : ℚ)) ≤
      Real.log ((max A.natAbs B.natAbs : ℕ) : ℝ) := by
  have hBpos : 0 < B.natAbs := Int.natAbs_pos.mpr hB
  rw [← Rat.divInt_eq_div A B, Rat.logHeight₁_eq_log_max]
  refine Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (Rat.den_pos _) (le_max_right _ _)) ?_
  have hnum : (Rat.divInt A B).num.natAbs ≤ A.natAbs := by
    rcases eq_or_ne A 0 with hA | hA
    · subst hA
      simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hA)
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd A hB))
  have hden : (Rat.divInt A B).den ≤ B.natAbs :=
    Nat.le_of_dvd hBpos (Int.natCast_dvd_natCast.mp ((Int.dvd_natAbs).mpr (Rat.den_dvd A B)))
  exact_mod_cast max_le_max hnum hden

/-- The same statement for the real absolute values. -/
theorem logHeight₁_div_le (A B : ℤ) (hB : B ≠ 0) :
    Height.logHeight₁ ((A : ℚ) / (B : ℚ)) ≤ Real.log (max |(A : ℝ)| |(B : ℝ)|) := by
  refine (logHeight₁_div_le_nat A B hB).trans (le_of_eq ?_)
  rw [Nat.cast_max, natAbs_cast_abs, natAbs_cast_abs]

/-- **The row-sum height loss.** For integers `a b c d`, the projective map
`u ↦ (a u + b)/(c u + d)` raises the standard logarithmic height by at most
the logarithm of the maximum absolute row sum `max (|a|+|b|) (|c|+|d|)` of its
coefficient matrix. This is the form of the classical estimate used for the
inverse chart maps. -/
theorem logHeight₁_projective_le (a b c d : ℤ) (u : ℚ)
    (hD : 0 < max (|a| + |b|) (|c| + |d|))
    (hden : c * u + d ≠ 0) :
    Height.logHeight₁ ((a * u + b) / (c * u + d)) ≤
      Height.logHeight₁ u + Real.log ((max (|a| + |b|) (|c| + |d|) : ℤ) : ℝ) := by
  set A : ℤ := a * u.num + b * (u.den : ℤ) with hA
  set B : ℤ := c * u.num + d * (u.den : ℤ) with hB
  have hqd : ((u.den : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast u.den_nz
  have hmult : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
  have hcast : ((u.den : ℤ) : ℚ) = (u.den : ℚ) := by push_cast; ring
  have hsplit : ∀ x y : ℤ, (x * u + y) * ((u.den : ℤ) : ℚ) = (x * u.num + y * (u.den : ℤ) : ℤ) := by
    intro x y
    rw [hcast]
    push_cast
    linear_combination (↑x : ℚ) * hmult
  have hnum_eq : a * u + b = (A : ℚ) / ((u.den : ℤ) : ℚ) := by
    rw [hA]
    exact ((div_eq_iff hqd).mpr (hsplit a b).symm).symm
  have hden_eq : c * u + d = (B : ℚ) / ((u.den : ℤ) : ℚ) := by
    rw [hB]
    exact ((div_eq_iff hqd).mpr (hsplit c d).symm).symm
  have hrew : (a * u + b) / (c * u + d) = (A : ℚ) / (B : ℚ) := by
    rw [hnum_eq, hden_eq]
    field_simp
  have hBne : B ≠ 0 := by
    intro h0
    apply hden
    rw [hden_eq, h0]
    simp
  have hstep1 : Height.logHeight₁ ((a * u + b) / (c * u + d)) ≤
      Real.log (max |(A : ℝ)| |(B : ℝ)|) := by
    rw [hrew]
    exact logHeight₁_div_le A B hBne
  -- the row-sum bound on the two integer entries
  set D : ℝ := ((max (|a| + |b|) (|c| + |d|) : ℤ) : ℝ) with hDdef
  set M : ℝ := max |((u.num : ℚ) : ℝ)| (u.den : ℝ) with hMdef
  have hq0 : (0 : ℝ) ≤ (u.den : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ (u.den : ℝ) := by
    have : (1 : ℤ) ≤ (u.den : ℤ) := by exact_mod_cast u.den_pos
    have h2 : ((u.den : ℤ) : ℝ) = (u.den : ℝ) := by push_cast; ring
    rw [← h2]
    exact_mod_cast this
  have hqM : (u.den : ℝ) ≤ M := le_max_right _ _
  have hpM : |((u.num : ℚ) : ℝ)| ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_trans hq1 hqM)
  have hDge_ab : |(a : ℝ)| + |(b : ℝ)| ≤ D := by
    have hcast : ((|a| + |b| : ℤ) : ℝ) = |(a : ℝ)| + |(b : ℝ)| := by
      push_cast
      ring
    rw [hDdef, ← hcast]
    exact_mod_cast le_max_left (|a| + |b|) (|c| + |d|)
  have hDge_cd : |(c : ℝ)| + |(d : ℝ)| ≤ D := by
    have hcast : ((|c| + |d| : ℤ) : ℝ) = |(c : ℝ)| + |(d : ℝ)| := by
      push_cast
      ring
    rw [hDdef, ← hcast]
    exact_mod_cast le_max_right (|a| + |b|) (|c| + |d|)
  have hrow : ∀ x y : ℤ, |(x : ℝ)| + |(y : ℝ)| ≤ D →
      |((x * u.num + y * (u.den : ℤ) : ℤ) : ℝ)| ≤ D * M := by
    intro x y hxy
    have hxc : ((x * u.num + y * (u.den : ℤ) : ℤ) : ℝ) =
        (x : ℝ) * ((u.num : ℚ) : ℝ) + (y : ℝ) * (u.den : ℝ) := by
      push_cast
      ring
    calc |((x * u.num + y * (u.den : ℤ) : ℤ) : ℝ)|
        = |(x : ℝ) * ((u.num : ℚ) : ℝ) + (y : ℝ) * (u.den : ℝ)| := by rw [hxc]
      _ ≤ |(x : ℝ) * ((u.num : ℚ) : ℝ)| + |(y : ℝ) * (u.den : ℝ)| := abs_add_le _ _
      _ = |(x : ℝ)| * |((u.num : ℚ) : ℝ)| + |(y : ℝ)| * (u.den : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hq0]
      _ ≤ |(x : ℝ)| * M + |(y : ℝ)| * M := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hpM (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left hqM (abs_nonneg _)
      _ = (|(x : ℝ)| + |(y : ℝ)|) * M := by ring
      _ ≤ D * M := mul_le_mul_of_nonneg_right hxy (le_of_lt hMpos)
  have hAB : max |(A : ℝ)| |(B : ℝ)| ≤ D * M :=
    max_le (hrow a b hDge_ab) (hrow c d hDge_cd)
  have hpos : 0 < max |(A : ℝ)| |(B : ℝ)| :=
    lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast hBne)) (le_max_right _ _)
  have hstep2 : Real.log (max |(A : ℝ)| |(B : ℝ)|) ≤ Real.log (D * M) :=
    Real.log_le_log hpos hAB
  have hlogM : Real.log M = Height.logHeight₁ u := by
    rw [logHeight₁_eq_log_max_abs, hMdef]
  have hMpos' : 0 < M := hMpos
  have hDpos : 0 < D := by
    rw [hDdef]
    exact_mod_cast hD
  calc Height.logHeight₁ ((a * u + b) / (c * u + d))
      ≤ Real.log (max |(A : ℝ)| |(B : ℝ)|) := hstep1
    _ ≤ Real.log (D * M) := hstep2
    _ = Real.log D + Height.logHeight₁ u := by
          rw [Real.log_mul hDpos.ne' hMpos'.ne', hlogM]
    _ = Height.logHeight₁ u + Real.log (((max (|a| + |b|) (|c| + |d|) : ℤ)) : ℝ) := by
          rw [hDdef]; ring

/-! ## The two inverse chart maps

`sourceMobius t = 2 + t⁻¹` has inverse `u ↦ 1/(u-2)`: matrix `[[0,1],[1,-2]]`,
maximum absolute row sum `3`. The reflected chart `2 + (2-t)⁻¹` has inverse
`u ↦ (2u-5)/(u-2)`: matrix `[[2,-5],[1,-2]]`, maximum absolute row sum `7`. -/

/-- The inverse of the chart map `2 + 1/t` costs `log 3` in the height. -/
theorem logHeight₁_le_sourceMobius_add (t : ℚ) (ht : t ≠ 0) :
    Height.logHeight₁ t ≤ Height.logHeight₁ (sourceMobius t) + Real.log 3 := by
  set s : ℚ := sourceMobius t with hs
  have hs2 : s - 2 = t⁻¹ := by rw [hs]; unfold sourceMobius; ring
  have hden : (1 : ℤ) * s + (-2) ≠ 0 := by
    have h1 : (1 : ℤ) * s + (-2) = s - 2 := by push_cast; ring
    rw [h1, hs2]
    exact inv_ne_zero ht
  have key := logHeight₁_projective_le 0 1 1 (-2) s (by norm_num) hden
  have hval : (((0 : ℤ) : ℚ) * s + ((1 : ℤ) : ℚ)) / (((1 : ℤ) : ℚ) * s + ((-2 : ℤ) : ℚ)) = t := by
    have h1 : (((1 : ℤ) : ℚ) * s + ((-2 : ℤ) : ℚ)) = t⁻¹ := by
      have h0 : (1 : ℤ) * s + (-2) = s - 2 := by push_cast; ring
      linarith [h0, hs2]
    have h0 : (((0 : ℤ) : ℚ) * s + ((1 : ℤ) : ℚ)) = 1 := by push_cast; ring
    rw [h0, h1, one_div, inv_inv]
  rw [hval] at key
  have hDv : (((max (|(0 : ℤ)| + |(1 : ℤ)|) (|(1 : ℤ)| + |(-2 : ℤ)|) : ℤ)) : ℝ) = 3 := by
    norm_num
  rwa [hDv] at key

/-- The inverse of the reflected chart map `2 + 1/(2-t)` costs `log 7` in the
height. -/
theorem logHeight₁_le_sourceMobius_reflect_add (t : ℚ) (ht : t ≠ 2) :
    Height.logHeight₁ t ≤ Height.logHeight₁ (sourceMobius (2 - t)) + Real.log 7 := by
  set s : ℚ := sourceMobius (2 - t) with hs
  have hw : (2 - t : ℚ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hs2 : s - 2 = (2 - t)⁻¹ := by rw [hs]; unfold sourceMobius; ring
  have hden : (1 : ℤ) * s + (-2) ≠ 0 := by
    have h1 : (1 : ℤ) * s + (-2) = s - 2 := by push_cast; ring
    rw [h1, hs2]
    exact inv_ne_zero hw
  have key := logHeight₁_projective_le 2 (-5) 1 (-2) s (by norm_num) hden
  have hval : ((((2 : ℤ) : ℚ) * s + ((-5 : ℤ) : ℚ))) /
      ((((1 : ℤ) : ℚ) * s + ((-2 : ℤ) : ℚ))) = t := by
    have h1 : ((((1 : ℤ) : ℚ) * s + ((-2 : ℤ) : ℚ))) = (2 - t)⁻¹ := by
      have h0 : (1 : ℤ) * s + (-2) = s - 2 := by push_cast; ring
      linarith [h0, hs2]
    have h0 : ((((2 : ℤ) : ℚ) * s + ((-5 : ℤ) : ℚ))) = 2 * (2 - t)⁻¹ - 1 := by
      have h2 : ((2 : ℤ) : ℚ) * s = 2 * s := by push_cast; ring
      rw [h2]
      linarith [hs2]
    rw [h0, h1]
    have hw2 : ((2 - t : ℚ)) * (2 - t)⁻¹ = 1 := mul_inv_cancel₀ hw
    field_simp
    nlinarith [hw2]
  rw [hval] at key
  have hDv : (((max (|(2 : ℤ)| + |(-5 : ℤ)|) (|(1 : ℤ)| + |(-2 : ℤ)|) : ℤ)) : ℝ) = 7 := by
    norm_num
  rwa [hDv] at key

end Quartic

namespace Quartic.Detector

open Quartic

/-- The constant of one detector block, obtained from the base estimate
constant `C` by paying the additive row-sum loss `log 7` of the second inverse
chart map and the finite exceptional factor `2029147²`. -/
noncomputable def sourceQuadraticBlockConstant (C : ℝ) : ℝ :=
  (C + Real.log 7) * (2029147 : ℝ) ^ 2

theorem sourceQuadraticBlockConstant_eq (C : ℝ) :
    sourceQuadraticBlockConstant C = (C + Real.log 7) * (2029147 : ℝ) ^ 2 := rfl

theorem sourceQuadraticBlockConstant_nonneg {C : ℝ} (hC0 : 0 ≤ C) :
    0 ≤ sourceQuadraticBlockConstant C := by
  rw [sourceQuadraticBlockConstant_eq]
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  positivity

/-- **The explicit constant comparison.** With the base constant `C` at most
`2^221231`, the one-block constant `(C + log 7) · 2029147²` is at most the
comparison constant `K₂ = 2^221274`: `log 7 ≤ 2 ≤ 2^221231` gives
`C + log 7 ≤ 2^221232`, and `2029147² < 2^42` then gives
`(C + log 7) · 2029147² ≤ 2^221274`. -/
theorem sourceQuadraticBlockConstant_le_comparison {C : ℝ}
    (hC : C ≤ sourceContactDyadic 221231) :
    sourceQuadraticBlockConstant C ≤ sourceComparisonK₂ := by
  have hlog7le : Real.log 7 ≤ 2 := le_of_lt sourceAggregate_log_seven_lt_two
  have hE2 : (2029147 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 42 := by
    have h1 : (2029147 : ℝ) ≤ (2 : ℝ) ^ 21 := le_of_lt sourceDetectorException_lt_two_pow
    calc (2029147 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 21) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = (2 : ℝ) ^ 42 := by rw [← pow_mul]
  have hC' : C ≤ (2 : ℝ) ^ 221231 := by simpa [sourceContactDyadic_eq] using hC
  have hge : (2 : ℝ) ≤ (2 : ℝ) ^ 221231 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℕ) ≤ 221231)
    simpa using this
  have hsum : C + Real.log 7 ≤ (2 : ℝ) ^ 221232 := by
    have h1 : C + Real.log 7 ≤ (2 : ℝ) ^ 221231 + 2 := add_le_add hC' hlog7le
    have h2 : (2 : ℝ) ^ 221231 + 2 ≤ (2 : ℝ) ^ 221231 + (2 : ℝ) ^ 221231 :=
      add_le_add le_rfl hge
    have h3 : (2 : ℝ) ^ 221231 + (2 : ℝ) ^ 221231 = (2 : ℝ) ^ 221231 * 2 :=
      (mul_two _).symm
    have h4 : (2 : ℝ) ^ 221231 * 2 = (2 : ℝ) ^ 221232 := (pow_succ (2 : ℝ) 221231).symm
    exact h1.trans (h2.trans (h3.le.trans h4.le))
  rw [sourceComparisonK₂, sourceQuadraticBlockConstant_eq, sourceContactDyadic_eq]
  have hmono1 : (C + Real.log 7) * (2029147 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ 221232 * (2029147 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hsum (by positivity)
  have hmono2 : (2 : ℝ) ^ 221232 * (2029147 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ 221232 * (2 : ℝ) ^ 42 :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hfin : (2 : ℝ) ^ 221232 * (2 : ℝ) ^ 42 = (2 : ℝ) ^ 221274 := by
    rw [← pow_add]
  exact hmono1.trans (hmono2.trans hfin.le)

/-- A linear-in-log comparison used to absorb an additive constant into a
multiplicative factor that is at least one. -/
theorem mul_le_mul_of_one_le_add {a b D : ℝ} (hb : 0 ≤ b) (hD : 1 ≤ D) :
    a * D + b ≤ (a + b) * D := by nlinarith

/-- **One detector block, from the base quadratic estimate.** Suppose the base
estimate `h(q) ≤ C · R(q)² · (1 + log R(q))²` holds at the chart point `q`, that
the height of `t` exceeds that of `q` by at most `log 7`, that `R(q)` exceeds
the block radical `M` at most by the exceptional factor `2029147`, and that
`M ≥ 1`. Then the height at `t` is bounded by the one-block constant
`(C + log 7) · 2029147²` times `M² · (22 + log M)²`.

The `22` is not a loss: `log R ≤ 21 + log M` turns the base shape
`(1 + log R)²` into `(22 + log M)²`, and `22 + log M = 22(1 + log M/2)`, so the
shape is preserved through the two-block multiplication below. -/
theorem logHeight₁_le_blockRadical_core (C : ℝ) (hC0 : 0 ≤ C)
    (hquad : sourceContactQuadraticPremise C) {t q : ℚ} {M : ℝ}
    (hchart : Height.logHeight₁ t ≤ Height.logHeight₁ q + Real.log 7)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2401 : q ≠ 2401) (hq32 : q ≠ -(343 : ℚ) / 32)
    (hM1 : 1 ≤ M)
    (hRle : (sourceContactOddRadical q : ℝ) ≤ 2029147 * M) :
    Height.logHeight₁ t ≤ sourceQuadraticBlockConstant C * M ^ 2 *
      (22 + Real.log M) ^ 2 := by
  set R : ℝ := (sourceContactOddRadical q : ℝ) with hR
  have hR0 : 0 < R := by rw [hR]; exact_mod_cast sourceContactOddRadical_pos q
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact_mod_cast (show (1 : ℕ) ≤ sourceContactOddRadical q from sourceContactOddRadical_pos q)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hu0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  -- the additive cost of the exceptional factor
  have hRlog : Real.log R ≤ 21 + Real.log M := by
    have h1 : Real.log R ≤ Real.log (2029147 * M) := Real.log_le_log hR0 hRle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith [log_sourceDetectorException_le]
  have hfac1 : R ^ 2 ≤ (2029147 : ℝ) ^ 2 * M ^ 2 := by
    have h1 : R ^ 2 ≤ (2029147 * M) ^ 2 := pow_le_pow_left₀ hR0.le hRle 2
    calc R ^ 2 ≤ (2029147 * M) ^ 2 := h1
      _ = (2029147 : ℝ) ^ 2 * M ^ 2 := by ring
  have hfac2 : (1 + Real.log R) ^ 2 ≤ (22 + Real.log M) ^ 2 := by
    have h1 : 1 + Real.log R ≤ 22 + Real.log M := by linarith
    have h2 : (0 : ℝ) ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR1]
    exact pow_le_pow_left₀ h2 h1 2
  -- the base quadratic estimate
  have hq := hquad q hq0 hq1 hq2401 hq32
  -- the multiplicative factor of the block radical is at least one
  have hbig : (1 : ℝ) ≤ M ^ 2 * (22 + Real.log M) ^ 2 := by
    have h1 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (22 + Real.log M) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hsq0 : (0 : ℝ) ≤ (22 + Real.log M) ^ 2 := by positivity
  have hE1 : (1 : ℝ) ≤ (2029147 : ℝ) ^ 2 := by norm_num
  have hbigE : (1 : ℝ) ≤ (2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2 := by
    nlinarith [hbig, hE1]
  have hRq : R ^ 2 * (1 + Real.log R) ^ 2 ≤
      (2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2 := by
    calc R ^ 2 * (1 + Real.log R) ^ 2
        ≤ ((2029147 : ℝ) ^ 2 * M ^ 2) * ((22 + Real.log M) ^ 2) :=
          mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ = (2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2 := by ring
  -- assemble the two losses
  have step1 : Height.logHeight₁ t ≤ C * (R ^ 2 * (1 + Real.log R) ^ 2) + Real.log 7 := by
    linarith [hchart, hq]
  have step2 : C * (R ^ 2 * (1 + Real.log R) ^ 2) ≤
      C * ((2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2) :=
    mul_le_mul_of_nonneg_left hRq hC0
  have step3 : C * ((2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2) + Real.log 7 ≤
      (C + Real.log 7) * ((2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2) :=
    mul_le_mul_of_one_le_add hlog7 hbigE
  have hfin : Height.logHeight₁ t ≤
      (C + Real.log 7) * (2029147 : ℝ) ^ 2 * M ^ 2 * (22 + Real.log M) ^ 2 := by
    linarith [step1, step2, step3]
  rwa [sourceQuadraticBlockConstant_eq]

/-- **The base block `false`.** -/
theorem logHeight₁_le_blockRadical_false (C : ℝ) (hC0 : 0 ≤ C)
    (hquad : sourceContactQuadraticPremise C) (t : ℚ) (ht : t ≠ 0)
    (hcont : ∀ i : Fin 5, t ≠ balancedContact i) :
    Height.logHeight₁ t ≤ sourceQuadraticBlockConstant C *
        (detectorBlockRadical t false : ℝ) ^ 2 *
        (22 + Real.log (detectorBlockRadical t false : ℝ)) ^ 2 := by
  have hlog37 : Real.log 3 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
  refine logHeight₁_le_blockRadical_core C hC0 hquad (M := (detectorBlockRadical t false : ℝ))
    ?_ (sourceMobius_ne_zero t (hcont 1)) (sourceMobius_ne_one t (hcont 2))
    (sourceMobius_ne_2401 t (hcont 3)) (sourceMobius_ne_neg_343 t (hcont 4))
    (by exact_mod_cast detectorBlockRadical_one_le t false) ?_
  · exact (logHeight₁_le_sourceMobius_add t ht).trans (by linarith)
  · exact_mod_cast sourceContactOddRadical_le_2029147_mul_detectorBlockRadical t hcont

/-- **The reflected block `true`.** -/
theorem logHeight₁_le_blockRadical_true (C : ℝ) (hC0 : 0 ≤ C)
    (hquad : sourceContactQuadraticPremise C) (t : ℚ) (ht : t ≠ 2)
    (hright : ∀ i : Fin 5, t ≠ 2 - balancedContact i) :
    Height.logHeight₁ t ≤ sourceQuadraticBlockConstant C *
        (detectorBlockRadical t true : ℝ) ^ 2 *
        (22 + Real.log (detectorBlockRadical t true : ℝ)) ^ 2 := by
  have hright' : ∀ i : Fin 5, 2 - t ≠ balancedContact i :=
    fun i hh => hright i (by linarith)
  refine logHeight₁_le_blockRadical_core C hC0 hquad (M := (detectorBlockRadical t true : ℝ))
    (logHeight₁_le_sourceMobius_reflect_add t ht)
    (sourceMobius_ne_zero (2 - t) (hright' 1)) (sourceMobius_ne_one (2 - t) (hright' 2))
    (sourceMobius_ne_2401 (2 - t) (hright' 3)) (sourceMobius_ne_neg_343 (2 - t) (hright' 4))
    (by exact_mod_cast detectorBlockRadical_one_le t true) ?_
  have h1 := sourceContactOddRadical_le_2029147_mul_detectorBlockRadical (2 - t) hright'
  rw [← detectorBlockRadical_true_eq t] at h1
  exact_mod_cast h1

/-- **The exact `K₂` comparison bound from the sharp base quadratic estimate.**
The manuscript's sharp base estimate `h(q) ≤ C · M₅(q)² · (1+log M₅(q))²` with
`C ≤ 2^221231`, together with the additive height losses `log 3 ≤ log 7 ≤ 2` of
the two inverse chart maps and the finite exceptional factor `2029147`, yields
the comparison bound `h(t) ≤ 2^221274 · M₂°(t) · (22 + ½ log M₂°(t))²` — the
same `K₂` as `detectorContact_height_le_of_blockInput`, without assuming the
block input. -/
theorem detectorContact_height_le_of_quadratic (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231) (hquad : sourceContactQuadraticPremise C)
    (t : ℚ) (hleft : ∀ i : Fin 5, t ≠ balancedContact i)
    (hright : ∀ i : Fin 5, t ≠ 2 - balancedContact i) :
    Height.logHeight₁ t ≤ sourceComparisonK₂ * (detectorContactRadical t : ℝ) *
      (22 + Real.log (detectorContactRadical t : ℝ) / 2) ^ 2 := by
  have ht0 : t ≠ 0 := fun h => hleft 0 (by simpa [balancedContact] using h)
  have ht2 : t ≠ 2 := fun h => hright 0 (by simpa [balancedContact] using h)
  -- the two block estimates
  have h0 := logHeight₁_le_blockRadical_false C hC0 hquad t ht0 hleft
  have h1 := logHeight₁_le_blockRadical_true C hC0 hquad t ht2 hright
  have hDle := sourceQuadraticBlockConstant_le_comparison hC
  have hD0 : (0 : ℝ) ≤ sourceQuadraticBlockConstant C :=
    sourceQuadraticBlockConstant_nonneg hC0
  set u : ℝ := Real.log (detectorBlockRadical t false : ℝ) with hu
  set v : ℝ := Real.log (detectorBlockRadical t true : ℝ) with hv
  have hM0 : (1 : ℝ) ≤ (detectorBlockRadical t false : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t false
  have hM1 : (1 : ℝ) ≤ (detectorBlockRadical t true : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t true
  have hu0 : 0 ≤ u := Real.log_nonneg hM0
  have hv0 : 0 ≤ v := Real.log_nonneg hM1
  have hprod : ((detectorContactRadical t : ℕ) : ℝ) =
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) := by
    rw [detectorContactRadical_eq_mul_blockRadical, Nat.cast_mul]
  -- multiply the two block estimates
  have hsquare : Height.logHeight₁ t ^ 2 ≤
      (sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C) *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) ^ 2 *
        ((22 + u) ^ 2 * (22 + v) ^ 2) := by
    have hnn : 0 ≤ Height.logHeight₁ t := Height.zero_le_logHeight₁ t
    have hb : (0 : ℝ) ≤ sourceQuadraticBlockConstant C *
        (detectorBlockRadical t false : ℝ) ^ 2 * (22 + u) ^ 2 := by positivity
    have := mul_le_mul h0 h1 hnn hb
    calc Height.logHeight₁ t ^ 2 = Height.logHeight₁ t * Height.logHeight₁ t := sq _
      _ ≤ (sourceQuadraticBlockConstant C * (detectorBlockRadical t false : ℝ) ^ 2 *
            (22 + u) ^ 2) *
          (sourceQuadraticBlockConstant C * (detectorBlockRadical t true : ℝ) ^ 2 *
            (22 + v) ^ 2) := this
      _ = _ := by ring
  -- the two logarithmic factors combine by AM-GM
  have hamgm : (22 + u) ^ 2 * (22 + v) ^ 2 ≤ (22 + (u + v) / 2) ^ 4 := by
    have hA : (22 + u) * (22 + v) ≤ (22 + (u + v) / 2) ^ 2 := by
      nlinarith [sq_nonneg (u - v)]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (22 + u) * (22 + v)) hA 2
    calc (22 + u) ^ 2 * (22 + v) ^ 2 = ((22 + u) * (22 + v)) ^ 2 := by ring
      _ ≤ ((22 + (u + v) / 2) ^ 2) ^ 2 := this
      _ = (22 + (u + v) / 2) ^ 4 := by ring
  -- nonnegativity bookkeeping
  have hbM0 : (0 : ℝ) ≤ (detectorBlockRadical t false : ℝ) := by positivity
  have hbM1 : (0 : ℝ) ≤ (detectorBlockRadical t true : ℝ) := by positivity
  have hprod0 : (0 : ℝ) ≤
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) :=
    mul_nonneg hbM0 hbM1
  have hKpos : (0 : ℝ) ≤ sourceComparisonK₂ := by
    rw [sourceComparisonK₂, sourceContactDyadic_eq]; positivity
  have hL0 : (0 : ℝ) ≤ 22 + (u + v) / 2 := by linarith
  -- combine everything and extract the square root
  have htarget : Height.logHeight₁ t ^ 2 ≤
      (sourceComparisonK₂ *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (22 + (u + v) / 2) ^ 2) ^ 2 := by
    have hmid1 : sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C *
          ((detectorBlockRadical t false : ℝ) *
            (detectorBlockRadical t true : ℝ)) ^ 2 ≤
        sourceComparisonK₂ ^ 2 *
          ((detectorBlockRadical t false : ℝ) *
            (detectorBlockRadical t true : ℝ)) ^ 2 := by
      have h2 : sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C ≤
          sourceComparisonK₂ ^ 2 := by
        have := mul_le_mul hDle hDle (sourceQuadraticBlockConstant_nonneg hC0) hKpos
        calc sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C
            ≤ sourceComparisonK₂ * sourceComparisonK₂ := this
          _ = sourceComparisonK₂ ^ 2 := by ring
      exact mul_le_mul h2 (le_refl _) (sq_nonneg _) (by positivity)
    have hmid : Height.logHeight₁ t ^ 2 ≤ sourceComparisonK₂ ^ 2 *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) ^ 2 *
        (22 + (u + v) / 2) ^ 4 :=
      hsquare.trans (mul_le_mul hmid1 hamgm
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by positivity) (sq_nonneg _)))
    calc Height.logHeight₁ t ^ 2
        ≤ sourceComparisonK₂ ^ 2 *
            ((detectorBlockRadical t false : ℝ) *
              (detectorBlockRadical t true : ℝ)) ^ 2 *
            (22 + (u + v) / 2) ^ 4 := hmid
      _ = (sourceComparisonK₂ *
              ((detectorBlockRadical t false : ℝ) *
                (detectorBlockRadical t true : ℝ)) *
              (22 + (u + v) / 2) ^ 2) ^ 2 := by ring
  have hb0 : (0 : ℝ) ≤ sourceComparisonK₂ *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (22 + (u + v) / 2) ^ 2 := by positivity
  have hmain : Height.logHeight₁ t ≤ sourceComparisonK₂ *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (22 + (u + v) / 2) ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hb0 htarget
  -- rewrite the logarithm of the detector radical
  have hlogM : Real.log (detectorContactRadical t : ℝ) = u + v := by
    rw [hprod, Real.log_mul (by positivity) (by positivity)]
  rw [hlogM, hprod]
  exact hmain

/-! ## The three actual detector arguments of the old rows -/

/-- **The exact `K₂` comparison bound at the three detector arguments**, from
the base quadratic estimate instead of the block input. -/
theorem oldRows_detectorContact_height_le_of_quadratic (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231) (hquad : sourceContactQuadraticPremise C)
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    Height.logHeight₁ (contactArgument x i) ≤
      sourceComparisonK₂ * (detectorContactRadical (contactArgument x i) : ℝ) *
        (22 + Real.log (detectorContactRadical (contactArgument x i) : ℝ) / 2) ^ 2 :=
  detectorContact_height_le_of_quadratic C hC0 hC hquad _
    (fun k => contactArgument_ne_tenContactRoot h i k false)
    (fun k => contactArgument_ne_tenContactRoot h i k true)

/-- The same bound in the exact shape consumed by
`sourceFixedSoundness_den_one`. -/
theorem oldRows_detectorHeight_comparison_of_quadratic (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231) (hquad : sourceContactQuadraticPremise C)
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    ∀ i : Fin 3, Height.logHeight₁ (contactArgument x i) ≤
      sourceComparisonK₂ *
        ((fun j : Fin 3 => detectorContactRadical (contactArgument x j)) i : ℝ) *
        (22 + Real.log
          ((fun j : Fin 3 => detectorContactRadical (contactArgument x j)) i : ℝ) / 2) ^ 2 :=
  fun i => oldRows_detectorContact_height_le_of_quadratic C hC0 hC hquad h i

end Quartic.Detector

namespace Quartic

open Quartic.Detector

theorem blockRadical_weaken_shape {t : ℚ} {K M : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M)
    (h : Height.logHeight₁ t ≤ K * M ^ 2 * (22 + Real.log M) ^ 2) :
    Height.logHeight₁ t ≤ (22 ^ 2 * K) * M ^ 2 * (1 + Real.log M) ^ 2 := by
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have hw : (22 + Real.log M) ^ 2 ≤ 22 ^ 2 * (1 + Real.log M) ^ 2 := by
    have h1 : 22 + Real.log M ≤ 22 * (1 + Real.log M) := by linarith
    have h2 : (0 : ℝ) ≤ 22 + Real.log M := by linarith
    calc (22 + Real.log M) ^ 2 ≤ (22 * (1 + Real.log M)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = 22 ^ 2 * (1 + Real.log M) ^ 2 := by ring
  refine h.trans ?_
  calc K * M ^ 2 * (22 + Real.log M) ^ 2 ≤ K * M ^ 2 * (22 ^ 2 * (1 + Real.log M) ^ 2) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (22 ^ 2 * K) * M ^ 2 * (1 + Real.log M) ^ 2 := by ring

/-- **The old block input follows from the base estimate, at `22²` times the
sharp one-block constant.** This documents why the sharp comparison must avoid
the block input: the input's shape `(1 + log M)²` is normalized differently
from the `(22 + log M)²` shape that the two-block multiplication produces, so
passing through the input costs a factor `22²` (and the constant
`22² · (C + log 7) · 2029147²` is far above `2^221231`, hence cannot give the
sharp `K₂`). -/
theorem sourceDetectorBlockHeightInput_of_quadratic {C : ℝ} (hC0 : 0 ≤ C)
    (hquad : sourceContactQuadraticPremise C) :
    sourceDetectorBlockHeightInput (22 ^ 2 * sourceQuadraticBlockConstant C) := by
  intro t hleft hright
  have ht0 : t ≠ 0 := fun h => hleft 0 (by simpa [balancedContact] using h)
  have ht2 : t ≠ 2 := fun h => hright 0 (by simpa [balancedContact] using h)
  have hK0 : (0 : ℝ) ≤ sourceQuadraticBlockConstant C :=
    sourceQuadraticBlockConstant_nonneg hC0
  exact ⟨blockRadical_weaken_shape hK0 (by exact_mod_cast detectorBlockRadical_one_le t false)
      (logHeight₁_le_blockRadical_false C hC0 hquad t ht0 hleft),
    blockRadical_weaken_shape hK0 (by exact_mod_cast detectorBlockRadical_one_le t true)
      (logHeight₁_le_blockRadical_true C hC0 hquad t ht2 hright)⟩

/-- The comparison bound in the `(1 + log)`-normalized shape, which is what the
two-block multiplication produces before the final constant comparison. -/
theorem detectorContact_height_le_of_quadratic_log (C : ℝ) (hC0 : 0 ≤ C)
    (hquad : sourceContactQuadraticPremise C) (t : ℚ)
    (hleft : ∀ i : Fin 5, t ≠ balancedContact i)
    (hright : ∀ i : Fin 5, t ≠ 2 - balancedContact i) :
    Height.logHeight₁ t ≤ sourceQuadraticBlockConstant C *
      (detectorContactRadical t : ℝ) *
      (22 + Real.log (detectorContactRadical t : ℝ) / 2) ^ 2 := by
  have ht0 : t ≠ 0 := fun h => hleft 0 (by simpa [balancedContact] using h)
  have ht2 : t ≠ 2 := fun h => hright 0 (by simpa [balancedContact] using h)
  have h0 := logHeight₁_le_blockRadical_false C hC0 hquad t ht0 hleft
  have h1 := logHeight₁_le_blockRadical_true C hC0 hquad t ht2 hright
  have hD0 : (0 : ℝ) ≤ sourceQuadraticBlockConstant C :=
    sourceQuadraticBlockConstant_nonneg hC0
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  set u : ℝ := Real.log (detectorBlockRadical t false : ℝ) with hu
  set v : ℝ := Real.log (detectorBlockRadical t true : ℝ) with hv
  have hM0 : (1 : ℝ) ≤ (detectorBlockRadical t false : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t false
  have hM1 : (1 : ℝ) ≤ (detectorBlockRadical t true : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t true
  have hprod : ((detectorContactRadical t : ℕ) : ℝ) =
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) := by
    rw [detectorContactRadical_eq_mul_blockRadical, Nat.cast_mul]
  have hsquare : Height.logHeight₁ t ^ 2 ≤
      (sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C) *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) ^ 2 *
        ((22 + u) ^ 2 * (22 + v) ^ 2) := by
    have hnn : 0 ≤ Height.logHeight₁ t := Height.zero_le_logHeight₁ t
    have hb : (0 : ℝ) ≤ sourceQuadraticBlockConstant C *
        (detectorBlockRadical t false : ℝ) ^ 2 * (22 + u) ^ 2 := by positivity
    have := mul_le_mul h0 h1 hnn hb
    calc Height.logHeight₁ t ^ 2 = Height.logHeight₁ t * Height.logHeight₁ t := sq _
      _ ≤ (sourceQuadraticBlockConstant C * (detectorBlockRadical t false : ℝ) ^ 2 *
            (22 + u) ^ 2) *
          (sourceQuadraticBlockConstant C * (detectorBlockRadical t true : ℝ) ^ 2 *
            (22 + v) ^ 2) := this
      _ = _ := by ring
  have hamgm : (22 + u) ^ 2 * (22 + v) ^ 2 ≤ (22 + (u + v) / 2) ^ 4 := by
    have hA : (22 + u) * (22 + v) ≤ (22 + (u + v) / 2) ^ 2 := by
      nlinarith [sq_nonneg (u - v)]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (22 + u) * (22 + v)) hA 2
    calc (22 + u) ^ 2 * (22 + v) ^ 2 = ((22 + u) * (22 + v)) ^ 2 := by ring
      _ ≤ ((22 + (u + v) / 2) ^ 2) ^ 2 := this
      _ = (22 + (u + v) / 2) ^ 4 := by ring
  have hprod0 : (0 : ℝ) ≤
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) := by
    positivity
  have htarget : Height.logHeight₁ t ^ 2 ≤
      (sourceQuadraticBlockConstant C *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (22 + (u + v) / 2) ^ 2) ^ 2 := by
    calc Height.logHeight₁ t ^ 2
        ≤ (sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C) *
            ((detectorBlockRadical t false : ℝ) *
              (detectorBlockRadical t true : ℝ)) ^ 2 *
            ((22 + u) ^ 2 * (22 + v) ^ 2) := hsquare
      _ ≤ (sourceQuadraticBlockConstant C * sourceQuadraticBlockConstant C) *
            ((detectorBlockRadical t false : ℝ) *
              (detectorBlockRadical t true : ℝ)) ^ 2 *
            (22 + (u + v) / 2) ^ 4 := by
          refine mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (sourceQuadraticBlockConstant C *
              ((detectorBlockRadical t false : ℝ) *
                (detectorBlockRadical t true : ℝ)) *
              (22 + (u + v) / 2) ^ 2) ^ 2 := by ring
  have hb0 : (0 : ℝ) ≤ sourceQuadraticBlockConstant C *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (22 + (u + v) / 2) ^ 2 := by positivity
  have hmain : Height.logHeight₁ t ≤ sourceQuadraticBlockConstant C *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (22 + (u + v) / 2) ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hb0 htarget
  have hlogM : Real.log (detectorContactRadical t : ℝ) = u + v := by
    rw [hprod, Real.log_mul (by positivity) (by positivity)]
  rw [hlogM, hprod]
  exact hmain

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
