/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Quartic.PadicPole

namespace Quartic

theorem sourcePrime149 : Nat.Prime 149 := by decide

local instance : Fact (Nat.Prime 149) := ⟨sourcePrime149⟩

theorem sourcePadicValNat (n : ℕ) (hn : ¬ (149 : ℕ) ∣ n) :
    padicValRat 149 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast multiplicity_eq_zero_of_not_dvd hn

theorem sourcePadicVal51 : padicValRat 149 (51 : ℚ) = 0 :=
  sourcePadicValNat 51 (by norm_num)

def sourceBeta (X : ℚ) : ℚ := 51 * X ^ 2 + 2504

def sourceRNormalizer (X : ℚ) : ℚ :=
  sourceBeta X * (sourceBeta X - 1) * (sourceBeta X - 2401) *
    (32 * sourceBeta X + 343) * (2 * sourceBeta X - 1)

/-- For an integer source parameter, the normalizer is represented by the
corresponding explicit integer polynomial. This exposes its integrality for
finite-place preparation without asserting integrality for arbitrary rational
parameters. -/
theorem sourceRNormalizer_intCast (z : ℤ) :
    sourceRNormalizer (z : ℚ) =
      (((51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
        (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
        (102 * z ^ 2 + 5007) : ℤ) : ℚ) := by
  unfold sourceRNormalizer sourceBeta
  push_cast
  ring

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An integer not divisible by 17 has zero rational 17-adic valuation. -/
theorem sourcePadicValInt_seventeen_of_mod_ne_zero (n : ℤ)
    (hn : (n : ZMod 17) ≠ 0) : padicValRat 17 (n : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hndvd : ¬ (17 : ℤ) ∣ n := by
    intro hdvd
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd)
  have hval := padicValInt.eq_zero_of_not_dvd hndvd
  exact_mod_cast hval

theorem sourceIntCast_ne_zero_of_mod_ne_zero (n : ℤ)
    (hn : (n : ZMod 17) ≠ 0) : (n : ℚ) ≠ 0 := by
  intro hz
  have hzi : n = 0 := by exact_mod_cast hz
  exact hn (by simp [hzi])

theorem sourcePadicValInt_three_of_mod_ne_zero (n : ℤ)
    (hn : (n : ZMod 3) ≠ 0) : padicValRat 3 (n : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hndvd : ¬ (3 : ℤ) ∣ n := by
    intro hdvd
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd)
  have hval := padicValInt.eq_zero_of_not_dvd hndvd
  exact_mod_cast hval

theorem sourceIntCast_ne_zero_three_of_mod_ne_zero (n : ℤ)
    (hn : (n : ZMod 3) ≠ 0) : (n : ℚ) ≠ 0 := by
  intro hz
  have hzi : n = 0 := by exact_mod_cast hz
  exact hn (by simp [hzi])

/-- The quadratic beta factor is a 17-adic unit for every integer source
parameter: modulo 17 it is the constant 5. -/
theorem sourceBeta_valuation_seventeen_of_int (z : ℤ) :
    padicValRat 17 (sourceBeta (z : ℚ)) = 0 := by
  have hcast : sourceBeta (z : ℚ) = ((51 * z ^ 2 + 2504 : ℤ) : ℚ) := by
    unfold sourceBeta
    push_cast
    ring
  rw [hcast]
  apply sourcePadicValInt_seventeen_of_mod_ne_zero
  have h51 : (51 : ZMod 17) = 0 := by decide
  have h2504 : (2504 : ZMod 17) = 5 := by decide
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h51, h2504,
    zero_mul, zero_add]
  exact (by decide : (5 : ZMod 17) ≠ 0)

/-- The normalizer's five integer factors are all 17-adic units for integer
source parameters, as their residues are 5, 4, 1, 10, and 9. -/
theorem sourceRNormalizer_int_mod_seventeen (z : ℤ) :
    (((51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) : ℤ) : ZMod 17) = 15 := by
  let a : ℤ := 51 * z ^ 2 + 2504
  let b : ℤ := 51 * z ^ 2 + 2503
  let c : ℤ := 51 * z ^ 2 + 103
  let d : ℤ := 1632 * z ^ 2 + 80471
  let e : ℤ := 102 * z ^ 2 + 5007
  have ha : (a : ZMod 17) = 5 := by
    dsimp [a]
    have hc : (51 : ZMod 17) = 0 := by decide
    have hk : (2504 : ZMod 17) = 5 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hb : (b : ZMod 17) = 4 := by
    dsimp [b]
    have hc : (51 : ZMod 17) = 0 := by decide
    have hk : (2503 : ZMod 17) = 4 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hc : (c : ZMod 17) = 1 := by
    dsimp [c]
    have hcoef : (51 : ZMod 17) = 0 := by decide
    have hk : (103 : ZMod 17) = 1 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hcoef, hk,
      zero_mul, zero_add]
  have hd : (d : ZMod 17) = 10 := by
    dsimp [d]
    have hcoef : (1632 : ZMod 17) = 0 := by decide
    have hk : (80471 : ZMod 17) = 10 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hcoef, hk,
      zero_mul, zero_add]
  have he : (e : ZMod 17) = 9 := by
    dsimp [e]
    have hcoef : (102 : ZMod 17) = 0 := by decide
    have hk : (5007 : ZMod 17) = 9 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hcoef, hk,
      zero_mul, zero_add]
  have hprod :
      (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
        (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
        (102 * z ^ 2 + 5007) = a * b * c * d * e := by
    dsimp [a, b, c, d, e]
  rw [hprod]
  simp only [Int.cast_mul]
  rw [ha, hb, hc, hd, he]
  decide

/-- The source normalizer has residue 15 at 17 for integer source inputs;
this implies its 17-adic valuation is zero. -/
theorem sourceRNormalizer_valuation_seventeen_of_int (z : ℤ) :
    padicValRat 17 (sourceRNormalizer (z : ℚ)) = 0 := by
  rw [sourceRNormalizer_intCast]
  simp only [Int.cast_mul]
  let a : ℤ := 51 * z ^ 2 + 2504
  let b : ℤ := 51 * z ^ 2 + 2503
  let c : ℤ := 51 * z ^ 2 + 103
  let d : ℤ := 1632 * z ^ 2 + 80471
  let e : ℤ := 102 * z ^ 2 + 5007
  have ha : (a : ZMod 17) = 5 := by
    dsimp [a]
    have hc : (51 : ZMod 17) = 0 := by decide
    have hk : (2504 : ZMod 17) = 5 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hb : (b : ZMod 17) = 4 := by
    dsimp [b]
    have hc : (51 : ZMod 17) = 0 := by decide
    have hk : (2503 : ZMod 17) = 4 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hc : (c : ZMod 17) = 1 := by
    dsimp [c]
    have hc : (51 : ZMod 17) = 0 := by decide
    have hk : (103 : ZMod 17) = 1 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hd : (d : ZMod 17) = 10 := by
    dsimp [d]
    have hc : (1632 : ZMod 17) = 0 := by decide
    have hk : (80471 : ZMod 17) = 10 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have he : (e : ZMod 17) = 9 := by
    dsimp [e]
    have hc : (102 : ZMod 17) = 0 := by decide
    have hk : (5007 : ZMod 17) = 9 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hc, hk,
      zero_mul, zero_add]
  have hane : (a : ℚ) ≠ 0 := sourceIntCast_ne_zero_of_mod_ne_zero a (by rw [ha]; decide)
  have hbne : (b : ℚ) ≠ 0 := sourceIntCast_ne_zero_of_mod_ne_zero b (by rw [hb]; decide)
  have hcne : (c : ℚ) ≠ 0 := sourceIntCast_ne_zero_of_mod_ne_zero c (by rw [hc]; decide)
  have hdne : (d : ℚ) ≠ 0 := sourceIntCast_ne_zero_of_mod_ne_zero d (by rw [hd]; decide)
  have hene : (e : ℚ) ≠ 0 := sourceIntCast_ne_zero_of_mod_ne_zero e (by rw [he]; decide)
  have hav : padicValRat 17 (a : ℚ) = 0 := sourcePadicValInt_seventeen_of_mod_ne_zero a (by rw [ha]; decide)
  have hbv : padicValRat 17 (b : ℚ) = 0 := sourcePadicValInt_seventeen_of_mod_ne_zero b (by rw [hb]; decide)
  have hcv : padicValRat 17 (c : ℚ) = 0 := sourcePadicValInt_seventeen_of_mod_ne_zero c (by rw [hc]; decide)
  have hdv : padicValRat 17 (d : ℚ) = 0 := sourcePadicValInt_seventeen_of_mod_ne_zero d (by rw [hd]; decide)
  have hev : padicValRat 17 (e : ℚ) = 0 := sourcePadicValInt_seventeen_of_mod_ne_zero e (by rw [he]; decide)
  change padicValRat 17 ((a : ℚ) * b * c * d * e) = 0
  rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hane hbne) hcne) hdne) hene,
    padicValRat.mul (mul_ne_zero (mul_ne_zero hane hbne) hcne) hdne,
    padicValRat.mul (mul_ne_zero hane hbne) hcne,
    padicValRat.mul hane hbne, hav, hbv, hcv, hdv, hev]
  norm_num


theorem sourceBeta_ne_zero_of_X_valuation_neg (X : ℚ)
    (hX : padicValRat 149 X < 0) : sourceBeta X ≠ 0 := by
  have hX0 : X ≠ 0 := by
    intro h
    simp [h] at hX
  have hterm : 51 * X ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hX0)
  have hvterm : padicValRat 149 (51 * X ^ 2) = 2 * padicValRat 149 X := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hX0), padicValRat.pow]
    rw [sourcePadicVal51]
    ring
  have hunit : padicValRat 149 (2504 : ℚ) = 0 := sourcePadicValNat 2504 (by norm_num)
  have hsum : sourceBeta X ≠ 0 := by
    apply padic_add_ne_zero_of_valuation_ne 149
    rw [hvterm, hunit]
    omega
  exact hsum

theorem sourceBeta_valuation_of_X_valuation_neg (X : ℚ)
    (hX : padicValRat 149 X < 0) :
    padicValRat 149 (sourceBeta X) = 2 * padicValRat 149 X := by
  have hX0 : X ≠ 0 := by
    intro h
    simp [h] at hX
  have hterm : 51 * X ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hX0)
  have hvterm : padicValRat 149 (51 * X ^ 2) = 2 * padicValRat 149 X := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hX0), padicValRat.pow]
    rw [sourcePadicVal51]
    ring
  have hunit : padicValRat 149 (2504 : ℚ) = 0 := sourcePadicValNat 2504 (by norm_num)
  have hlt : padicValRat 149 (51 * X ^ 2) < padicValRat 149 (2504 : ℚ) := by
    rw [hvterm, hunit]
    omega
  unfold sourceBeta
  rw [padic_add_eq_left_of_valuation_lt 149 hterm (by norm_num) hlt, hvterm]

theorem sourceRNormalizer_valuation_of_X_neg (X : ℚ)
    (hX : padicValRat 149 X < 0) :
    padicValRat 149 (sourceRNormalizer X) = 10 * padicValRat 149 X := by
  let b := sourceBeta X
  have hbval : padicValRat 149 b = 2 * padicValRat 149 X := by
    simpa [b] using sourceBeta_valuation_of_X_valuation_neg X hX
  have hb0 : b ≠ 0 := by
    apply sourceBeta_ne_zero_of_X_valuation_neg X hX
  have hneg1 : padicValRat 149 (-1 : ℚ) = 0 := by simp [padicValRat.neg]
  have hval2401 : padicValRat 149 (2401 : ℚ) = 0 := by
    simpa using sourcePadicValNat 2401 (by norm_num)
  have hneg2401 : padicValRat 149 (-2401 : ℚ) = 0 := by
    simp [padicValRat.neg, hval2401]
  have h1lt : padicValRat 149 b < padicValRat 149 (-1 : ℚ) := by
    rw [hbval, hneg1]
    omega
  have hb1 : padicValRat 149 (b - 1) = padicValRat 149 b := by
    rw [sub_eq_add_neg]
    exact padic_add_eq_left_of_valuation_lt 149 hb0 (by norm_num) h1lt
  have hb1ne : b - 1 ≠ 0 := by
    rw [sub_eq_add_neg]
    exact padic_add_ne_zero_of_valuation_ne 149 (ne_of_lt h1lt)
  have h2401lt : padicValRat 149 b < padicValRat 149 (-2401 : ℚ) := by
    rw [hbval, hneg2401]
    omega
  have hb2401 : padicValRat 149 (b - 2401) = padicValRat 149 b := by
    rw [sub_eq_add_neg]
    exact padic_add_eq_left_of_valuation_lt 149 hb0 (by norm_num) h2401lt
  have hb2401ne : b - 2401 ≠ 0 := by
    rw [sub_eq_add_neg]
    exact padic_add_ne_zero_of_valuation_ne 149 (ne_of_lt h2401lt)
  have h32bval : padicValRat 149 (32 * b) = padicValRat 149 b := by
    rw [padicValRat.mul (by norm_num) hb0]
    have h32 : padicValRat 149 (32 : ℚ) = 0 := by
      simpa using sourcePadicValNat 32 (by norm_num)
    rw [h32, zero_add]
  have h343val : padicValRat 149 (343 : ℚ) = 0 := sourcePadicValNat 343 (by norm_num)
  have h32blt : padicValRat 149 (32 * b) < padicValRat 149 (343 : ℚ) := by
    rw [h32bval, hbval, h343val]
    omega
  have hb4 : padicValRat 149 (32 * b + 343) = padicValRat 149 b := by
    rw [padic_add_eq_left_of_valuation_lt 149 (mul_ne_zero (by norm_num) hb0) (by norm_num) h32blt,
      h32bval]
  have hb4ne : 32 * b + 343 ≠ 0 :=
    padic_add_ne_zero_of_valuation_ne 149 (ne_of_lt h32blt)
  have h2bval : padicValRat 149 (2 * b) = padicValRat 149 b := by
    rw [padicValRat.mul (by norm_num) hb0]
    have h2 : padicValRat 149 (2 : ℚ) = 0 := by
      simpa using sourcePadicValNat 2 (by norm_num)
    rw [h2, zero_add]
  have h2blt : padicValRat 149 (2 * b) < padicValRat 149 (-1 : ℚ) := by
    rw [h2bval, hbval, hneg1]
    omega
  have hb5 : padicValRat 149 (2 * b - 1) = padicValRat 149 b := by
    rw [sub_eq_add_neg]
    rw [padic_add_eq_left_of_valuation_lt 149 (mul_ne_zero (by norm_num) hb0) (by norm_num) h2blt,
      h2bval]
  have hb5ne : 2 * b - 1 ≠ 0 := by
    rw [sub_eq_add_neg]
    exact padic_add_ne_zero_of_valuation_ne 149 (ne_of_lt h2blt)
  have hprod1 : padicValRat 149 (b * (b - 1)) = 2 * padicValRat 149 b := by
    rw [padicValRat.mul hb0 hb1ne, hb1]
    ring
  have hprod2 : padicValRat 149 (b * (b - 1) * (b - 2401)) =
      3 * padicValRat 149 b := by
    rw [padicValRat.mul (mul_ne_zero hb0 hb1ne) hb2401ne, hprod1, hb2401]
    ring
  have hprod3 : padicValRat 149 (b * (b - 1) * (b - 2401) * (32 * b + 343)) =
      4 * padicValRat 149 b := by
    rw [padicValRat.mul (mul_ne_zero (mul_ne_zero hb0 hb1ne) hb2401ne) hb4ne,
      hprod2, hb4]
    ring
  change padicValRat 149
    (b * (b - 1) * (b - 2401) * (32 * b + 343) * (2 * b - 1)) =
      10 * padicValRat 149 X
  rw [padicValRat.mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1ne) hb2401ne) hb4ne) hb5ne,
    hprod3, hb5, hbval]
  ring

theorem sourceBeta_lower_bound (X : ℚ) : (2504 : ℚ) ≤ sourceBeta X := by
  unfold sourceBeta
  nlinarith [sq_nonneg X]

theorem sourceRNormalizer_pos (X : ℚ) : 0 < sourceRNormalizer X := by
  have hb := sourceBeta_lower_bound X
  have hb1 : 0 < sourceBeta X - 1 := by linarith
  have hb2401 : 0 < sourceBeta X - 2401 := by linarith
  have hb4 : 0 < 32 * sourceBeta X + 343 := by positivity
  have hb5 : 0 < 2 * sourceBeta X - 1 := by linarith
  unfold sourceRNormalizer
  positivity

def sourceAN (N : ℕ) : ℚ := (149 : ℚ) ^ (2 * N + 1)

def sourceScalarR (N : ℕ) (X : ℚ) : ℚ :=
  sourceAN N * sourceRNormalizer X /
    (1 + (149 : ℚ) ^ 2 * sourceRNormalizer X)

/-- The integer normalizer is always divisible by four, regardless of the
parity of the integer input. -/
theorem sourceRNormalizer_int_dvd_four (z : ℤ) :
    (4 : ℤ) ∣ (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) := by
  rcases z.even_or_odd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hz : z = 2 * w := by nlinarith [hw]
    refine ⟨(51 * w ^ 2 + 626) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007), ?_⟩
    rw [hz]
    ring
  · have hz : z = 2 * w + 1 := hw
    refine ⟨(51 * z ^ 2 + 2504) * (102 * w ^ 2 + 102 * w + 1277) *
      (102 * w ^ 2 + 102 * w + 77) *
      (1632 * z ^ 2 + 80471) * (102 * z ^ 2 + 5007), ?_⟩
    rw [hz]
    ring

/-- The integer normalizer is never divisible by sixteen. The residue of
its integer polynomial modulo 16 is nonzero for each of the sixteen residue
classes of the parameter. -/
theorem sourceRNormalizer_int_not_dvd_sixteen (z : ℤ) :
    ¬ (16 : ℤ) ∣ (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) := by
  let r := z % 16
  have hr0 : 0 ≤ r := by dsimp [r]; exact Int.emod_nonneg _ (by norm_num)
  have hr16 : r < 16 := by dsimp [r]; exact Int.emod_lt _ (by norm_num)
  have hcast : (z : ZMod 16) = (r : ZMod 16) := by
    dsimp [r]
    rw [← Int.emod_add_mul_ediv z 16]
    have h16 : (16 : ZMod 16) = 0 := ZMod.natCast_self 16
    simp [h16]
  have hne : (((51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) : ℤ) : ZMod 16) ≠ 0 := by
    push_cast
    rw [hcast]
    interval_cases r <;> decide
  intro hdiv
  have hzmod : (((51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) : ℤ) : ZMod 16) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
  exact hne hzmod

theorem sourceRNormalizer_valuation_ge_two_of_int (z : ℤ) :
    2 ≤ padicValRat 2 (sourceRNormalizer (z : ℚ)) := by
  rw [sourceRNormalizer_intCast, padicValRat.of_int]
  let rZ : ℤ := (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
    (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) * (102 * z ^ 2 + 5007)
  have hdiv : (2 : ℤ) ^ 2 ∣ rZ := by
    dsimp [rZ]
    exact sourceRNormalizer_int_dvd_four z
  have hval := (padicValInt_dvd_iff (p := 2) 2 _).mp hdiv
  rcases hval with hz | hval
  · have hR0 : sourceRNormalizer (z : ℚ) ≠ 0 :=
      ne_of_gt (sourceRNormalizer_pos (z : ℚ))
    exfalso
    apply hR0
    rw [sourceRNormalizer_intCast]
    exact_mod_cast hz
  · exact_mod_cast hval

/-- The integer normalizer has exact 2-adic valuation two or three. Its
universal divisibility by four gives the lower bound, while the finite
residue check modulo sixteen gives the upper bound. -/
theorem sourceRNormalizer_valuation_two_or_three_of_int (z : ℤ) :
    padicValRat 2 (sourceRNormalizer (z : ℚ)) = 2 ∨
      padicValRat 2 (sourceRNormalizer (z : ℚ)) = 3 := by
  have hR0 : sourceRNormalizer (z : ℚ) ≠ 0 :=
    ne_of_gt (sourceRNormalizer_pos (z : ℚ))
  have hnotdiv := sourceRNormalizer_int_not_dvd_sixteen z
  have hnotfour : ¬ (2 : ℤ) ^ 4 ∣
      (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
      (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
      (102 * z ^ 2 + 5007) := by
    simpa using hnotdiv
  let rZ : ℤ := (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
    (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) *
    (102 * z ^ 2 + 5007)
  have hval_lt : padicValInt 2 rZ < 4 := by
    have hdiv_iff := padicValInt_dvd_iff (p := 2) 4 rZ
    have hrZ0 : rZ ≠ 0 := by
      intro hz
      apply hR0
      rw [sourceRNormalizer_intCast]
      exact_mod_cast hz
    by_contra h
    have hdiv : (2 : ℤ) ^ 4 ∣ rZ := by
      apply hdiv_iff.mpr
      exact Or.inr (by omega)
    exact hnotfour (by simpa [rZ] using hdiv)
  have hupper : padicValRat 2 (sourceRNormalizer (z : ℚ)) < 4 := by
    rw [sourceRNormalizer_intCast, padicValRat.of_int]
    exact_mod_cast hval_lt
  have hlower := sourceRNormalizer_valuation_ge_two_of_int z
  omega

theorem sourceScalarR_valuation_two_of_normalizer (N : ℕ) (X : ℚ)
    (hRval : 2 ≤ padicValRat 2 (sourceRNormalizer X)) :
    padicValRat 2 (sourceScalarR N X) = padicValRat 2 (sourceRNormalizer X) := by
  have hR0 : sourceRNormalizer X ≠ 0 := ne_of_gt (sourceRNormalizer_pos X)
  have hpval : padicValRat 2 (149 : ℚ) = 0 := by
    rw [show (149 : ℚ) = (149 : ℕ) by norm_num, padicValRat.of_nat]
    exact_mod_cast multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 149)
  have hterm : padicValRat 2 ((149 : ℚ) ^ 2 * sourceRNormalizer X) =
      padicValRat 2 (sourceRNormalizer X) := by
    rw [padicValRat.mul (by norm_num) hR0, padicValRat.pow, hpval]
    norm_num
  have hterm0 : (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) hR0
  have hlt : padicValRat 2 (1 : ℚ) <
      padicValRat 2 ((149 : ℚ) ^ 2 * sourceRNormalizer X) := by
    rw [hterm]
    norm_num
    omega
  have hden0 : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 := by
    apply padic_add_ne_zero_of_valuation_ne 2
    exact ne_of_lt hlt
  have hden : padicValRat 2
      (1 + (149 : ℚ) ^ 2 * sourceRNormalizer X) = 0 := by
    rw [padic_add_eq_left_of_valuation_lt 2 (by norm_num) hterm0 hlt]
    norm_num
  have hA : padicValRat 2 (sourceAN N) = 0 := by
    have hv : padicValRat 2 (149 : ℚ) = 0 := hpval
    unfold sourceAN
    rw [padicValRat.pow, hv]
    norm_num
  have hnum0 : sourceAN N * sourceRNormalizer X ≠ 0 := by
    apply mul_ne_zero
    · unfold sourceAN
      positivity
    · exact hR0
  have hnum : padicValRat 2 (sourceAN N * sourceRNormalizer X) =
      padicValRat 2 (sourceRNormalizer X) := by
    rw [padicValRat.mul (by unfold sourceAN; positivity) hR0, hA]
    norm_num
  unfold sourceScalarR
  rw [padicValRat.div hnum0 hden0, hnum, hden]
  norm_num

/-- Integer source parameters induce scalarized values with 2-adic
valuation at least two, uniformly in the scalar index. -/
theorem sourceScalarR_valuation_ge_two_of_int (N : ℕ) (z : ℤ) :
    2 ≤ padicValRat 2 (sourceScalarR N (z : ℚ)) := by
  have hval := sourceScalarR_valuation_two_of_normalizer N (z : ℚ)
    (sourceRNormalizer_valuation_ge_two_of_int z)
  rw [hval]
  exact sourceRNormalizer_valuation_ge_two_of_int z

theorem sourceScalarR_valuation_two_or_three_of_int (N : ℕ) (z : ℤ) :
    padicValRat 2 (sourceScalarR N (z : ℚ)) = 2 ∨
      padicValRat 2 (sourceScalarR N (z : ℚ)) = 3 := by
  rw [sourceScalarR_valuation_two_of_normalizer N (z : ℚ)
    (sourceRNormalizer_valuation_ge_two_of_int z)]
  exact sourceRNormalizer_valuation_two_or_three_of_int z

/-- For every integer source parameter, the normalizer has 3-adic
valuation one. The first four factors are units; the final factor is exactly
three times a unit. -/
theorem sourceRNormalizer_valuation_three_of_int (z : ℤ) :
    padicValRat 3 (sourceRNormalizer (z : ℚ)) = 1 := by
  rw [sourceRNormalizer_intCast]
  simp only [Int.cast_mul]
  let a : ℤ := 51 * z ^ 2 + 2504
  let b : ℤ := 51 * z ^ 2 + 2503
  let c : ℤ := 51 * z ^ 2 + 103
  let d : ℤ := 1632 * z ^ 2 + 80471
  let e : ℤ := 102 * z ^ 2 + 5007
  let k : ℤ := 34 * z ^ 2 + 1669
  have ha : (a : ZMod 3) = 2 := by
    dsimp [a]
    have h1 : (51 : ZMod 3) = 0 := by decide
    have h2 : (2504 : ZMod 3) = 2 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2,
      zero_mul, zero_add]
  have hb : (b : ZMod 3) = 1 := by
    dsimp [b]
    have h1 : (51 : ZMod 3) = 0 := by decide
    have h2 : (2503 : ZMod 3) = 1 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2,
      zero_mul, zero_add]
  have hc : (c : ZMod 3) = 1 := by
    dsimp [c]
    have h1 : (51 : ZMod 3) = 0 := by decide
    have h2 : (103 : ZMod 3) = 1 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2,
      zero_mul, zero_add]
  have hd : (d : ZMod 3) = 2 := by
    dsimp [d]
    have h1 : (1632 : ZMod 3) = 0 := by decide
    have h2 : (80471 : ZMod 3) = 2 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2,
      zero_mul, zero_add]
  have hk : (k : ZMod 3) ≠ 0 := by
    dsimp [k]
    have h1 : (34 : ZMod 3) = 1 := by decide
    have h2 : (1669 : ZMod 3) = 1 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2,
      Int.cast_pow, one_mul]
    let x : ZMod 3 := z
    change x ^ 2 + 1 ≠ 0
    have hxval : x.val < 3 := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x]
    interval_cases hval : x.val <;> norm_num <;> decide
  have hane : (a : ℚ) ≠ 0 := sourceIntCast_ne_zero_three_of_mod_ne_zero a (by rw [ha]; decide)
  have hbne : (b : ℚ) ≠ 0 := sourceIntCast_ne_zero_three_of_mod_ne_zero b (by rw [hb]; decide)
  have hcne : (c : ℚ) ≠ 0 := sourceIntCast_ne_zero_three_of_mod_ne_zero c (by rw [hc]; decide)
  have hdne : (d : ℚ) ≠ 0 := sourceIntCast_ne_zero_three_of_mod_ne_zero d (by rw [hd]; decide)
  have hkne : (k : ℚ) ≠ 0 := sourceIntCast_ne_zero_three_of_mod_ne_zero k hk
  have heeq : (e : ℚ) = 3 * (k : ℚ) := by
    dsimp [e, k]
    push_cast
    ring
  have h3val : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)
  have heval : padicValRat 3 (e : ℚ) = 1 := by
    rw [heeq, padicValRat.mul (by norm_num) hkne, h3val,
      sourcePadicValInt_three_of_mod_ne_zero k hk]
    norm_num
  have hene : (e : ℚ) ≠ 0 := by rw [heeq]; exact mul_ne_zero (by norm_num) hkne
  change padicValRat 3 ((a : ℚ) * b * c * d * e) = 1
  rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hane hbne) hcne) hdne) hene,
    padicValRat.mul (mul_ne_zero (mul_ne_zero hane hbne) hcne) hdne,
    padicValRat.mul (mul_ne_zero hane hbne) hcne,
    padicValRat.mul hane hbne,
    sourcePadicValInt_three_of_mod_ne_zero a (by rw [ha]; decide),
    sourcePadicValInt_three_of_mod_ne_zero b (by rw [hb]; decide),
    sourcePadicValInt_three_of_mod_ne_zero c (by rw [hc]; decide),
    sourcePadicValInt_three_of_mod_ne_zero d (by rw [hd]; decide), heval]
  norm_num

/-- At an integer source parameter, the 3-adic valuation of the scalar
remains one: its numerator has valuation one and its denominator is a unit. -/
theorem sourceScalarR_valuation_three_of_int (N : ℕ) (z : ℤ) :
    padicValRat 3 (sourceScalarR N (z : ℚ)) = 1 := by
  have hRval := sourceRNormalizer_valuation_three_of_int z
  have hR0 : sourceRNormalizer (z : ℚ) ≠ 0 :=
    ne_of_gt (sourceRNormalizer_pos (z : ℚ))
  have hterm : padicValRat 3 ((149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ)) = 1 := by
    have hpval : padicValRat 3 (149 : ℚ) = 0 :=
      sourcePadicValInt_three_of_mod_ne_zero 149 (by decide)
    rw [padicValRat.mul (by norm_num) hR0, padicValRat.pow, hpval, hRval]
    norm_num
  have hterm0 : (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) hR0
  have hden0 : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ) ≠ 0 := by
    apply padic_add_ne_zero_of_valuation_ne 3
    simp [hterm]
  have hden : padicValRat 3
      (1 + (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ)) = 0 := by
    have hlt : padicValRat 3 (1 : ℚ) <
        padicValRat 3 ((149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ)) := by
      simp [hterm]
    rw [padic_add_eq_left_of_valuation_lt 3 (by norm_num) hterm0 hlt]
    simp
  have hA : padicValRat 3 (sourceAN N) = 0 := by
    have hpval : padicValRat 3 (149 : ℚ) = 0 :=
      sourcePadicValInt_three_of_mod_ne_zero 149 (by decide)
    rw [sourceAN, padicValRat.pow, hpval]
    norm_num
  have hnum0 : sourceAN N * sourceRNormalizer (z : ℚ) ≠ 0 := by
    apply mul_ne_zero
    · unfold sourceAN
      positivity
    · exact hR0
  have hnum : padicValRat 3
      (sourceAN N * sourceRNormalizer (z : ℚ)) = 1 := by
    rw [padicValRat.mul (by unfold sourceAN; positivity) hR0, hA, hRval]
    norm_num
  unfold sourceScalarR
  rw [padicValRat.div hnum0 hden0, hnum, hden]
  norm_num

theorem sourceScalarR_valuation_seventeen_of_int (N : ℕ) (z : ℤ) :
    padicValRat 17 (sourceScalarR N (z : ℚ)) = 0 := by
  let rZ : ℤ := (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
    (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) * (102 * z ^ 2 + 5007)
  have hrCast : sourceRNormalizer (z : ℚ) = (rZ : ℚ) := by
    rw [sourceRNormalizer_intCast]
  have hrmod : (rZ : ZMod 17) = 15 := by
    dsimp [rZ]
    exact sourceRNormalizer_int_mod_seventeen z
  have hdenmod : ((1 + (149 : ℤ) ^ 2 * rZ : ℤ) : ZMod 17) = 3 := by
    simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_pow]
    rw [hrmod]
    decide
  have hdenCast : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ) =
      ((1 + (149 : ℤ) ^ 2 * rZ : ℤ) : ℚ) := by
    rw [hrCast]
    push_cast
    ring
  have hden : padicValRat 17
      (1 + (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ)) = 0 := by
    rw [hdenCast]
    exact sourcePadicValInt_seventeen_of_mod_ne_zero _ (by rw [hdenmod]; decide)
  have hden0 : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer (z : ℚ) ≠ 0 := by
    rw [hdenCast]
    exact sourceIntCast_ne_zero_of_mod_ne_zero _ (by rw [hdenmod]; decide)
  have h149val : padicValRat 17 (149 : ℚ) = 0 :=
    sourcePadicValInt_seventeen_of_mod_ne_zero 149 (by decide)
  have hA : padicValRat 17 (sourceAN N) = 0 := by
    rw [sourceAN, padicValRat.pow, h149val]
    norm_num
  have hR : padicValRat 17 (sourceRNormalizer (z : ℚ)) = 0 :=
    sourceRNormalizer_valuation_seventeen_of_int z
  have hR0 : sourceRNormalizer (z : ℚ) ≠ 0 :=
    ne_of_gt (sourceRNormalizer_pos (z : ℚ))
  have hnum0 : sourceAN N * sourceRNormalizer (z : ℚ) ≠ 0 := by
    apply mul_ne_zero
    · unfold sourceAN
      positivity
    · exact hR0
  have hnum : padicValRat 17
      (sourceAN N * sourceRNormalizer (z : ℚ)) = 0 := by
    rw [padicValRat.mul (by unfold sourceAN; positivity) hR0, hA, hR]
    norm_num
  unfold sourceScalarR
  rw [padicValRat.div hnum0 hden0, hnum, hden]
  norm_num

theorem sourceRNormalizer_ge_one (X : ℚ) :
    1 ≤ sourceRNormalizer X := by
  have hb := sourceBeta_lower_bound X
  have h1 : 1 ≤ sourceBeta X := by linarith
  have h2 : 1 ≤ sourceBeta X - 1 := by linarith
  have h3 : 1 ≤ sourceBeta X - 2401 := by linarith
  have h4 : 1 ≤ 32 * sourceBeta X + 343 := by nlinarith
  have h5 : 1 ≤ 2 * sourceBeta X - 1 := by linarith
  unfold sourceRNormalizer
  calc
    1 = 1 * 1 * 1 * 1 * 1 := by ring
    _ ≤ sourceBeta X * (sourceBeta X - 1) * (sourceBeta X - 2401) *
        (32 * sourceBeta X + 343) * (2 * sourceBeta X - 1) := by
      gcongr

/-- Since the normalizer is at least one, the source scalar parameter has
an explicit lower bound in terms of the chosen power of 149. This is the
quantitative estimate stated in the source construction; `sourceScalarR_gt_ten`
is its coarse consequence for `N ≥ 1`. -/
theorem sourceScalarR_ge_AN_div_one_add_149_sq (N : ℕ) (X : ℚ) :
    sourceAN N / (1 + (149 : ℚ) ^ 2) ≤ sourceScalarR N X := by
  have hA : 0 < sourceAN N := by
    unfold sourceAN
    positivity
  have hr : 1 ≤ sourceRNormalizer X := sourceRNormalizer_ge_one X
  have hden : 0 < 1 + (149 : ℚ) ^ 2 * sourceRNormalizer X := by positivity
  have hsmall : 0 < 1 + (149 : ℚ) ^ 2 := by positivity
  unfold sourceScalarR
  rw [div_le_div_iff₀ hsmall hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (149 : ℚ))]

theorem sourceScalarR_lt_AN_div_149_sq (N : ℕ) (X : ℚ) :
    sourceScalarR N X < sourceAN N / (149 : ℚ) ^ 2 := by
  have hA : 0 < sourceAN N := by
    unfold sourceAN
    positivity
  have hr : 0 < sourceRNormalizer X := sourceRNormalizer_pos X
  have hden : 0 < 1 + (149 : ℚ) ^ 2 * sourceRNormalizer X := by positivity
  have hc : 0 < (149 : ℚ) ^ 2 := by positivity
  unfold sourceScalarR
  rw [div_lt_div_iff₀ hden hc]
  nlinarith

theorem sourceScalarR_gt_ten (N : ℕ) (X : ℚ) (hN : 1 ≤ N) :
    10 < sourceScalarR N X := by
  have hA : (149 : ℚ) ^ 3 ≤ sourceAN N := by
    unfold sourceAN
    have hexp : 3 ≤ 2 * N + 1 := by omega
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hden : 0 < 1 + (149 : ℚ) ^ 2 := by positivity
  have hbase : 10 < (149 : ℚ) ^ 3 / (1 + (149 : ℚ) ^ 2) := by norm_num
  have hratio : (149 : ℚ) ^ 3 / (1 + (149 : ℚ) ^ 2) ≤
      sourceAN N / (1 + (149 : ℚ) ^ 2) :=
    div_le_div_of_nonneg_right hA (le_of_lt hden)
  exact lt_of_lt_of_le hbase (hratio.trans (sourceScalarR_ge_AN_div_one_add_149_sq N X))

theorem sourceAN_valuation (N : ℕ) :
    padicValRat 149 (sourceAN N) = (2 * N + 1 : ℕ) := by
  have hpval : padicValRat 149 (149 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [sourceAN, padicValRat.pow, hpval]
  norm_cast
  ring

theorem sourceScalarR_valuation_of_normalizer_unit (N : ℕ) (X : ℚ)
    (hR : padicValRat 149 (sourceRNormalizer X) = 0) :
    padicValRat 149 (sourceScalarR N X) = (2 * N + 1 : ℕ) := by
  have hR0 : sourceRNormalizer X ≠ 0 := ne_of_gt (sourceRNormalizer_pos X)
  have hA0 : sourceAN N ≠ 0 := by
    simp [sourceAN]
  have hterm : padicValRat 149 ((149 : ℚ) ^ 2 * sourceRNormalizer X) = 2 := by
    have hpval : padicValRat 149 (149 : ℚ) = 1 := padicValRat.self (by norm_num)
    rw [padicValRat.mul (by norm_num) hR0, padicValRat.pow, hpval, hR]
    norm_num
  have hterm0 : (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) hR0
  have hden0 : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 := by
    apply padic_add_ne_zero_of_valuation_ne 149
    simp [hterm]
  have hden : padicValRat 149 (1 + (149 : ℚ) ^ 2 * sourceRNormalizer X) = 0 := by
    have hlt : padicValRat 149 (1 : ℚ) < padicValRat 149 ((149 : ℚ) ^ 2 * sourceRNormalizer X) := by
      simp [hterm]
    rw [padic_add_eq_left_of_valuation_lt 149 (by norm_num) hterm0 hlt]
    simp
  have hnum0 : sourceAN N * sourceRNormalizer X ≠ 0 := mul_ne_zero hA0 hR0
  have hnum : padicValRat 149 (sourceAN N * sourceRNormalizer X) =
      (2 * N + 1 : ℕ) := by
    rw [padicValRat.mul hA0 hR0, sourceAN_valuation, hR]
    norm_num
  unfold sourceScalarR
  rw [padicValRat.div hnum0 hden0, hnum, hden]
  norm_num

theorem sourceScalarR_valuation_of_X_neg (N : ℕ) (X : ℚ)
    (hX : padicValRat 149 X < 0) :
    padicValRat 149 (sourceScalarR N X) = (2 * N - 1 : ℤ) := by
  have hRval := sourceRNormalizer_valuation_of_X_neg X hX
  have hR0 : sourceRNormalizer X ≠ 0 := by
    intro h
    simp [h] at hRval
    omega
  have hA0 : sourceAN N ≠ 0 := by
    simp [sourceAN]
  have hterm : padicValRat 149 ((149 : ℚ) ^ 2 * sourceRNormalizer X) =
      2 + 10 * padicValRat 149 X := by
    have hpval : padicValRat 149 (149 : ℚ) = 1 := padicValRat.self (by norm_num)
    rw [padicValRat.mul (by norm_num) hR0, padicValRat.pow, hpval, hRval]
    norm_num
  have hterm0 : (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) hR0
  have htermlt : padicValRat 149 ((149 : ℚ) ^ 2 * sourceRNormalizer X) <
      padicValRat 149 (1 : ℚ) := by
    rw [hterm]
    simp
    omega
  have hden0 : 1 + (149 : ℚ) ^ 2 * sourceRNormalizer X ≠ 0 := by
    rw [add_comm]
    exact padic_add_ne_zero_of_valuation_ne 149 (ne_of_lt htermlt)
  have hden : padicValRat 149 (1 + (149 : ℚ) ^ 2 * sourceRNormalizer X) =
      2 + 10 * padicValRat 149 X := by
    rw [add_comm, padic_add_eq_left_of_valuation_lt 149 hterm0 (by norm_num) htermlt,
      hterm]
  have hnum0 : sourceAN N * sourceRNormalizer X ≠ 0 := mul_ne_zero hA0 hR0
  have hnum : padicValRat 149 (sourceAN N * sourceRNormalizer X) =
      (2 * N + 1 : ℤ) + 10 * padicValRat 149 X := by
    rw [padicValRat.mul hA0 hR0, sourceAN_valuation, hRval]
    norm_num
  unfold sourceScalarR
  rw [padicValRat.div hnum0 hden0, hnum, hden]
  omega

def sourceRatResidue (q : ℚ) : ZMod 149 :=
  (q.num : ZMod 149) / (q.den : ZMod 149)

theorem sourceRatResidue_add {a b : ℚ}
    (ha : (a.den : ZMod 149) ≠ 0) (hb : (b.den : ZMod 149) ≠ 0)
    (hab : ((a + b).den : ZMod 149) ≠ 0) :
    sourceRatResidue (a + b) = sourceRatResidue a + sourceRatResidue b := by
  unfold sourceRatResidue
  have hc := congrArg (fun z : ℤ => (z : ZMod 149)) (Rat.add_num_den' a b)
  push_cast at hc
  field_simp [ha, hb, hab]
  rw [hc]
  ring

theorem sourceRatResidue_mul {a b : ℚ}
    (ha : (a.den : ZMod 149) ≠ 0) (hb : (b.den : ZMod 149) ≠ 0)
    (hab : ((a * b).den : ZMod 149) ≠ 0) :
    sourceRatResidue (a * b) = sourceRatResidue a * sourceRatResidue b := by
  unfold sourceRatResidue
  have hc := congrArg (fun z : ℤ => (z : ZMod 149)) (Rat.mul_num_den' a b)
  push_cast at hc
  field_simp [ha, hb, hab]
  rw [hc]
  ring

theorem source_den_not_dvd_of_nonneg (q : ℚ)
    (hq : 0 ≤ padicValRat 149 q) : ¬ 149 ∣ q.den := by
  have hdval : multiplicity 149 q.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal q sourcePrime149 with hnum | hden
    · rw [padicValRat_def, hnum] at hq
      omega
    · exact hden
  intro hd
  have hge := one_le_multiplicity_of_dvd (Rat.den_nz q) hd
  omega

theorem sourceRationalResidue_zero_of_positive_valuation {q : ℚ}
    (hq : 0 < padicValRat 149 q) :
    (q.den : ZMod 149) ≠ 0 ∧ sourceRatResidue q = 0 := by
  have hnumval : padicValInt 149 q.num ≠ 0 := by
    rw [padicValRat_def] at hq
    omega
  have hdenval : multiplicity 149 q.den = 0 :=
    (Rat.num_or_den_zero_padicVal q sourcePrime149).resolve_left hnumval
  have hden_not : ¬ (149 : ℕ) ∣ q.den := by
    intro hd
    have hge := one_le_multiplicity_of_dvd (Rat.den_nz q) hd
    omega
  have hnum_dvd : (149 : ℤ) ∣ q.num := by
    by_contra hn
    exact hnumval (padicValInt.eq_zero_of_not_dvd hn)
  have hnum_zero : (q.num : ZMod 149) = 0 :=
    (CharP.intCast_eq_zero_iff (ZMod 149) 149 q.num).mpr hnum_dvd
  refine ⟨?_, ?_⟩
  · intro hd
    exact hden_not ((ZMod.natCast_eq_zero_iff q.den 149).mp hd)
  · unfold sourceRatResidue
    rw [hnum_zero, zero_div]

theorem sourceRatDen_residue_ne_zero_of_nonneg {q : ℚ}
    (hq : 0 ≤ padicValRat 149 q) : (q.den : ZMod 149) ≠ 0 := by
  intro hd
  have hdiv : 149 ∣ q.den := (ZMod.natCast_eq_zero_iff q.den 149).mp hd
  exact source_den_not_dvd_of_nonneg q hq hdiv

theorem sourceBeta_valuation_nonneg_of_X_valuation_nonneg (X : ℚ)
    (hX : 0 ≤ padicValRat 149 X) :
    0 ≤ padicValRat 149 (sourceBeta X) := by
  by_cases hX0 : X = 0
  · have hc : padicValRat 149 (2504 : ℚ) = 0 :=
      sourcePadicValNat 2504 (by norm_num)
    simpa [sourceBeta, hX0] using (show 0 ≤ padicValRat 149 (2504 : ℚ) by rw [hc])
  · have hterm : 0 ≤ padicValRat 149 (51 * X ^ 2) := by
      have hv := padicValRat.mul (p := 149) (by norm_num : (51 : ℚ) ≠ 0) (pow_ne_zero 2 hX0)
      rw [hv, padicValRat.pow (p := 149), sourcePadicVal51]
      omega
    have hc : padicValRat 149 (2504 : ℚ) = 0 :=
      sourcePadicValNat 2504 (by norm_num)
    unfold sourceBeta
    exact padic_add_nonneg_of_nonneg hterm (by rw [hc])

theorem sourceBeta_residue_eq (X : ℚ)
    (hX : 0 ≤ padicValRat 149 X) :
    sourceRatResidue (sourceBeta X) =
      (51 : ZMod 149) * sourceRatResidue X ^ 2 + 2504 := by
  have hXden := sourceRatDen_residue_ne_zero_of_nonneg hX
  have hXsqval : 0 ≤ padicValRat 149 (X ^ 2) := by
    by_cases hX0 : X = 0
    · simp [hX0]
    · rw [padicValRat.pow (p := 149)]
      omega
  have hXsqden := sourceRatDen_residue_ne_zero_of_nonneg hXsqval
  have htermval : 0 ≤ padicValRat 149 (51 * X ^ 2) := by
    by_cases hX0 : X = 0
    · simp [hX0]
    · rw [padicValRat.mul (p := 149) (by norm_num) (pow_ne_zero 2 hX0),
        padicValRat.pow (p := 149), sourcePadicVal51]
      omega
  have htermden := sourceRatDen_residue_ne_zero_of_nonneg htermval
  have hcval : 0 ≤ padicValRat 149 (2504 : ℚ) := by
    have hc : padicValRat 149 (2504 : ℚ) = 0 :=
      sourcePadicValNat 2504 (by norm_num)
    rw [hc]
  have hcden := sourceRatDen_residue_ne_zero_of_nonneg hcval
  have hbetaval := sourceBeta_valuation_nonneg_of_X_valuation_nonneg X hX
  have hbetaden := sourceRatDen_residue_ne_zero_of_nonneg hbetaval
  calc
    sourceRatResidue (sourceBeta X) =
        sourceRatResidue (51 * X ^ 2) + sourceRatResidue (2504 : ℚ) := by
      unfold sourceBeta
      exact sourceRatResidue_add htermden hcden hbetaden
    _ = sourceRatResidue (51 : ℚ) * sourceRatResidue (X ^ 2) +
        sourceRatResidue (2504 : ℚ) := by
      rw [sourceRatResidue_mul (by norm_num) hXsqden htermden]
    _ = (51 : ZMod 149) * sourceRatResidue X ^ 2 + 2504 := by
      have hxmul := sourceRatResidue_mul (a := X) (b := X) hXden hXden
        (by simpa [pow_two] using hXsqden)
      have h51 : sourceRatResidue (51 : ℚ) = (51 : ZMod 149) := by
        norm_num [sourceRatResidue, Rat.num_natCast, Rat.den_natCast]
      have hc : sourceRatResidue (2504 : ℚ) = (2504 : ZMod 149) := by
        norm_num [sourceRatResidue, Rat.num_natCast, Rat.den_natCast]
      rw [show X ^ 2 = X * X by ring, hxmul, h51, hc]
      ring

theorem sourceRatResidue_eq_of_difference {a b : ℚ}
    (ha : (a.den : ZMod 149) ≠ 0) (hb : (b.den : ZMod 149) ≠ 0)
    (hd : ((a - b).den : ZMod 149) ≠ 0)
    (he : sourceRatResidue (a - b) = 0) :
    sourceRatResidue a = sourceRatResidue b := by
  have hn : ((a - b).num : ZMod 149) = 0 := by
    have h := congrArg (fun x : ZMod 149 => x * ((a - b).den : ZMod 149)) he
    simpa [sourceRatResidue, div_mul_cancel₀ _ hd] using h
  have hc := congrArg (fun z : ℤ => (z : ZMod 149)) (Rat.sub_num_den' a b)
  push_cast at hc
  rw [hn, zero_mul, zero_mul] at hc
  have hcross : (a.num : ZMod 149) * (b.den : ZMod 149) -
      (b.num : ZMod 149) * (a.den : ZMod 149) = 0 := by
    have h := (mul_eq_zero.mp hc.symm).resolve_right hd
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  unfold sourceRatResidue
  exact (div_eq_div_iff ha hb).mpr (sub_eq_zero.mp hcross)

def sourceContactResidue (t : ZMod 149) : ZMod 149 := (t - 2504) / 51

theorem sourceContactResidues :
    sourceContactResidue 0 = 59 ∧
    sourceContactResidue 1 = 97 ∧
    sourceContactResidue 2401 = 109 ∧
    sourceContactResidue (-(343 : ZMod 149) / 32) = 108 ∧
    sourceContactResidue (1 / 2 : ZMod 149) = 78 := by
  decide +kernel

theorem sourceContactResidue_pow_74 (t : ZMod 149)
    (ht : t = 0 ∨ t = 1 ∨ t = 2401 ∨
      t = -(343 : ZMod 149) / 32 ∨ t = (1 / 2 : ZMod 149)) :
    sourceContactResidue t ^ 74 = -1 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem nonsquare_of_pow_74_eq_neg_one (a : ZMod 149)
    (ha : a ^ 74 = -1) : ¬ IsSquare a := by
  intro hs
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have heuler := (ZMod.euler_criterion (p := 149) ha0).mp hs
  rw [ha] at heuler
  exact (by decide +kernel : (-1 : ZMod 149) ≠ 1) heuler

theorem sourceContactRoot_not_quadratic_image (θ : ZMod 149)
    (hθ : θ = 0 ∨ θ = 1 ∨ θ = 2401 ∨
      θ = -(343 : ZMod 149) / 32 ∨ θ = (1 / 2 : ZMod 149)) :
    ¬ ∃ x : ZMod 149, 51 * x ^ 2 + 2504 = θ := by
  intro hx
  obtain ⟨x, hx⟩ := hx
  have hres : x ^ 2 = sourceContactResidue θ := by
    change x ^ 2 = (θ - 2504) / 51
    have h51 : (51 : ZMod 149) ≠ 0 := by decide +kernel
    have h := congrArg (fun y : ZMod 149 => (y - 2504) / 51) hx
    field_simp [h51] at h ⊢
    ring_nf at h ⊢
    exact h
  have hsquare : IsSquare (sourceContactResidue θ) := ⟨x, by simpa [sq] using hres.symm⟩
  exact (nonsquare_of_pow_74_eq_neg_one _ (sourceContactResidue_pow_74 θ hθ)) hsquare

theorem sourceBeta_residue_not_contact (X : ℚ)
    (hX : 0 ≤ padicValRat 149 X) (θ : ZMod 149)
    (hθ : θ = 0 ∨ θ = 1 ∨ θ = 2401 ∨
      θ = -(343 : ZMod 149) / 32 ∨ θ = (1 / 2 : ZMod 149)) :
    sourceRatResidue (sourceBeta X) ≠ θ := by
  intro h
  apply sourceContactRoot_not_quadratic_image θ hθ
  refine ⟨sourceRatResidue X, ?_⟩
  calc
    (51 : ZMod 149) * sourceRatResidue X ^ 2 + 2504 =
        sourceRatResidue (sourceBeta X) := (sourceBeta_residue_eq X hX).symm
    _ = θ := h

theorem sourceBeta_avoids_contact_by_positive_difference (X : ℚ)
    (hX : 0 ≤ padicValRat 149 X) (θ : ℚ) (t : ZMod 149)
    (ht : t = 0 ∨ t = 1 ∨ t = 2401 ∨
      t = -(343 : ZMod 149) / 32 ∨ t = (1 / 2 : ZMod 149))
    (hθ : 0 ≤ padicValRat 149 θ)
    (hθres : sourceRatResidue θ = t)
    (hdiff : 0 < padicValRat 149 (sourceBeta X - θ)) : False := by
  have hbetaden := sourceRatDen_residue_ne_zero_of_nonneg
    (sourceBeta_valuation_nonneg_of_X_valuation_nonneg X hX)
  have hθden := sourceRatDen_residue_ne_zero_of_nonneg hθ
  have hdiffzero := sourceRationalResidue_zero_of_positive_valuation hdiff
  have hres := sourceRatResidue_eq_of_difference hbetaden hθden hdiffzero.1 hdiffzero.2
  exact sourceBeta_residue_not_contact X hX t ht (hres.trans hθres)

theorem sourceRNormalizer_valuation_of_X_nonneg (X : ℚ)
    (hX : 0 ≤ padicValRat 149 X) :
    padicValRat 149 (sourceRNormalizer X) = 0 := by
  let b := sourceBeta X
  have hbval : 0 ≤ padicValRat 149 b := by
    simpa [b] using sourceBeta_valuation_nonneg_of_X_valuation_nonneg X hX
  have hbpos : 0 < b := by
    dsimp [b]
    linarith [sourceBeta_lower_bound X]
  have hb0 : b ≠ 0 := ne_of_gt hbpos
  have hneg1 : padicValRat 149 (-1 : ℚ) = 0 := by simp
  have hneg2401 : padicValRat 149 (-2401 : ℚ) = 0 := by
    rw [padicValRat.neg]
    exact sourcePadicValNat 2401 (by norm_num)
  have h1val : 0 ≤ padicValRat 149 (b - 1) := by
    rw [sub_eq_add_neg]
    exact padic_add_nonneg_of_nonneg hbval (by rw [hneg1])
  have h2401val : 0 ≤ padicValRat 149 (b - 2401) := by
    rw [sub_eq_add_neg]
    exact padic_add_nonneg_of_nonneg hbval (by rw [hneg2401])
  have h32val : padicValRat 149 (32 : ℚ) = 0 :=
    sourcePadicValNat 32 (by norm_num)
  have h343val : padicValRat 149 (343 : ℚ) = 0 :=
    sourcePadicValNat 343 (by norm_num)
  have h2401constval : padicValRat 149 (2401 : ℚ) = 0 :=
    sourcePadicValNat 2401 (by norm_num)
  have h2val : padicValRat 149 (2 : ℚ) = 0 :=
    sourcePadicValNat 2 (by norm_num)
  have h32bval : 0 ≤ padicValRat 149 (32 * b) := by
    rw [padicValRat.mul (p := 149) (by norm_num) hb0, h32val]
    simpa using hbval
  have h2bval : 0 ≤ padicValRat 149 (2 * b) := by
    rw [padicValRat.mul (p := 149) (by norm_num) hb0, h2val]
    simpa using hbval
  have h4val : 0 ≤ padicValRat 149 (32 * b + 343) :=
    padic_add_nonneg_of_nonneg h32bval (by rw [h343val])
  have h5val : 0 ≤ padicValRat 149 (2 * b - 1) := by
    rw [sub_eq_add_neg]
    exact padic_add_nonneg_of_nonneg h2bval (by rw [hneg1])
  have htheta4 : padicValRat 149 (-343 / 32 : ℚ) = 0 := by
    rw [padicValRat.div (p := 149) (by norm_num) (by norm_num), padicValRat.neg,
      h343val, h32val]
    norm_num
  have htheta5 : padicValRat 149 (1 / 2 : ℚ) = 0 := by
    rw [padicValRat.div (p := 149) (by norm_num) (by norm_num)]
    have h1val' : padicValRat 149 (1 : ℚ) = 0 := by norm_num
    rw [h1val', h2val]
    norm_num
  have hzero : padicValRat 149 b = 0 := by
    have hn : ¬ 0 < padicValRat 149 b := by
      intro hpos
      have hfalse := sourceBeta_avoids_contact_by_positive_difference X hX
        (0 : ℚ) (0 : ZMod 149) (by simp) (by simp) (by norm_num [sourceRatResidue])
        (by simpa [b] using hpos)
      exact hfalse
    omega
  have hzero1 : padicValRat 149 (b - 1) = 0 := by
    have hn : ¬ 0 < padicValRat 149 (b - 1) := by
      intro hpos
      have hfalse := sourceBeta_avoids_contact_by_positive_difference X hX
        (1 : ℚ) (1 : ZMod 149) (by simp) (by simp)
        (by norm_num [sourceRatResidue]) hpos
      exact hfalse
    omega
  have hzero2401 : padicValRat 149 (b - 2401) = 0 := by
    have hn : ¬ 0 < padicValRat 149 (b - 2401) := by
      intro hpos
      have hfalse := sourceBeta_avoids_contact_by_positive_difference X hX
        (2401 : ℚ) (2401 : ZMod 149) (by decide +kernel)
        (by rw [h2401constval])
        (by norm_num [sourceRatResidue]) hpos
      exact hfalse
    omega
  have hzero4 : padicValRat 149 (32 * b + 343) = 0 := by
    have hfactor0 : 32 * b + 343 ≠ 0 := by nlinarith [sourceBeta_lower_bound X]
    have hdiff0 : b - (-343 / 32 : ℚ) ≠ 0 := by
      intro h
      have : b = -343 / 32 := sub_eq_zero.mp h
      nlinarith [sourceBeta_lower_bound X]
    have hmul := padicValRat.mul (p := 149) (by norm_num : (32 : ℚ) ≠ 0) hdiff0
    have hvalrel : padicValRat 149 (32 * b + 343) =
        padicValRat 149 (b - (-343 / 32 : ℚ)) := by
      have heq : 32 * b + 343 = (32 : ℚ) * (b - (-343 / 32 : ℚ)) := by ring
      rw [heq, hmul, h32val]
      norm_num
    have hn : ¬ 0 < padicValRat 149 (32 * b + 343) := by
      intro hpos
      have hdiffpos : 0 < padicValRat 149 (b - (-343 / 32 : ℚ)) := by
        rw [← hvalrel]
        exact hpos
      have hfalse := sourceBeta_avoids_contact_by_positive_difference X hX
        (-343 / 32 : ℚ) (-(343 : ZMod 149) / 32) (by simp)
        (by rw [htheta4]) (by norm_num [sourceRatResidue]) hdiffpos
      exact hfalse
    omega
  have hzero5 : padicValRat 149 (2 * b - 1) = 0 := by
    have hfactor0 : 2 * b - 1 ≠ 0 := by nlinarith [sourceBeta_lower_bound X]
    have hdiff0 : b - (1 / 2 : ℚ) ≠ 0 := by
      intro h
      have : b = 1 / 2 := sub_eq_zero.mp h
      nlinarith [sourceBeta_lower_bound X]
    have hmul := padicValRat.mul (p := 149) (by norm_num : (2 : ℚ) ≠ 0) hdiff0
    have hvalrel : padicValRat 149 (2 * b - 1) =
        padicValRat 149 (b - (1 / 2 : ℚ)) := by
      have heq : 2 * b - 1 = (2 : ℚ) * (b - (1 / 2 : ℚ)) := by ring
      rw [heq, hmul, h2val]
      norm_num
    have hn : ¬ 0 < padicValRat 149 (2 * b - 1) := by
      intro hpos
      have hdiffpos : 0 < padicValRat 149 (b - (1 / 2 : ℚ)) := by
        rw [← hvalrel]
        exact hpos
      have hfalse := sourceBeta_avoids_contact_by_positive_difference X hX
        (1 / 2 : ℚ) (1 / 2 : ZMod 149) (by simp)
        (by rw [htheta5]) (by norm_num [sourceRatResidue]) hdiffpos
      exact hfalse
    omega
  have hbge : (2504 : ℚ) ≤ b := by
    dsimp [b]
    exact sourceBeta_lower_bound X
  have hne1 : b - 1 ≠ 0 := by linarith
  have hne2401 : b - 2401 ≠ 0 := by linarith
  have hne4 : 32 * b + 343 ≠ 0 := by nlinarith [sourceBeta_lower_bound X]
  have hne5 : 2 * b - 1 ≠ 0 := by nlinarith [sourceBeta_lower_bound X]
  have hprod1 : padicValRat 149 (b * (b - 1)) = 0 := by
    rw [padicValRat.mul hb0 hne1, hzero, hzero1]
    norm_num
  have hprod2 : padicValRat 149 (b * (b - 1) * (b - 2401)) = 0 := by
    rw [padicValRat.mul (mul_ne_zero hb0 hne1) hne2401, hprod1, hzero2401]
    norm_num
  have hprod3 : padicValRat 149 (b * (b - 1) * (b - 2401) * (32 * b + 343)) = 0 := by
    rw [padicValRat.mul (mul_ne_zero (mul_ne_zero hb0 hne1) hne2401) hne4,
      hprod2, hzero4]
    norm_num
  change padicValRat 149
    (b * (b - 1) * (b - 2401) * (32 * b + 343) * (2 * b - 1)) = 0
  rw [padicValRat.mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hne1) hne2401) hne4) hne5,
    hprod3, hzero5]
  norm_num

theorem sourceScalarR_valuation (N : ℕ) (X : ℚ) :
    padicValRat 149 (sourceScalarR N X) =
      if padicValRat 149 X < 0 then (2 * N - 1 : ℤ) else (2 * N + 1 : ℤ) := by
  by_cases hX : padicValRat 149 X < 0
  · simp [hX, sourceScalarR_valuation_of_X_neg N X hX]
  · have hXnonneg : 0 ≤ padicValRat 149 X := by omega
    simp [hX, sourceScalarR_valuation_of_normalizer_unit N X
      (sourceRNormalizer_valuation_of_X_nonneg X hXnonneg)]

theorem sourceScalarR_valuation_positive_odd (N : ℕ) (hN : 1 ≤ N) (X : ℚ) :
    0 < padicValRat 149 (sourceScalarR N X) ∧
      Odd (padicValRat 149 (sourceScalarR N X)) := by
  rw [sourceScalarR_valuation]
  split_ifs with hX
  · have hN' : 1 ≤ (N : ℤ) := by exact_mod_cast hN
    constructor
    · omega
    · refine ⟨(N : ℤ) - 1, ?_⟩
      ring
  · constructor
    · omega
    · exact ⟨(N : ℤ), by ring⟩

theorem sourceContactResidues_nonsquare :
    ¬ IsSquare (sourceContactResidue 0) ∧
    ¬ IsSquare (sourceContactResidue 1) ∧
    ¬ IsSquare (sourceContactResidue 2401) ∧
    ¬ IsSquare (sourceContactResidue (-(343 : ZMod 149) / 32)) ∧
    ¬ IsSquare (sourceContactResidue (1 / 2 : ZMod 149)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    apply nonsquare_of_pow_74_eq_neg_one <;>
    decide +kernel

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
