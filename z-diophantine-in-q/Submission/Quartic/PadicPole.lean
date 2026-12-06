/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Quartic

/-- The sum of two rationals with nonnegative valuation again has nonnegative valuation. -/
theorem padic_add_nonneg_of_nonneg
    {p : ℕ} [Fact (Nat.Prime p)] {q r : ℚ}
    (hq : 0 ≤ padicValRat p q) (hr : 0 ≤ padicValRat p r) :
    0 ≤ padicValRat p (q + r) := by
  by_cases hsum : q + r = 0
  · simp [hsum]
  · have h := padicValRat.min_le_padicValRat_add (p := p) hsum
    exact (le_min hq hr).trans h

/-- A sum of nonzero rationals with unequal valuations cannot vanish. -/
theorem padic_add_ne_zero_of_valuation_ne
    (p : ℕ) [Fact p.Prime] {q r : ℚ}
    (hval : padicValRat p q ≠ padicValRat p r) : q + r ≠ 0 := by
  intro hsum
  have hqr : q = -r := eq_neg_iff_add_eq_zero.mpr hsum
  have heq : padicValRat p q = padicValRat p r := by
    rw [hqr, padicValRat.neg]
  exact hval heq

theorem padic_add_eq_left_of_valuation_lt
    (p : ℕ) [Fact p.Prime] {q r : ℚ}
    (hq : q ≠ 0) (hr : r ≠ 0)
    (hval : padicValRat p q < padicValRat p r) :
    padicValRat p (q + r) = padicValRat p q :=
  padicValRat.add_eq_of_lt
    (padic_add_ne_zero_of_valuation_ne p (ne_of_lt hval)) hq hr hval

/-- If `q` has negative valuation, adding the unit `1` does not change
its valuation. -/
theorem padicValRat_one_add_of_neg
    (p : ℕ) [Fact p.Prime] (q : ℚ) (ν : ℤ)
    (hν : 0 < ν) (hq : padicValRat p q = -ν) :
    padicValRat p (1 + q) = -ν := by
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
    omega
  have h := padic_add_eq_left_of_valuation_lt p hq0 one_ne_zero (by
    rw [hq]
    simp
    omega)
  simpa [add_comm] using h.trans hq

theorem padicValRat_one_add_of_neg_one
    (p : ℕ) [Fact p.Prime] (q : ℚ)
    (hq : padicValRat p q = -1) :
    padicValRat p (1 + q) = -1 := by
  simpa using padicValRat_one_add_of_neg p q 1 (by norm_num) (by simpa using hq)

/-- A negative-valuation rational is unchanged in valuation after
subtracting one; this is the local step in the source's denominator
preparation lemma. -/
theorem padicValRat_sub_one_of_neg
    (p : ℕ) [Fact (Nat.Prime p)] (t : ℚ)
    (ht : padicValRat p t < 0) :
    padicValRat p (t - 1) = padicValRat p t := by
  have ht0 : t ≠ 0 := by
    intro hzero
    simp [hzero] at ht
  have hsum := padic_add_eq_left_of_valuation_lt p ht0 (by norm_num : (-1 : ℚ) ≠ 0) (by
    rw [padicValRat.neg]
    simpa using ht)
  simpa [sub_eq_add_neg] using hsum

/-- The cleared source equation `(1+q)b = γ²τ²`, at a place with
`v(q)=-ν` and `γ` a unit, gives `v(b)=ν+2v(τ)`. If additionally
`τ·T=1`, this is `ν-2v(T)`. -/
theorem padicValRat_second_cleared_trace
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (q b γ τ T : ℚ)
    (hν : 0 < ν) (hq : padicValRat p q = -ν)
    (hγ : padicValRat p γ = 0) (hγ0 : γ ≠ 0)
    (hτT : τ * T = 1)
    (hsecond : (1 + q) * b = γ ^ 2 * τ ^ 2) :
    padicValRat p b = ν - 2 * padicValRat p T := by
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
    omega
  have h1q : padicValRat p (1 + q) = -ν :=
    padicValRat_one_add_of_neg p q ν hν hq
  have h1q0 : 1 + q ≠ 0 := by
    intro hz
    simp [hz] at h1q
    omega
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  have hT0 : T ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hτT
    norm_num at hτT
  have hτ0 : τ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hτT
    norm_num at hτT
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hsecond
    have hzero : γ ^ 2 * τ ^ 2 = 0 := hsecond.symm
    rcases mul_eq_zero.mp hzero with hγsq | hτsq
    · exact hγ2 hγsq
    · exact (pow_ne_zero 2 hτ0) hτsq
  have hleft : padicValRat p ((1 + q) * b) =
      padicValRat p (1 + q) + padicValRat p b :=
    padicValRat.mul h1q0 hb0
  have hright : padicValRat p (γ ^ 2 * τ ^ 2) =
      2 * padicValRat p γ + 2 * padicValRat p τ := by
    rw [padicValRat.mul (pow_ne_zero 2 hγ0) (pow_ne_zero 2 hτ0)]
    simp [padicValRat.pow]
  have heq := congrArg (padicValRat p) hsecond
  rw [hleft, hright, h1q, hγ] at heq
  have hτval : padicValRat p τ = -padicValRat p T := by
    have hval := congrArg (padicValRat p) hτT
    rw [padicValRat.mul hτ0 hT0] at hval
    norm_num at hval ⊢
    omega
  rw [hτval] at heq
  omega

/-- For a prime at which the scale has odd valuation, the two nonzero terms
of `u² + R v²` have valuations of opposite parity. -/
theorem padic_odd_scale_square_terms_distinct
    (p : ℕ) [Fact p.Prime] (R u v : ℚ)
    (hR : Odd (padicValRat p R)) (hR0 : R ≠ 0)
    (hv : v ≠ 0) :
    padicValRat p (u ^ 2) ≠ padicValRat p (R * v ^ 2) := by
  intro heq
  have hpowu : padicValRat p (u ^ 2) = 2 * padicValRat p u := by
    simp [padicValRat.pow]
  have hpowv : padicValRat p (v ^ 2) = 2 * padicValRat p v := by
    simp [padicValRat.pow]
  have hmul : padicValRat p (R * v ^ 2) =
      padicValRat p R + 2 * padicValRat p v := by
    rw [padicValRat.mul hR0 (pow_ne_zero 2 hv), hpowv]
  rw [hpowu, hmul] at heq
  rcases hR with ⟨k, hk⟩
  omega

/-- The valuation of a sum with distinct term valuations is the smaller
valuation. This is the exact two-term rule used for the norm equations. -/
theorem padic_odd_scale_square_sum
    (p : ℕ) [Fact p.Prime] (R u v : ℚ)
    (hR : Odd (padicValRat p R)) (hR0 : R ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hsum : u ^ 2 + R * v ^ 2 ≠ 0) :
    padicValRat p (u ^ 2 + R * v ^ 2) =
      min (2 * padicValRat p u) (padicValRat p R + 2 * padicValRat p v) := by
  have hdist := padic_odd_scale_square_terms_distinct p R u v hR hR0 hv
  have hpowu : padicValRat p (u ^ 2) = 2 * padicValRat p u := by simp [padicValRat.pow]
  have hpowv : padicValRat p (v ^ 2) = 2 * padicValRat p v := by simp [padicValRat.pow]
  have hmul : padicValRat p (R * v ^ 2) =
      padicValRat p R + 2 * padicValRat p v := by
    rw [padicValRat.mul hR0 (pow_ne_zero 2 hv), hpowv]
  rw [padicValRat.add_eq_min hsum (pow_ne_zero 2 hu)
    (mul_ne_zero hR0 (pow_ne_zero 2 hv)) hdist, hpowu, hmul]

/-- Integer arithmetic in the source's two successive norm extractions.
The equalities are the valuations of the two norm numerators after applying
`padic_odd_scale_square_sum`; `hpole` is the strict pole-valuation input. -/
theorem scalarValuationExtraction_bounds
    (ν w a f z₀ z₁ : ℤ)
    (hpole : ν + 2 * w > 0)
    (hnorm₂ : min (2 * a) (ν + 2 * f) = w + 4 * ν)
    (hnorm₁ : min (2 * z₀) (ν + 2 * z₁) = a + 4 * ν) :
    4 * a > 7 * ν ∧ 4 * f > 5 * ν ∧
      8 * z₀ > 23 * ν ∧ 8 * z₁ > 19 * ν := by
  have hA : w + 4 * ν ≤ 2 * a := by
    rw [← hnorm₂]
    exact min_le_left _ _
  have hF : w + 4 * ν ≤ ν + 2 * f := by
    rw [← hnorm₂]
    exact min_le_right _ _
  have hZ₀ : a + 4 * ν ≤ 2 * z₀ := by
    rw [← hnorm₁]
    exact min_le_left _ _
  have hZ₁ : a + 4 * ν ≤ ν + 2 * z₁ := by
    rw [← hnorm₁]
    exact min_le_right _ _
  omega

 /-- Integer rounding of the strict contact-order bounds in the source
extraction table. The `D_H` order is even, which strengthens its positive
lower bound to order at least two. -/
theorem contactOrder_rounding
    (ν c₂ c₃ c₄ g c₁ i d a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℤ)
    (hν : 0 < ν) (hdEven : Even d)
    (hc₂ : 8 * c₂ > 17 * ν) (hc₃ : 8 * c₃ > 17 * ν)
    (hc₄ : 8 * c₄ > 17 * ν) (hg : 8 * g > 17 * ν)
    (hc₁ : 8 * c₁ > 5 * ν) (hi : 8 * i > 3 * ν)
    (hd : 4 * d > 3 * ν)
    (ha₁ : 4 * a₁ > 5 * ν) (ha₂ : 4 * a₂ > 5 * ν)
    (ha₃ : 4 * a₃ > 5 * ν)
    (ha₄ : 4 * a₄ > 3 * ν) (hb₀ : 4 * b₀ > 3 * ν)
    (hb₁ : 8 * b₁ > 7 * ν) (hb₂ : 8 * b₂ > 7 * ν)
    (hb₃ : 8 * b₃ > 7 * ν) (hb₄ : 8 * b₄ > 7 * ν) :
    3 ≤ c₂ ∧ 3 ≤ c₃ ∧ 3 ≤ c₄ ∧ 3 ≤ g ∧ 1 ≤ c₁ ∧ 1 ≤ i ∧
      2 ≤ d ∧ 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ 1 ≤ a₄ ∧
      1 ≤ b₀ ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧ 1 ≤ b₃ ∧ 1 ≤ b₄ := by
  rcases hdEven with ⟨k, hk⟩
  omega

 /-- The source's nine reciprocal-abscissa tests have even valuations.
Combined with their strict extraction bounds, each has order at least two. -/
theorem reciprocalTest_order_two
    (ν a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℤ)
    (hν : 0 < ν) (ha₁E : Even a₁) (ha₂E : Even a₂)
    (ha₃E : Even a₃) (ha₄E : Even a₄) (hb₀E : Even b₀)
    (hb₁E : Even b₁) (hb₂E : Even b₂)
    (hb₃E : Even b₃) (hb₄E : Even b₄)
    (ha₁ : 4 * a₁ > 5 * ν) (ha₂ : 4 * a₂ > 5 * ν)
    (ha₃ : 4 * a₃ > 5 * ν)
    (ha₄ : 4 * a₄ > 3 * ν) (hb₀ : 4 * b₀ > 3 * ν)
    (hb₁ : 8 * b₁ > 7 * ν) (hb₂ : 8 * b₂ > 7 * ν)
    (hb₃ : 8 * b₃ > 7 * ν) (hb₄ : 8 * b₄ > 7 * ν) :
    2 ≤ a₁ ∧ 2 ≤ a₂ ∧ 2 ≤ a₃ ∧ 2 ≤ a₄ ∧
      2 ≤ b₀ ∧ 2 ≤ b₁ ∧ 2 ≤ b₂ ∧ 2 ≤ b₃ ∧ 2 ≤ b₄ := by
  rcases ha₁E with ⟨k₁, hk₁⟩
  rcases ha₂E with ⟨k₂, hk₂⟩
  rcases ha₃E with ⟨k₃, hk₃⟩
  rcases ha₄E with ⟨k₄, hk₄⟩
  rcases hb₀E with ⟨k₀, hk₀⟩
  rcases hb₁E with ⟨j₁, hj₁⟩
  rcases hb₂E with ⟨j₂, hj₂⟩
  rcases hb₃E with ⟨j₃, hj₃⟩
  rcases hb₄E with ⟨j₄, hj₄⟩
  omega

theorem padic_square_sum_left_zero
    (p : ℕ) [Fact p.Prime] (R u v : ℚ)
    (hR0 : R ≠ 0) (hv : v ≠ 0) (hu : u = 0) :
    padicValRat p (u ^ 2 + R * v ^ 2) =
      padicValRat p R + 2 * padicValRat p v := by
  rw [hu]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
  rw [padicValRat.mul hR0 (pow_ne_zero 2 hv), padicValRat.pow]
  ring

theorem padic_square_sum_right_zero
    (p : ℕ) [Fact p.Prime] (R u v : ℚ)
    (hv : v = 0) :
    padicValRat p (u ^ 2 + R * v ^ 2) = 2 * padicValRat p u := by
  rw [hv]
  simp [padicValRat.pow]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
