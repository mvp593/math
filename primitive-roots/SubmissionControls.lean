import TrustedStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace BigOSpeedrun.PrimitiveRoots

open Filter
open scoped Classical Topology

private theorem mem_openPrimes {b : ℤ} {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ openPrimes b x ↔ x < (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ Good b p := by
  simp [openPrimes, Nat.floor_lt hx, Nat.lt_ceil, and_assoc]

private theorem four_not_good {p : ℕ} (hp : 2 < p) : ¬ Good 4 p := by
  rintro ⟨hprime, hdiv, horder⟩
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    apply hdiv
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).1
    push_cast
    linear_combination 2 * hz
  have hpow : (4 : ZMod p) ^ k = 1 := by
    calc
      (4 : ZMod p) ^ k = ((2 : ZMod p) ^ 2) ^ k := by norm_num
      _ = (2 : ZMod p) ^ (p - 1) := by rw [← pow_mul]; congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one htwo
  have hd := Nat.le_of_dvd (by omega : 0 < k) (orderOf_dvd_of_pow_eq_one hpow)
  norm_num at horder
  rw [horder] at hd
  omega

/-- Removing the square exclusion would require a positive lower bound for base 4. -/
theorem no_dyadic_bound_for_four (a : ℚ) :
    ¬ ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ^ (a : ℝ) ≤ ((openPrimes 4 x).card : ℝ) := by
  rintro ⟨c, X, hc, hX, h⟩
  have hEmpty : openPrimes 4 X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hlo, _, hgood⟩ := (mem_openPrimes (by linarith : 0 ≤ X)).1 hp
    exact four_not_good (by exact_mod_cast hX.trans_lt hlo) hgood
  have hpos : 0 < c * X / Real.log X ^ (a : ℝ) :=
    div_pos (mul_pos hc (by linarith)) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  have hle := h X le_rfl
  simp [hEmpty] at hle
  linarith

private theorem dyadic_card_mul_log_le (b : ℤ) {x : ℝ} (hx : 2 ≤ x) :
    ((openPrimes b x).card : ℝ) * Real.log x ≤ (2 * Real.log 4) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hmem {p : ℕ} (hp : p ∈ openPrimes b x) :=
    (mem_openPrimes hx0).1 hp
  calc
    ((openPrimes b x).card : ℝ) * Real.log x =
        ∑ _p ∈ openPrimes b x, Real.log x := by simp
    _ ≤ ∑ p ∈ openPrimes b x, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log (by linarith) (hmem hp).1.le
    _ ≤ Chebyshev.theta (2 * x) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by positivity)).2 (hmem hp).2.1.le,
          (hmem hp).2.2.1⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    _ ≤ _ := by
      calc
        Chebyshev.theta (2 * x) ≤ Real.log 4 * (2 * x) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
        _ = (2 * Real.log 4) * x := by ring

/-- Chebyshev's upper bound rules out an exponent below one. -/
theorem not_bound_of_lt_one {a : ℚ} (ha : a < 1) : ¬ Bound a := by
  intro h
  obtain ⟨c, X, hc, hX, h⟩ := h (-2) (by norm_num) (by
    rintro ⟨z, hz⟩
    nlinarith [mul_self_nonneg z])
  have ha' : 0 < 1 - (a : ℝ) := by exact sub_pos.mpr (by exact_mod_cast ha)
  have ht : Tendsto (fun x : ℝ => Real.log x ^ (1 - (a : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop ha').comp Real.tendsto_log_atTop
  have hlarge := (tendsto_atTop.1 ht) (2 * Real.log 4 / c + 1)
  obtain ⟨x, hlarge, hx⟩ := (hlarge.and (eventually_ge_atTop X)).exists
  have hx2 := hX.trans hx
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos (by linarith : 1 < x)
  have hlow := (div_le_iff₀ (Real.rpow_pos_of_pos hlog (a : ℝ))).1 (h x hx)
  have hjoint :
      (c * x) * Real.log x ^ (1 - (a : ℝ)) ≤ ((openPrimes (-2) x).card : ℝ) * Real.log x := by
    calc
      _ ≤ (((openPrimes (-2) x).card : ℝ) * Real.log x ^ (a : ℝ)) *
          Real.log x ^ (1 - (a : ℝ)) :=
        mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hlog.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hlog, add_sub_cancel]
        simp
  have hle : c * Real.log x ^ (1 - (a : ℝ)) ≤ 2 * Real.log 4 := by
    apply le_of_mul_le_mul_right _ hx0
    calc
      _ = (c * x) * Real.log x ^ (1 - (a : ℝ)) := by ring
      _ ≤ _ := hjoint.trans (dyadic_card_mul_log_le (-2) hx2)
  have hstrict : 2 * Real.log 4 < c * Real.log x ^ (1 - (a : ℝ)) := by
    have hl : 2 * Real.log 4 / c < Real.log x ^ (1 - (a : ℝ)) := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hc).1 hl
  exact (not_lt_of_ge hle) hstrict

end BigOSpeedrun.PrimitiveRoots
