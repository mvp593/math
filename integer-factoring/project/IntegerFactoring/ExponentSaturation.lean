/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ModularArithmetic

namespace IntegerFactoring

/-- An LCM fold with a supplied initial multiple. -/
def foldLcm (seed : Nat) (values : List Nat) : Nat := values.foldl Nat.lcm seed

theorem seed_dvd_foldLcm (seed : Nat) (values : List Nat) : seed ∣ foldLcm seed values := by
  induction values generalizing seed with
  | nil => exact Nat.dvd_refl _
  | cons x xs ih => exact Nat.dvd_trans (Nat.dvd_lcm_left seed x) (ih (seed.lcm x))

theorem mem_dvd_foldLcm (seed : Nat) {values : List Nat} {d : Nat} (hd : d ∈ values) :
    d ∣ foldLcm seed values := by
  induction values generalizing seed with
  | nil => cases hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with h | h
    · subst x
      exact Nat.dvd_trans (Nat.dvd_lcm_right seed d) (seed_dvd_foldLcm (seed.lcm d) xs)
    · exact ih (seed.lcm x) h

theorem foldLcm_ne_zero (seed : Nat) (values : List Nat)
    (hs : seed ≠ 0) (hv : ∀ d ∈ values, d ≠ 0) : foldLcm seed values ≠ 0 := by
  induction values generalizing seed with
  | nil => exact hs
  | cons x xs ih =>
    apply ih (seed.lcm x)
    · exact Nat.lcm_ne_zero hs (hv x (List.mem_cons.mpr (Or.inl rfl)))
    · exact fun d hd => hv d (List.mem_cons.mpr (Or.inr hd))

/-- Combine the verified orders and the multipliers allowed by the index bound.
Starting the first fold at two gives an even exponent. -/
def saturateExponent (orders indices : List Nat) : Nat :=
  foldLcm 2 orders * foldLcm 1 indices

theorem two_dvd_saturateExponent (orders indices : List Nat) : 2 ∣ saturateExponent orders indices :=
  Nat.dvd_trans (seed_dvd_foldLcm 2 orders) (Nat.dvd_mul_right _ _)

theorem saturateExponent_ne_zero (orders indices : List Nat)
    (ho : ∀ d ∈ orders, d ≠ 0) (hi : ∀ j ∈ indices, j ≠ 0) :
    saturateExponent orders indices ≠ 0 :=
  Nat.mul_ne_zero (foldLcm_ne_zero _ _ (by decide) ho) (foldLcm_ne_zero _ _ (by decide) hi)

theorem order_dvd_saturateExponent {d : Nat} {orders : List Nat} (indices : List Nat)
    (hd : d ∈ orders) : d ∣ saturateExponent orders indices :=
  Nat.dvd_trans (mem_dvd_foldLcm 2 hd) (Nat.dvd_mul_right _ _)

/-- Transfer the subgroup-index witness from a cofactor prime to the concrete
exponent consumed by the square-chain splitter. -/
theorem dvd_saturateExponent_of_index {s j : Nat} {orders indices : List Nat}
    (hj : j ∈ indices) (hs : s ∣ foldLcm 2 orders * j) :
    s ∣ saturateExponent orders indices := by
  obtain ⟨k, hk⟩ := mem_dvd_foldLcm 1 hj
  apply Nat.dvd_trans hs
  exact ⟨k, by rw [saturateExponent, hk, Nat.mul_assoc]⟩

private theorem pow_preserves_residue_one {n a e : Nat} (hn : 1 < n)
    (h : a ^ e % n = 1) (k : Nat) : a ^ (e * k) % n = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hn]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h, Nat.one_mul, Nat.mod_eq_of_lt hn]

theorem foldLcm_annihilates {n a e : Nat} {orders : List Nat} (seed : Nat)
    (hn : 1 < n) (he : e ∈ orders) (hcert : a ^ e % n = 1) :
    a ^ foldLcm seed orders % n = 1 := by
  obtain ⟨k, hk⟩ := mem_dvd_foldLcm seed he
  rw [hk]
  exact pow_preserves_residue_one hn hcert k

/-- The saturated exponent continues to annihilate every certified base. -/
theorem saturateExponent_annihilates {n a e : Nat} {orders : List Nat} (indices : List Nat)
    (hn : 1 < n) (he : e ∈ orders) (hcert : a ^ e % n = 1) :
    a ^ saturateExponent orders indices % n = 1 := by
  obtain ⟨k, hk⟩ := order_dvd_saturateExponent indices he
  rw [hk]
  exact pow_preserves_residue_one hn hcert k

/-- Verify each order certificate using the same modular-power routine as the
splitter. Zero exponents are excluded even for the identity base. -/
def verifyOrder (n : ℕ) (q : ℕ × ℕ) : Bool :=
  decide (q.2 ≠ 0 ∧ modularPower n q.1 q.2 = 1)

theorem verifyOrder_pow {n : ℕ} {q : ℕ × ℕ} (hn : n ≠ 0)
    (hverified : verifyOrder n q = true) : q.1 ^ q.2 % n = 1 := by
  have hc : q.2 ≠ 0 ∧ modularPower n q.1 q.2 = 1 := of_decide_eq_true hverified
  simpa only [modularPower_spec hn] using hc.2

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
