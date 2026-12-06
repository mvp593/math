/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs

namespace IntegerFactoring

/-- Scan the decoded factor list, keeping a running minimum initialized to the input. -/
def leastPrime (n : ℕ) (factors : List ℕ) : ℕ :=
  factors.foldl min n

private theorem le_foldl_min_iff (factors : List ℕ) (seed p : ℕ) :
    p ≤ leastPrime seed factors ↔ p ≤ seed ∧ ∀ q ∈ factors, p ≤ q := by
  induction factors generalizing seed with
  | nil => simp [leastPrime]
  | cons q rest ih =>
    change p ≤ leastPrime (min seed q) rest ↔
      p ≤ seed ∧ ∀ r ∈ q :: rest, p ≤ r
    simp only [ih, le_min_iff, List.forall_mem_cons, and_assoc]

theorem leastPrime_le_seed (n : ℕ) (factors : List ℕ) :
    leastPrime n factors ≤ n :=
  ((le_foldl_min_iff factors n _).mp le_rfl).1

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (factors : List ℕ)
    (hprime : ∀ q ∈ factors, Nat.Prime q) (hdvd : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil => exact (hp.not_dvd_one (by simpa using hdvd)).elim
  | cons q rest ih =>
    have hq := hprime q (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ r ∈ rest, Nat.Prime r :=
      fun r hr => hprime r (List.mem_cons_of_mem q hr)
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    · exact List.mem_cons_of_mem q (ih hrest h)

theorem leastPrime_eq_minFac {n : ℕ} {factors : List ℕ} (hn : 2 ≤ n)
    (hprod : factors.prod = n) (hprime : ∀ p ∈ factors, Nat.Prime p) :
    leastPrime n factors = n.minFac := by
  have hminPrime : n.minFac.Prime := Nat.minFac_prime (ne_of_gt (lt_of_lt_of_le (by decide) hn))
  have hmem : n.minFac ∈ factors := by
    apply prime_mem_of_dvd_prod hminPrime factors hprime
    rw [hprod]
    exact Nat.minFac_dvd n
  apply le_antisymm
  · exact ((le_foldl_min_iff factors n _).mp le_rfl).2 _ hmem
  · have hpos : 0 < n := lt_of_lt_of_le (by decide) hn
    refine (le_foldl_min_iff factors n _).mpr ⟨Nat.minFac_le hpos, ?_⟩
    intro p hp
    apply Nat.minFac_le_of_dvd (hprime p hp).two_le
    rw [← hprod]
    exact List.dvd_prod hp

private theorem pow_length_le_prod (factors : List ℕ)
    (hprime : ∀ p ∈ factors, Nat.Prime p) : 2 ^ factors.length ≤ factors.prod := by
  induction factors with
  | nil => simp
  | cons p rest ih =>
    have hp : 2 ≤ p := (hprime p (List.mem_cons.mpr (Or.inl rfl))).two_le
    have hrest : ∀ q ∈ rest, Nat.Prime q :=
      fun q hq => hprime q (List.mem_cons_of_mem p hq)
    rw [List.length_cons, pow_succ, List.prod_cons]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul (ih hrest) hp

/-- A complete prime factorization has at most `log₂ n` entries, with multiplicity. -/
theorem factor_count_le_log2 {n : ℕ} {factors : List ℕ} (hn : n ≠ 0)
    (hprod : factors.prod = n) (hprime : ∀ p ∈ factors, Nat.Prime p) :
    factors.length ≤ n.log2 := by
  apply (Nat.le_log2 hn).mpr
  rw [← hprod]
  exact pow_length_le_prod factors hprime

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
