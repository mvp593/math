/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord

/-!
Recursive (table-based) construction of cyclotomic polynomials over `ZMod p`.

`cycloTable n` is the explicit list `[Φ₀, Φ₁, …, Φₙ]` (with `Φ₀ = 1` as a
dummy entry, which agrees with Mathlib's `cyclotomic 0`), built by appending
one new entry at a time.  The new entry at stage `h` is obtained by dividing
`X ^ h - 1` (monic division) by the product of the already constructed values
at the proper divisors of `h`.  Because the values are stored in a list table,
each earlier value is computed only once: there is no exponential recursion.
-/

namespace AdaptiveTape.NativeMatrix

open Polynomial

variable {p : ℕ} [Fact p.Prime]

noncomputable section

/-- Product of the table entries at the proper divisors of `h` (missing
entries default to `1`). -/
def properDivisorProduct (table : List (ZMod p)[X]) (h : ℕ) : (ZMod p)[X] :=
  ((Nat.properDivisors h).toList.map (fun d => table.getD d 1)).prod

/-- One constructive step: divide `X ^ h - 1` by the product of the table
entries at the proper divisors of `h` (missing entries default to `1`). -/
def cycloStep (table : List (ZMod p)[X]) (h : ℕ) : (ZMod p)[X] :=
  (X ^ h - 1) /ₘ properDivisorProduct table h

/-- Append the next constructed cyclotomic polynomial to the table.
The new entry has index `table.length`. -/
def cycloTableNext (table : List (ZMod p)[X]) : List (ZMod p)[X] :=
  table ++ [cycloStep table table.length]

/-- The table `[Φ₀, …, Φₙ]` built iteratively, one index at a time. -/
def cycloTable : ℕ → List (ZMod p)[X]
  | 0 => [1]
  | n + 1 => cycloTableNext (cycloTable n)

/-- The constructed `h`-th entry of the table. -/
def cyclotomicBuilt (h : ℕ) : (ZMod p)[X] :=
  (cycloTable h).getD h 1

theorem cycloTable_length (n : ℕ) : (cycloTable (p := p) n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cycloTable, cycloTableNext, ih]

/-- If the table agrees with `cyclotomic` at every proper divisor of `h`,
then the table product at `h` is the product of those cyclotomic polynomials. -/
theorem properDivisorProduct_eq_of_table {table : List (ZMod p)[X]} {h : ℕ}
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    properDivisorProduct table h =
      ∏ d ∈ Nat.properDivisors h, cyclotomic d (ZMod p) := by
  unfold properDivisorProduct
  rw [Finset.prod_map_toList]
  exact Finset.prod_congr rfl htable

/-- The constructive step recovers `cyclotomic h` from a correct table. -/
theorem cycloStep_eq_cyclotomic {table : List (ZMod p)[X]} {h : ℕ} (hh : 0 < h)
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    cycloStep table h = cyclotomic h (ZMod p) := by
  unfold cycloStep
  rw [properDivisorProduct_eq_of_table htable,
    ← cyclotomic_eq_X_pow_sub_one_div hh]

/-- Exactness: the proper-divisor product times the constructed step is
`X ^ h - 1`. -/
theorem properDivisorProduct_mul_cycloStep {table : List (ZMod p)[X]} {h : ℕ}
    (hh : 0 < h)
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    properDivisorProduct table h * cycloStep table h = X ^ h - 1 := by
  rw [cycloStep_eq_cyclotomic hh htable, properDivisorProduct_eq_of_table htable,
    ← prod_cyclotomic_eq_X_pow_sub_one hh (ZMod p),
    ← Nat.cons_self_properDivisors hh.ne', Finset.prod_cons, mul_comm]

/-- Exactness, remainder form: `X ^ h - 1` divides evenly by the
proper-divisor product (remainder `0`). -/
theorem properDivisorProduct_dvd_X_pow_sub_one {table : List (ZMod p)[X]} {h : ℕ}
    (hh : 0 < h)
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    properDivisorProduct table h ∣ X ^ h - 1 :=
  ⟨cycloStep table h, (properDivisorProduct_mul_cycloStep hh htable).symm⟩

/-- The proper-divisor product has natural degree `∑ d ∣ h, d < h, φ(d)`. -/
theorem natDegree_properDivisorProduct {table : List (ZMod p)[X]} {h : ℕ}
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    (properDivisorProduct table h).natDegree =
      ∑ d ∈ Nat.properDivisors h, d.totient := by
  rw [properDivisorProduct_eq_of_table htable,
    Polynomial.natDegree_prod _ _ (fun d _ => cyclotomic_ne_zero d (ZMod p))]
  exact Finset.sum_congr rfl fun d _ => natDegree_cyclotomic d (ZMod p)

/-- The proper-divisor product has natural degree `h - φ(h) ≤ h`. -/
theorem natDegree_properDivisorProduct_le {table : List (ZMod p)[X]} {h : ℕ}
    (hh : 0 < h)
    (htable : ∀ d ∈ Nat.properDivisors h,
      table.getD d 1 = cyclotomic d (ZMod p)) :
    (properDivisorProduct table h).natDegree = h - h.totient ∧
      (properDivisorProduct table h).natDegree ≤ h := by
  have hsum : h.totient + ∑ d ∈ Nat.properDivisors h, d.totient = h := by
    have := Nat.sum_totient h
    rwa [← Nat.cons_self_properDivisors hh.ne', Finset.sum_cons] at this
  rw [natDegree_properDivisorProduct htable]
  omega

/-- Every entry of the iteratively built table is the corresponding
cyclotomic polynomial. -/
theorem cycloTable_getD (n i : ℕ) (hi : i ≤ n) :
    (cycloTable (p := p) n).getD i 1 = cyclotomic i (ZMod p) := by
  induction n generalizing i with
  | zero =>
    interval_cases i
    simp [cycloTable, cyclotomic_zero]
  | succ n ih =>
    by_cases hin : i ≤ n
    · show (cycloTableNext (cycloTable (p := p) n)).getD i 1 = _
      unfold cycloTableNext
      rw [List.getD_append _ _ _ _ (by rw [cycloTable_length]; omega)]
      exact ih i hin
    · have hi' : i = n + 1 := by omega
      subst hi'
      show (cycloTableNext (cycloTable (p := p) n)).getD (n + 1) 1 = _
      unfold cycloTableNext
      rw [List.getD_append_right _ _ _ _ (by rw [cycloTable_length]),
        cycloTable_length, Nat.sub_self]
      change _ = cyclotomic (n + 1) (ZMod p)
      apply cycloStep_eq_cyclotomic (Nat.succ_pos n)
      intro d hd
      exact ih d (by
        have := (Nat.mem_properDivisors.mp hd).2
        omega)

/-- The built entry at `h` is `cyclotomic h (ZMod p)`. -/
theorem cyclotomicBuilt_eq (h : ℕ) :
    cyclotomicBuilt (p := p) h = cyclotomic h (ZMod p) :=
  cycloTable_getD h h le_rfl

/-- The built table up to `h - 1` suffices: dividing `X ^ h - 1` by the
product of its proper-divisor entries gives `cyclotomic h`. -/
theorem cyclotomicBuilt_eq_divByMonic {h : ℕ} (hh : 0 < h) :
    cyclotomicBuilt (p := p) h =
      (X ^ h - 1) /ₘ properDivisorProduct (cycloTable (p := p) (h - 1)) h := by
  rw [cyclotomicBuilt_eq, cyclotomic_eq_X_pow_sub_one_div hh]
  congr 2
  exact (properDivisorProduct_eq_of_table (table := cycloTable (p := p) (h - 1)) (h := h) fun d hd => by
    have hd' := (Nat.mem_properDivisors.mp hd).2
    exact cycloTable_getD (h - 1) d (by omega)).symm

/-- Exactness for the built construction: proper-divisor product (from the
table `cycloTable (h-1)`) times `cyclotomicBuilt h` equals `X ^ h - 1`. -/
theorem properDivisorProduct_mul_cyclotomicBuilt {h : ℕ} (hh : 0 < h) :
    properDivisorProduct (cycloTable (p := p) (h - 1)) h *
        cyclotomicBuilt (p := p) h = X ^ h - 1 := by
  have htab : ∀ d ∈ Nat.properDivisors h,
      (cycloTable (p := p) (h - 1)).getD d 1 = cyclotomic d (ZMod p) := fun d hd =>
    cycloTable_getD (h - 1) d (by
      have := (Nat.mem_properDivisors.mp hd).2
      omega)
  rw [cyclotomicBuilt_eq, ← cycloStep_eq_cyclotomic hh htab]
  exact properDivisorProduct_mul_cycloStep hh htab

/-- Degree bound for the built construction: the proper-divisor product of
the table `cycloTable (h-1)` has natural degree `h - φ(h) ≤ h`. -/
theorem natDegree_properDivisorProduct_built_le {h : ℕ} (hh : 0 < h) :
    (properDivisorProduct (cycloTable (p := p) (h - 1)) h).natDegree =
        h - h.totient ∧
      (properDivisorProduct (cycloTable (p := p) (h - 1)) h).natDegree ≤ h := by
  apply natDegree_properDivisorProduct_le hh
  intro d hd
  exact cycloTable_getD (h - 1) d (by
    have := (Nat.mem_properDivisors.mp hd).2
    omega)

#print axioms cyclotomicBuilt_eq
#print axioms properDivisorProduct_mul_cyclotomicBuilt
#print axioms natDegree_properDivisorProduct_built_le

end

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
