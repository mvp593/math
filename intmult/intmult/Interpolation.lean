/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.NatAntidiagonal

/-! Exactness lemmas for the evaluation/interpolation reduction in Section 6.

These statements isolate the algebraic correctness requirement from the tape-level
cost of evaluating, storing, and interpolating the samples. -/

namespace AdaptiveTape

/-- A polynomial of degree at most `d` over `ℚ` is determined by its values at
all integer nodes `0, ..., d`. -/
theorem polynomial_eq_of_natNode_eval_eq {d : ℕ} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heval : ∀ j : ℕ, j ≤ d → p.eval (j : ℚ) = q.eval (j : ℚ)) :
    p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q
    (f := fun i : Fin (d + 1) => (i.val : ℚ))
  · intro i j hij
    apply Fin.ext
    change (i.val : ℚ) = (j.val : ℚ) at hij
    exact_mod_cast hij
  · intro i
    exact heval i.val (Nat.lt_succ_iff.mp i.isLt)
  · have hp' : p.natDegree < d + 1 := by omega
    have hq' : q.natDegree < d + 1 := by omega
    simpa using (max_lt_iff.mpr ⟨hp', hq'⟩)

/-- Multiplying two polynomials of degree below `r` has degree at most the
last interpolation degree `2*r - 2`. -/
theorem natDegree_mul_le_twice_sub_two {r : ℕ} {a b : Polynomial ℚ}
    (ha : a.natDegree < r) (hb : b.natDegree < r) :
    (a * b).natDegree ≤ 2 * r - 2 := by
  have h := Polynomial.natDegree_mul_le (p := a) (q := b)
  omega

/-- The rational Lagrange basis polynomial for node `j` among `0, ..., d`.
Every factor is normalized to have value one at `j`. -/
noncomputable def lagrangeBasis {d : ℕ} (j : Fin (d + 1)) : Polynomial ℚ :=
  ∏ i ∈ Finset.univ.erase j,
    (Polynomial.X - Polynomial.C (i.val : ℚ)) *
      Polynomial.C (((j.val : ℚ) - (i.val : ℚ))⁻¹)

/-- The integer numerator of the Lagrange basis polynomial. -/
noncomputable def lagrangeNumerator {d : ℕ} (j : Fin (d + 1)) : Polynomial ℤ :=
  ∏ i ∈ Finset.univ.erase j,
    (Polynomial.X - Polynomial.C (i.val : ℤ))

/-- Multiplication by one integral linear factor increases the uniform
absolute coefficient bound by at most `1 + |a|`. -/
private lemma coeffBound_mul_factor (p : Polynomial ℤ) (a : ℤ) (M : ℕ)
    (h : ∀ n, |p.coeff n| ≤ (M : ℤ)) :
    ∀ n, |(p * (Polynomial.X - Polynomial.C a)).coeff n| ≤ (1 + |a|) * M := by
  intro n
  cases n with
  | zero =>
      have h0 := h 0
      have hn : (p * (Polynomial.X - Polynomial.C a)).coeff 0 = p.coeff 0 * (-a) := by simp
      rw [hn, abs_mul, abs_neg]
      calc
        |p.coeff 0| * |a| ≤ (M : ℤ) * |a| := mul_le_mul_of_nonneg_right h0 (abs_nonneg a)
        _ ≤ (1 + |a|) * M := by
          have hM : 0 ≤ (M : ℤ) := Nat.cast_nonneg M
          nlinarith [abs_nonneg a, hM]
  | succ n =>
      rw [Polynomial.coeff_mul_X_sub_C]
      have h₁ := h n
      have h₂ := h (n + 1)
      have ha : 0 ≤ |a| := abs_nonneg a
      calc
        |p.coeff n - p.coeff (n + 1) * a|
            ≤ |p.coeff n| + |p.coeff (n + 1) * a| := abs_sub _ _
        _ = |p.coeff n| + |p.coeff (n + 1)| * |a| := by rw [abs_mul]
        _ ≤ (M : ℤ) + (M : ℤ) * |a| := by
          exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ ha)
        _ = (1 + |a|) * M := by ring

/-- A product of `q` linear factors with roots of magnitude at most `d` has
all coefficients bounded by `(d+1)^q`. In particular this gives the
`O(d log(d+1))` coefficient-bit bound needed for the unscaled Lagrange
numerator. -/
private lemma coeffBound_prod_linearFactors {α : Type*} (s : Finset α) (f : α → ℤ) (d : ℕ)
    (hs : ∀ a ∈ s, |f a| ≤ (d : ℤ)) :
    ∀ n, |(∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))).coeff n|
      ≤ ((1 + (d : ℤ)) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases hn : n = 0
      · subst n
        simp
      · simp [Polynomial.coeff_one, hn]
  | @insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha]
      have hprev : ∀ n, |(∏ b ∈ s, (Polynomial.X - Polynomial.C (f b))).coeff n|
          ≤ ((1 + (d : ℤ)) ^ s.card) :=
        ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
      let P : Polynomial ℤ := ∏ b ∈ s, (Polynomial.X - Polynomial.C (f b))
      have hstep := coeffBound_mul_factor P (f a) ((1 + d) ^ s.card) hprev n
      have hA := hs a (Finset.mem_insert_self a s)
      have hfactor : 1 + |f a| ≤ (1 + (d : ℤ)) := by omega
      have hbound : (1 + |f a|) * ((1 + (d : ℤ)) ^ s.card)
          ≤ ((1 + (d : ℤ)) ^ (s.card + 1)) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (show 0 ≤ (1 + (d : ℤ)) by positivity) s.card]
      have hcomm : (Polynomial.X - Polynomial.C (f a)) * P =
          P * (Polynomial.X - Polynomial.C (f a)) := mul_comm _ _
      rw [hcomm]
      simpa [P, Finset.card_insert_of_notMem ha] using hstep.trans hbound

/-- Every coefficient of the integer Lagrange numerator has at most
`d log₂(d+1)` bits up to the conventional additive constants. -/
theorem coeff_lagrangeNumerator_abs_le {d : ℕ} (j : Fin (d + 1)) :
    ∀ n, |(lagrangeNumerator j).coeff n| ≤ ((1 + (d : ℤ)) ^ d) := by
  unfold lagrangeNumerator
  have hprod := coeffBound_prod_linearFactors (Finset.univ.erase j)
    (fun i : Fin (d + 1) => (i.val : ℤ)) d ?_
  · simpa using hprod
  · intro i hi
    exact_mod_cast Nat.le_of_lt_succ i.isLt

/-- The signed denominator of the Lagrange basis product. -/
noncomputable def lagrangeDenominator {d : ℕ} (j : Fin (d + 1)) : ℚ :=
  ∏ i ∈ Finset.univ.erase j, ((j.val : ℚ) - (i.val : ℚ))

/-- Reindex a product omitting one finite node by the ordered list of the
remaining nodes, using `succAbove`. This exposes the two intervals on either
side of the omitted interpolation node. -/
theorem prod_erase_eq_succAbove {α : Type*} [CommMonoid α] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → α) :
    ∏ i ∈ (Finset.univ.erase j), f i = ∏ i : Fin n, f (j.succAbove i) := by
  classical
  have h : (Finset.univ : Finset (Fin (n + 1))).erase j =
      Finset.univ.map (Fin.succAboveEmb j) := by
    rw [Fin.univ_succAbove n j]
    simp
  rw [h, Finset.prod_map]
  rfl

/-- The signed denominator, reindexed by the `d` nodes other than `j`. -/
theorem lagrangeDenominator_succAbove {d : ℕ} (j : Fin (d + 1)) :
    lagrangeDenominator j =
      ∏ i : Fin d, ((j.val : ℚ) - ((j.succAbove i).val : ℚ)) := by
  unfold lagrangeDenominator
  rw [prod_erase_eq_succAbove]

private theorem prod_range_cast_succ (n : ℕ) :
    (∏ i ∈ Finset.range n, ((i : ℚ) + 1)) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- At node `j`, the distances to the lower nodes are `j,…,1` and to
 the higher nodes are `-1,…,-(d-j)`. -/
theorem lagrangeDenominator_eq_signed_factorials {d : ℕ} (j : Fin (d + 1)) :
    lagrangeDenominator j =
      (-1 : ℚ) ^ (d - j.val) * (j.val.factorial : ℚ) * ((d - j.val).factorial : ℚ) := by
  let f (i : ℕ) := if i < j.val then (j.val : ℚ) - i else (j.val : ℚ) - (i + 1)
  have htotal : j.val + (d - j.val) = d := by omega
  have hlower : (∏ i ∈ Finset.range j.val, f i) = (j.val.factorial : ℚ) := by
    calc
      _ = ∏ i ∈ Finset.range j.val, (((j.val - 1 - i : ℕ) : ℚ) + 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have h := Finset.mem_range.mp hi
        have he : j.val - 1 - i + 1 = j.val - i := by omega
        rw [show f i = (j.val : ℚ) - i by simp [f, h], ← Nat.cast_sub h.le]
        exact_mod_cast he.symm
      _ = _ := (Finset.prod_range_reflect (fun i => (i : ℚ) + 1) _).trans
        (prod_range_cast_succ _)
  have hupper : (∏ i ∈ Finset.range (d - j.val), f (j.val + i)) =
      (-1 : ℚ) ^ (d - j.val) * ((d - j.val).factorial : ℚ) := by
    calc
      _ = ∏ i ∈ Finset.range (d - j.val), (-1 : ℚ) * ((i : ℚ) + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [f, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false, Nat.cast_add]
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, prod_range_cast_succ]; simp
  calc
    lagrangeDenominator j = ∏ i : Fin d, f i.val := by
      rw [lagrangeDenominator_succAbove]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i.val < j.val
      · rw [Fin.succAbove_of_castSucc_lt j i h]
        simp [f, h]
      · rw [Fin.succAbove_of_le_castSucc j i (Nat.le_of_not_gt h)]
        simp [f, h]
    _ = ∏ i ∈ Finset.range d, f i := Fin.prod_univ_eq_prod_range f d
    _ = ∏ i ∈ Finset.range (j.val + (d - j.val)), f i := by
      rw [htotal]
    _ = (∏ i ∈ Finset.range j.val, f i) *
          ∏ i ∈ Finset.range (d - j.val), f (j.val + i) :=
      Finset.prod_range_add f j.val (d - j.val)
    _ = _ := by rw [hlower, hupper]; ring

/-- The unsigned factorial product divides the common denominator `d!`. -/
theorem lagrange_factorial_denominator_dvd {d : ℕ} (j : Fin (d + 1)) :
    Nat.factorial j.val * Nat.factorial (d - j.val) ∣ Nat.factorial d := by
  refine ⟨Nat.choose d j.val, ?_⟩
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)).symm

/-- The signed Lagrange denominator is the rational image of an integer. -/
theorem lagrangeDenominator_intCast {d : ℕ} (j : Fin (d + 1)) :
    lagrangeDenominator j =
      (∏ i ∈ Finset.univ.erase j, ((j.val : ℤ) - (i.val : ℤ))) := by
  classical
  unfold lagrangeDenominator
  norm_cast

/-- The signed Lagrange denominator is nonzero. -/
theorem lagrangeDenominator_ne_zero {d : ℕ} (j : Fin (d + 1)) :
    lagrangeDenominator j ≠ 0 := by
  classical
  unfold lagrangeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi h
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  apply hij
  apply Fin.ext
  exact_mod_cast (sub_eq_zero.mp h).symm

/-- Mapping the integer numerator polynomial to the rationals gives the
product of its rational linear factors. -/
theorem lagrangeNumerator_map {d : ℕ} (j : Fin (d + 1)) :
    (lagrangeNumerator j).map (Int.castRingHom ℚ) =
      ∏ i ∈ Finset.univ.erase j,
        (Polynomial.X - Polynomial.C (i.val : ℚ)) := by
  simp [lagrangeNumerator, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X]

/-- Clearing the denominator product from a rational Lagrange basis gives the
product of its rational linear numerator factors. -/
theorem lagrangeBasis_clearDenominatorQ {d : ℕ} (j : Fin (d + 1)) :
    Polynomial.C (lagrangeDenominator j) * lagrangeBasis j =
      ∏ i ∈ Finset.univ.erase j,
        (Polynomial.X - Polynomial.C (i.val : ℚ)) := by
  classical
  let S := Finset.univ.erase j
  let gap : Fin (d + 1) → ℚ := fun i => (j.val : ℚ) - (i.val : ℚ)
  have hC : Polynomial.C (∏ i ∈ S, gap i) =
      ∏ i ∈ S, Polynomial.C (gap i) := by
    exact map_prod (Polynomial.C : ℚ →+* Polynomial ℚ) gap S
  unfold lagrangeDenominator lagrangeBasis
  rw [hC, Finset.prod_mul_distrib]
  have hgap : ∀ i ∈ S, gap i ≠ 0 := by
    intro i hi hzero
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    apply hij
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp hzero).symm
  have hprod : ∏ i ∈ S,
      (Polynomial.C (gap i) * Polynomial.C (gap i)⁻¹) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [← Polynomial.C_mul]
    simp [hgap i hi]
  have hden : (∏ i ∈ S, Polynomial.C (gap i)) *
      (∏ i ∈ S, Polynomial.C (gap i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact hprod
  calc
    (∏ i ∈ S, Polynomial.C (gap i)) *
        ((∏ i ∈ S, (Polynomial.X - Polynomial.C (i.val : ℚ))) *
          ∏ i ∈ S, Polynomial.C (gap i)⁻¹) =
        (∏ i ∈ S, (Polynomial.X - Polynomial.C (i.val : ℚ))) := by
          calc
            _ = (∏ i ∈ S, (Polynomial.X - Polynomial.C (i.val : ℚ))) *
                ((∏ i ∈ S, Polynomial.C (gap i)) *
                  ∏ i ∈ S, Polynomial.C (gap i)⁻¹) := by ac_rfl
            _ = _ := by rw [hden]; simp
/-- Clearing the denominator product gives an integer polynomial. -/
theorem lagrangeBasis_clearDenominator {d : ℕ} (j : Fin (d + 1)) :
    Polynomial.C (lagrangeDenominator j) * lagrangeBasis j =
      (lagrangeNumerator j).map (Int.castRingHom ℚ) := by
  rw [lagrangeBasis_clearDenominatorQ, lagrangeNumerator_map]

/-- The signed integer multiplier which changes the node-specific denominator
into the common denominator `d!`. -/
def lagrangeFactorialWeight {d : ℕ} (j : Fin (d + 1)) : ℤ :=
  (-1 : ℤ) ^ (d - j.val) * (d.choose j.val : ℤ)

theorem lagrangeFactorialWeight_mul_denominator {d : ℕ} (j : Fin (d + 1)) :
    (lagrangeFactorialWeight j : ℚ) * lagrangeDenominator j = (d.factorial : ℚ) := by
  have hchoose : (d.choose j.val : ℚ) * (j.val.factorial : ℚ) *
      ((d - j.val).factorial : ℚ) = (d.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
  have hsign : (-1 : ℚ) ^ (d - j.val) * (-1 : ℚ) ^ (d - j.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [lagrangeDenominator_eq_signed_factorials]
  unfold lagrangeFactorialWeight
  push_cast
  calc
    _ = ((-1 : ℚ) ^ (d - j.val) * (-1 : ℚ) ^ (d - j.val)) *
        ((d.choose j.val : ℚ) * (j.val.factorial : ℚ) * ((d - j.val).factorial : ℚ)) := by ring
    _ = _ := by rw [hsign, one_mul, hchoose]

/-- The explicit integer polynomial representing `d!` times a Lagrange basis. -/
noncomputable def lagrangeFactorialBasis {d : ℕ} (j : Fin (d + 1)) : Polynomial ℤ :=
  Polynomial.C (lagrangeFactorialWeight j) * lagrangeNumerator j

theorem lagrangeFactorialBasis_map {d : ℕ} (j : Fin (d + 1)) :
    (lagrangeFactorialBasis j).map (Int.castRingHom ℚ) =
      Polynomial.C (d.factorial : ℚ) * lagrangeBasis j := by
  unfold lagrangeFactorialBasis
  rw [Polynomial.map_mul, Polynomial.map_C, ← lagrangeBasis_clearDenominator,
    ← mul_assoc, ← Polynomial.C_mul]
  change Polynomial.C ((lagrangeFactorialWeight j : ℚ) * lagrangeDenominator j) * _ = _
  rw [lagrangeFactorialWeight_mul_denominator]

/-- The coefficients of the common-denominator integer basis polynomial have
`O(d log(d+1))` bits: the binomial multiplier contributes at most `d` bits
and the product of the `d` linear factors contributes at most
`d log₂(d+1)` bits. -/
theorem coeff_lagrangeFactorialBasis_abs_le {d : ℕ} (j : Fin (d + 1)) :
    ∀ n, |(lagrangeFactorialBasis j).coeff n|
      ≤ ((2 : ℤ) ^ d) * ((1 + (d : ℤ)) ^ d) := by
  intro n
  rw [lagrangeFactorialBasis, Polynomial.coeff_C_mul]
  rw [abs_mul]
  have hnum := coeff_lagrangeNumerator_abs_le j n
  have hchoose : (d.choose j.val : ℤ) ≤ (2 : ℤ) ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d j.val
  have hweight : |lagrangeFactorialWeight j| ≤ (2 : ℤ) ^ d := by
    unfold lagrangeFactorialWeight
    have hc : 0 ≤ (d.choose j.val : ℤ) := Int.natCast_nonneg _
    rw [abs_mul, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc]
    exact hchoose
  have hnonneg : 0 ≤ |(lagrangeNumerator j).coeff n| := abs_nonneg _
  exact mul_le_mul hweight hnum hnonneg (by positivity)

/-- The Lagrange basis is one at its own interpolation node. -/
theorem eval_lagrangeBasis_self {d : ℕ} (j : Fin (d + 1)) :
    (lagrangeBasis j).eval (j.val : ℚ) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hdiff : (j.val : ℚ) - (i.val : ℚ) ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp h).symm
  exact mul_inv_cancel₀ hdiff

/-- The Lagrange basis vanishes at every other interpolation node. -/
theorem eval_lagrangeBasis_of_ne {d : ℕ} (j k : Fin (d + 1)) (hkj : k ≠ j) :
    (lagrangeBasis j).eval (k.val : ℚ) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  simp

/-- Interpolate a finite table of rational values by the Lagrange basis. -/
noncomputable def lagrangeInterpolant {d : ℕ} (values : Fin (d + 1) → ℚ) :
    Polynomial ℚ :=
  ∑ j : Fin (d + 1), Polynomial.C (values j) * lagrangeBasis j

/-- The Lagrange interpolant has exactly the supplied value at every node. -/
theorem lagrangeInterpolant_eval {d : ℕ} (values : Fin (d + 1) → ℚ)
    (k : Fin (d + 1)) :
    (lagrangeInterpolant values).eval (k.val : ℚ) = values k := by
  classical
  unfold lagrangeInterpolant
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp [eval_lagrangeBasis_self]
  · intro j hj hjk
    rw [Polynomial.eval_mul]
    apply mul_eq_zero.mpr
    right
    exact eval_lagrangeBasis_of_ne j k hjk.symm
  · simp

/-- Every Lagrange basis polynomial has degree at most `d`. -/
theorem natDegree_lagrangeBasis_le {d : ℕ} (j : Fin (d + 1)) :
    (lagrangeBasis j).natDegree ≤ d := by
  classical
  unfold lagrangeBasis
  calc
    (∏ i ∈ Finset.univ.erase j,
        (Polynomial.X - Polynomial.C (i.val : ℚ)) *
          Polynomial.C (((j.val : ℚ) - (i.val : ℚ))⁻¹)).natDegree
        ≤ ∑ i ∈ Finset.univ.erase j,
          ((Polynomial.X - Polynomial.C (i.val : ℚ)) *
            Polynomial.C (((j.val : ℚ) - (i.val : ℚ))⁻¹)).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ Finset.univ.erase j, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        ((Polynomial.X - Polynomial.C (i.val : ℚ)) *
            Polynomial.C (((j.val : ℚ) - (i.val : ℚ))⁻¹)).natDegree
            ≤ (Polynomial.X - Polynomial.C (i.val : ℚ)).natDegree +
                (Polynomial.C (((j.val : ℚ) - (i.val : ℚ))⁻¹)).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 1 := by
          rw [Polynomial.natDegree_X_sub_C]
          simp
    _ = d := by simp [Fintype.card_fin]

/-- The interpolant has degree at most the final node index. -/
theorem natDegree_lagrangeInterpolant_le {d : ℕ} (values : Fin (d + 1) → ℚ) :
    (lagrangeInterpolant values).natDegree ≤ d := by
  classical
  unfold lagrangeInterpolant
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  calc
    (Polynomial.C (values j) * lagrangeBasis j).natDegree
        ≤ (Polynomial.C (values j)).natDegree + (lagrangeBasis j).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ d := by simp [natDegree_lagrangeBasis_le]

/-- Lagrange interpolation reconstructs every polynomial of degree at most `d`. -/
theorem lagrangeInterpolant_eq_of_degree {d : ℕ} (p : Polynomial ℚ)
    (hp : p.natDegree ≤ d) :
    lagrangeInterpolant (d := d)
      (fun j : Fin (d + 1) => p.eval (j.val : ℚ)) = p := by
  apply polynomial_eq_of_natNode_eval_eq (d := d)
    (natDegree_lagrangeInterpolant_le (d := d) _ ) hp
  intro j hj
  let k : Fin (d + 1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
  simpa [k] using lagrangeInterpolant_eval (d := d)
    (fun i => p.eval (i.val : ℚ)) k

/-- The sampled values of a product determine the product whenever the
reconstructed polynomial has the expected degree bound. -/
theorem polynomial_product_of_natNode_eval_eq {r : ℕ}
    {a b reconstructed : Polynomial ℚ}
    (hprod : (a * b).natDegree ≤ 2 * r - 2)
    (hrec : reconstructed.natDegree ≤ 2 * r - 2)
    (heval : ∀ j : ℕ, j ≤ 2 * r - 2 →
      reconstructed.eval (j : ℚ) = a.eval (j : ℚ) * b.eval (j : ℚ)) :
    reconstructed = a * b := by
  apply polynomial_eq_of_natNode_eval_eq hrec hprod
  intro j hj
  simpa only [Polynomial.eval_mul] using heval j hj

/-- Exactness of polynomial interpolation for the product of two degree-`< r`
input polynomials, once the reconstruction matches every integer sample. -/
theorem polynomial_product_of_natNode_eval_eq_of_degree {r : ℕ}
    {a b reconstructed : Polynomial ℚ}
    (ha : a.natDegree < r) (hb : b.natDegree < r)
    (hrec : reconstructed.natDegree ≤ 2 * r - 2)
    (heval : ∀ j : ℕ, j ≤ 2 * r - 2 →
      reconstructed.eval (j : ℚ) = a.eval (j : ℚ) * b.eval (j : ℚ)) :
    reconstructed = a * b := by
  exact polynomial_product_of_natNode_eval_eq
    (natDegree_mul_le_twice_sub_two ha hb) hrec heval

/-- The explicit Lagrange interpolant of the pointwise product samples is the
polynomial product, for inputs of degree strictly less than `r`. -/
theorem lagrangeInterpolant_mul_of_degree {r : ℕ} {a b : Polynomial ℚ}
    (ha : a.natDegree < r) (hb : b.natDegree < r) :
    lagrangeInterpolant (d := 2 * r - 2)
      (fun j : Fin (2 * r - 2 + 1) => a.eval (j.val : ℚ) * b.eval (j.val : ℚ)) =
      a * b := by
  apply polynomial_product_of_natNode_eval_eq_of_degree ha hb
    (hrec := natDegree_lagrangeInterpolant_le _)
  intro j hj
  let k : Fin (2 * r - 2 + 1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
  simpa [k, Polynomial.eval_mul] using
    lagrangeInterpolant_eval (d := 2 * r - 2)
      (fun i : Fin (2 * r - 2 + 1) => a.eval (i.val : ℚ) * b.eval (i.val : ℚ)) k

/-- If both input polynomials have nonnegative coefficients bounded by `B`,
then the coefficient at degree `n` of their product is bounded by the number
of summands in the convolution, `n+1`, times `B²`. -/
theorem coeff_mul_nonneg_bound {a b : Polynomial ℤ} {B : ℤ}
    (hB : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a.coeff i ∧ a.coeff i ≤ B)
    (hb : ∀ i, 0 ≤ b.coeff i ∧ b.coeff i ≤ B) (n : ℕ) :
    0 ≤ (a * b).coeff n ∧
      (a * b).coeff n ≤ ((n + 1 : ℕ) : ℤ) * B ^ 2 := by
  rw [Polynomial.coeff_mul]
  constructor
  · apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (ha x.1).1 (hb x.2).1
  · calc
      (∑ x ∈ Finset.antidiagonal n, a.coeff x.1 * b.coeff x.2)
          ≤ ∑ x ∈ Finset.antidiagonal n, B ^ 2 := by
            apply Finset.sum_le_sum
            intro x hx
            calc
              a.coeff x.1 * b.coeff x.2 ≤ B * B :=
                mul_le_mul (ha x.1).2 (hb x.2).2 (hb x.2).1 hB
              _ = B ^ 2 := by ring
      _ = ((n + 1 : ℕ) : ℤ) * B ^ 2 := by simp

/-- If the first input has degree below `r`, at most `r` summands in any
coefficient of the product are nonzero. Thus nonnegative coefficients bounded
by `B` produce product coefficients at most `r B²`, for every output degree. -/
theorem coeff_mul_nonneg_bound_degree {a b : Polynomial ℤ} {B : ℤ} {r n : ℕ}
    (hB : 0 ≤ B) (haDeg : a.natDegree < r)
    (ha : ∀ i, 0 ≤ a.coeff i ∧ a.coeff i ≤ B)
    (hb : ∀ i, 0 ≤ b.coeff i ∧ b.coeff i ≤ B) :
    0 ≤ (a * b).coeff n ∧ (a * b).coeff n ≤ (r : ℤ) * B ^ 2 := by
  have hsum : (a * b).coeff n =
      ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) := by
    calc
      (a * b).coeff n =
          ∑ x ∈ Finset.antidiagonal n, a.coeff x.1 * b.coeff x.2 :=
        Polynomial.coeff_mul _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) :=
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => a.coeff i * b.coeff j) n
  rw [hsum]
  let s := (Finset.range (n + 1)).filter (fun i => i < r)
  have hrestrict : (∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i)) =
      ∑ i ∈ s, a.coeff i * b.coeff (n - i) := by
    rw [show s = (Finset.range (n + 1)).filter (fun i => i < r) by rfl]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hir : i < r
    · simp [hir]
    · have hz : a.coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      simp [hir, hz]
  rw [hrestrict]
  have hsubset : s ⊆ Finset.range r := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact hi.2
  have hcard : s.card ≤ r := (Finset.card_le_card hsubset).trans (by simp)
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (ha i).1 (hb (n - i)).1
  · calc
      (∑ i ∈ s, a.coeff i * b.coeff (n - i))
          ≤ ∑ i ∈ s, B ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            calc
              a.coeff i * b.coeff (n - i) ≤ B * B :=
                mul_le_mul (ha i).2 (hb (n - i)).2 (hb (n - i)).1 hB
              _ = B ^ 2 := by ring
      _ = (s.card : ℤ) * B ^ 2 := by simp
      _ ≤ (r : ℤ) * B ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg B)

/-- The coefficient bound needed for binary digit-polynomial multiplication:
if both inputs have nonnegative coefficients smaller than `2^u`, and one has
fewer than `r` coefficients, each coefficient of their product is at most
`r (2^u - 1)^2`. -/
theorem coeff_mul_digit_bound {a b : Polynomial ℤ} {u r n : ℕ}
    (haDeg : a.natDegree < r)
    (ha : ∀ i, 0 ≤ a.coeff i ∧ a.coeff i < (2 : ℤ) ^ u)
    (hb : ∀ i, 0 ≤ b.coeff i ∧ b.coeff i < (2 : ℤ) ^ u) :
    0 ≤ (a * b).coeff n ∧
      (a * b).coeff n ≤ (r : ℤ) * ((2 : ℤ) ^ u - 1) ^ 2 := by
  have hpow : 1 ≤ (2 : ℤ) ^ u := by
    exact_mod_cast (Nat.one_le_pow u 2 (by decide : 0 < 2))
  apply coeff_mul_nonneg_bound_degree (B := (2 : ℤ) ^ u - 1)
  · omega
  · exact haDeg
  · intro i
    have hi := ha i
    constructor
    · exact hi.1
    · omega
  · intro i
    have hi := hb i
    constructor
    · exact hi.1
    · omega

/-- Interpret a little-endian list of natural-number digits as its coefficient
polynomial. The coefficient at index `i` is the stored digit, or zero beyond
the end of the list. -/
noncomputable def digitPolynomial : List ℕ → Polynomial ℤ
  | [] => 0
  | digit :: rest => Polynomial.C (digit : ℤ) +
      Polynomial.X * digitPolynomial rest

@[simp] theorem digitPolynomial_coeff (digits : List ℕ) (n : ℕ) :
    (digitPolynomial digits).coeff n =
      if n < digits.length then (digits.getD n 0 : ℤ) else 0 := by
  induction digits generalizing n with
  | nil => simp [digitPolynomial]
  | cons digit rest ih =>
    cases n with
    | zero => simp [digitPolynomial]
    | succ n => simp [digitPolynomial, ih]

theorem digitPolynomial_natDegree_lt (digits : List ℕ) {r : ℕ}
    (hr : 0 < r) (hlen : digits.length ≤ r) :
    (digitPolynomial digits).natDegree < r := by
  have hle : (digitPolynomial digits).natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
      intro n hn
      rw [digitPolynomial_coeff]
      have hnot : ¬ n < digits.length := by omega
      simp [hnot])
  omega

theorem digitPolynomial_coeff_bounds (digits : List ℕ) (u : ℕ)
    (hdigits : ∀ d ∈ digits, d < 2 ^ u) :
    ∀ i, 0 ≤ (digitPolynomial digits).coeff i ∧
      (digitPolynomial digits).coeff i < (2 : ℤ) ^ u := by
  intro i
  rw [digitPolynomial_coeff]
  by_cases hi : i < digits.length
  · simp only [hi, ite_true]
    have hm : digits.getD i 0 ∈ digits := by
      rw [← List.getElem_eq_getD (h := hi) 0]
      exact List.getElem_mem hi
    have hd := hdigits (digits.getD i 0) hm
    constructor
    · exact_mod_cast (Nat.zero_le (digits.getD i 0))
    · exact_mod_cast hd
  · simp only [hi, ite_false]
    constructor
    · exact le_rfl
    · have hp : 0 < (2 : ℤ) ^ u := by
        exact_mod_cast (Nat.pow_pos (by decide : 0 < 2))
      exact hp

/-- The convolution estimate for actual finite digit lists. Each digit is
strictly below `2^u`; if the first list has at most `r` positions and `r > 0`,
every product coefficient is at most `r (2^u - 1)^2`. -/
theorem digitPolynomial_mul_coeff_bound {digitsA digitsB : List ℕ} {u r n : ℕ}
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u) (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    0 ≤ (digitPolynomial digitsA * digitPolynomial digitsB).coeff n ∧
      (digitPolynomial digitsA * digitPolynomial digitsB).coeff n ≤
        (r : ℤ) * ((2 : ℤ) ^ u - 1) ^ 2 := by
  apply coeff_mul_digit_bound (r := r) (u := u)
  · exact digitPolynomial_natDegree_lt digitsA hr hlenA
  · exact digitPolynomial_coeff_bounds digitsA u hA
  · exact digitPolynomial_coeff_bounds digitsB u hB

theorem digitPolynomial_mul_coeff_nat_bound {digitsA digitsB : List ℕ} {u r n : ℕ}
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u) (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    Int.toNat ((digitPolynomial digitsA * digitPolynomial digitsB).coeff n) ≤
      r * (2 ^ u - 1) ^ 2 := by
  have h := digitPolynomial_mul_coeff_bound (n := n) hr hlenA hA hB
  have hEq : ((r * (2 ^ u - 1) ^ 2 : ℕ) : ℤ) =
      (r : ℤ) * ((2 : ℤ) ^ u - 1) ^ 2 := by
    norm_num only [Nat.cast_mul, Nat.cast_pow]
    rw [Nat.cast_sub (Nat.one_le_pow u 2 (by decide : 0 < 2))]
    simp
  apply Int.toNat_le.2
  exact h.2.trans (le_of_eq hEq.symm)

/-- One base-`B` carry step preserves the `r*B` carry bound when the incoming
coefficient is at most `r*(B-1)^2`. This is the local arithmetic invariant
used by the final carry scan; it does not by itself implement or cost the scan. -/
theorem baseCarry_step_bounded {r B coefficient carry : ℕ} (hB : 1 ≤ B)
    (hCoefficient : coefficient ≤ r * (B - 1) ^ 2)
    (hCarry : carry ≤ r * B) :
    (coefficient + carry) / B ≤ r * B := by
  apply Nat.div_le_of_le_mul
  calc
    coefficient + carry ≤ r * (B - 1) ^ 2 + r * B :=
      Nat.add_le_add hCoefficient hCarry
    _ ≤ B * (r * B) := by
      let m := B - 1
      have hsub : m + 1 = B := by dsimp [m]; exact Nat.sub_add_cancel hB
      rw [← hsub]
      simp [m]
      nlinarith [Nat.zero_le r, Nat.zero_le (r * m)]

/-- Normalize a little-endian coefficient stream by one ordinary base-`B`
carry pass, returning the output digits and the final carry. -/
def carryNormalize (B : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], carry => ([], carry)
  | coefficient :: rest, carry =>
      let total := coefficient + carry
      let (digits, finalCarry) := carryNormalize B rest (total / B)
      (total % B :: digits, finalCarry)

private theorem carryNormalize_zeroes (B n : ℕ) :
    carryNormalize B (List.replicate n 0) 0 = (List.replicate n 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, carryNormalize, ih]

/-- Interpret a little-endian digit list as a natural number. -/
def littleEndianValue (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | digit :: rest => digit + B * littleEndianValue B rest

private theorem littleEndianValue_zeroes (B n : ℕ) :
    littleEndianValue B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, littleEndianValue, ih]

/-- The digit polynomial evaluates to the natural number represented by its
little-endian digit list. -/
theorem digitPolynomial_eval (digits : List ℕ) (B : ℕ) :
    (digitPolynomial digits).eval (B : ℤ) = (littleEndianValue B digits : ℤ) := by
  induction digits with
  | nil => simp [digitPolynomial, littleEndianValue]
  | cons digit rest ih =>
    simp [digitPolynomial, littleEndianValue, ih, Polynomial.eval_mul]

theorem carryNormalize_final_le (B r : ℕ) (hB : 1 ≤ B) :
    ∀ (xs : List ℕ) (carry : ℕ),
      (∀ a ∈ xs, a ≤ r * (B - 1) ^ 2) → carry ≤ r * B →
      (carryNormalize B xs carry).2 ≤ r * B := by
  intro xs
  induction xs with
  | nil => intro carry hcoeff hcarry; simpa [carryNormalize] using hcarry
  | cons a xs ih =>
    intro carry hcoeff hcarry
    simp only [carryNormalize]
    apply ih
    · intro x hx
      exact hcoeff x (by simp [hx])
    · apply baseCarry_step_bounded hB (hcoeff a (by simp)) hcarry

theorem carryNormalize_digits_lt (B : ℕ) (hB : 0 < B) :
    ∀ (xs : List ℕ) (carry : ℕ),
      ∀ d ∈ (carryNormalize B xs carry).1, d < B := by
  intro xs
  induction xs with
  | nil => intro carry d hd; simp [carryNormalize] at hd
  | cons a xs ih =>
    intro carry d hd
    simp only [carryNormalize, List.mem_cons] at hd
    rcases hd with h | h
    · rw [h]
      exact Nat.mod_lt _ hB
    · exact ih _ _ h

theorem carryNormalize_value (B : ℕ) :
    ∀ (xs : List ℕ) (carry : ℕ),
      littleEndianValue B xs + carry =
        littleEndianValue B (carryNormalize B xs carry).1 +
          (carryNormalize B xs carry).2 * B ^ xs.length := by
  intro xs
  induction xs with
  | nil => intro carry; simp [carryNormalize, littleEndianValue]
  | cons a xs ih =>
    intro carry
    change a + B * littleEndianValue B xs + carry =
      littleEndianValue B ((a + carry) % B ::
        (carryNormalize B xs ((a + carry) / B)).1) +
        (carryNormalize B xs ((a + carry) / B)).2 * B ^ (xs.length + 1)
    simp only [littleEndianValue]
    have htail := ih ((a + carry) / B)
    have hdiv : (a + carry) % B + B * ((a + carry) / B) = a + carry :=
      Nat.mod_add_div _ _
    calc
      a + B * littleEndianValue B xs + carry =
          a + carry + B * littleEndianValue B xs := by omega
      _ = (a + carry) % B + B * ((a + carry) / B) +
          B * littleEndianValue B xs := by rw [hdiv]
      _ = (a + carry) % B + B *
          (littleEndianValue B xs + (a + carry) / B) := by ring
      _ = (a + carry) % B + B *
          (littleEndianValue B (carryNormalize B xs ((a + carry) / B)).1 +
            (carryNormalize B xs ((a + carry) / B)).2 * B ^ xs.length) := by rw [htail]
      _ = (a + carry) % B +
          B * littleEndianValue B (carryNormalize B xs ((a + carry) / B)).1 +
            (carryNormalize B xs ((a + carry) / B)).2 * B ^ (xs.length + 1) := by
          rw [Nat.pow_succ]
          ring

/-- The finite natural-coefficient stream extracted from the product of two
little-endian digit polynomials. -/
noncomputable def digitProductCoeffStream (digitsA digitsB : List ℕ) (length : ℕ) : List ℕ :=
  (List.range length).map fun i =>
    Int.toNat ((digitPolynomial digitsA * digitPolynomial digitsB).coeff i)

/-- Little-endian evaluation of concatenated lists is evaluation of the first
list plus its length's power of the base times the second list's value. -/
theorem littleEndianValue_append (B : ℕ) (xs ys : List ℕ) :
    littleEndianValue B (xs ++ ys) = littleEndianValue B xs +
      B ^ xs.length * littleEndianValue B ys := by
  induction xs with
  | nil => simp [littleEndianValue]
  | cons a xs ih =>
    simp only [List.cons_append, littleEndianValue, List.length_cons, pow_succ]
    rw [ih]
    ring

/-- A list of base-`B` digits represents a value strictly below the power
corresponding to its length. -/
theorem littleEndianValue_lt_pow (B : ℕ) (hB : 1 < B) : ∀ xs : List ℕ,
    (∀ a ∈ xs, a < B) → littleEndianValue B xs < B ^ xs.length := by
  intro xs
  induction xs with
  | nil => intro h; simp [littleEndianValue]
  | cons a xs ih =>
    intro h
    have ha : a < B := h a (by simp)
    have htail := ih (fun d hd => h d (by simp [hd]))
    have hB0 : 1 ≤ B := by omega
    have hpow : 1 ≤ B ^ xs.length := Nat.one_le_pow _ _ (by omega)
    have hmul : B * (B ^ xs.length - 1) = B * B ^ xs.length - B := by
      rw [Nat.mul_sub_left_distrib]
      simp
    rw [List.length_cons, Nat.pow_succ]
    change a + B * littleEndianValue B xs < _
    have hs : a + B * littleEndianValue B xs < B * B ^ xs.length := by
      calc
        a + B * littleEndianValue B xs ≤ (B - 1) + B * (B ^ xs.length - 1) := by
          apply Nat.add_le_add
          · omega
          · exact Nat.mul_le_mul_left B (by omega)
        _ < B * B ^ xs.length := by
          rw [hmul]
          have hBP : B ≤ B * B ^ xs.length := by
            simpa using Nat.mul_le_mul_left B hpow
          omega
    simpa [Nat.mul_comm] using hs

/-- Reading a list of coefficients in increasing positions as little-endian
base digits computes the corresponding finite power sum. This turns the
coefficient-list interface into the usual polynomial evaluation interface. -/
theorem littleEndianValue_range (B : ℕ) (f : ℕ → ℕ) :
    ∀ n, littleEndianValue B ((List.range n).map f) =
      ∑ i ∈ Finset.range n, f i * B ^ i := by
  intro n
  induction n with
  | zero => simp [littleEndianValue]
  | succ n ih =>
    rw [List.range_succ, List.map_append, littleEndianValue_append, ih]
    simp only [List.map_singleton, List.length_map, List.length_range]
    simp only [littleEndianValue]
    rw [Finset.sum_range_succ]
    ac_rfl

/-- The natural coefficient stream of a polynomial, if long enough to include
its degree, represents exactly its evaluation at the base. -/
theorem coefficientStream_eval {p : Polynomial ℤ} {B length : ℕ}
    (hdegree : p.natDegree < length) (hcoeff : ∀ i, 0 ≤ p.coeff i) :
    (littleEndianValue B ((List.range length).map fun i => Int.toNat (p.coeff i)) : ℤ) =
      p.eval (B : ℤ) := by
  rw [littleEndianValue_range, Polynomial.eval_eq_sum_range' hdegree]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rw [Int.toNat_of_nonneg (hcoeff i)]

theorem digitProductCoeffStream_eval {digitsA digitsB : List ℕ} {B length : ℕ}
    (hdegree : (digitPolynomial digitsA * digitPolynomial digitsB).natDegree < length) :
    (littleEndianValue B (digitProductCoeffStream digitsA digitsB length) : ℤ) =
      (littleEndianValue B digitsA : ℤ) * (littleEndianValue B digitsB : ℤ) := by
  let p := digitPolynomial digitsA * digitPolynomial digitsB
  have hcoeff : ∀ i, 0 ≤ p.coeff i := by
    intro i
    dsimp [p]
    rw [Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro ij hij
    apply mul_nonneg
    · rw [digitPolynomial_coeff]
      split <;> positivity
    · rw [digitPolynomial_coeff]
      split <;> positivity
  change (littleEndianValue B
    ((List.range length).map fun i => Int.toNat (p.coeff i)) : ℤ) = _
  rw [coefficientStream_eval hdegree hcoeff]
  rw [Polynomial.eval_mul, digitPolynomial_eval, digitPolynomial_eval]

/-- For any coefficient-stream length that covers the product degree, the
normalized output together with its overflow carry represents the exact product. -/
theorem digitProductCoeffStream_carry_value_of_degree
    (digitsA digitsB : List ℕ) (B length : ℕ)
    (hdegree : (digitPolynomial digitsA * digitPolynomial digitsB).natDegree < length) :
    (littleEndianValue B
      (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).1 : ℤ) +
      ((carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 : ℤ) *
        (B : ℤ) ^ length =
      (littleEndianValue B digitsA : ℤ) * (littleEndianValue B digitsB : ℤ) := by
  have hcarry := carryNormalize_value B
    (digitProductCoeffStream digitsA digitsB length) 0
  have hcarry' :
      (littleEndianValue B
        (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).1 : ℤ) +
        ((carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 : ℤ) *
          (B : ℤ) ^ length =
        (littleEndianValue B
          (digitProductCoeffStream digitsA digitsB length) : ℤ) := by
    have h := hcarry.symm
    simp only [Nat.add_zero, digitProductCoeffStream, List.length_map,
      List.length_range] at h
    exact_mod_cast h
  rw [hcarry']
  exact digitProductCoeffStream_eval hdegree

/-- The abstract carry pass on the complete finite product-coefficient stream
returns digits plus its bounded overflow carry, and this combined value is the
exact product of the two represented input integers. -/
theorem digitProductCoeffStream_carry_value (digitsA digitsB : List ℕ) (B : ℕ) :
    let length := digitsA.length + digitsB.length + 1
    let result := carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0
    (littleEndianValue B result.1 : ℤ) + (result.2 : ℤ) * (B : ℤ) ^ length =
      (littleEndianValue B digitsA : ℤ) * (littleEndianValue B digitsB : ℤ) := by
  dsimp
  let p := digitPolynomial digitsA * digitPolynomial digitsB
  have hdegA : (digitPolynomial digitsA).natDegree < digitsA.length + 1 :=
    digitPolynomial_natDegree_lt digitsA (by omega) (by omega)
  have hdegB : (digitPolynomial digitsB).natDegree < digitsB.length + 1 :=
    digitPolynomial_natDegree_lt digitsB (by omega) (by omega)
  have hdegree : p.natDegree < digitsA.length + digitsB.length + 1 := by
    have hmul := Polynomial.natDegree_mul_le
      (p := digitPolynomial digitsA) (q := digitPolynomial digitsB)
    dsimp [p] at hmul ⊢
    omega
  have hcarry := carryNormalize_value B
    (digitProductCoeffStream digitsA digitsB
      (digitsA.length + digitsB.length + 1)) 0
  have hcarry' :
      (littleEndianValue B
        (carryNormalize B (digitProductCoeffStream digitsA digitsB
          (digitsA.length + digitsB.length + 1)) 0).1 : ℤ) +
        ((carryNormalize B (digitProductCoeffStream digitsA digitsB
          (digitsA.length + digitsB.length + 1)) 0).2 : ℤ) *
          (B : ℤ) ^ (digitsA.length + digitsB.length + 1) =
        (littleEndianValue B
          (digitProductCoeffStream digitsA digitsB
            (digitsA.length + digitsB.length + 1)) : ℤ) := by
    have h := hcarry.symm
    simp only [Nat.add_zero, digitProductCoeffStream, List.length_map,
      List.length_range] at h
    exact_mod_cast h
  rw [hcarry']
  exact digitProductCoeffStream_eval hdegree

/-- With one extra zero-coefficient slot past the maximal product degree,
the final overflow of the abstract carry pass is zero. Thus the normalized
list itself (not just list plus carry) is the product in base `B`. -/
theorem digitProductCoeffStream_finalCarry_zero (digitsA digitsB : List ℕ)
    {B : ℕ} (hB : 1 < B)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    (carryNormalize B
      (digitProductCoeffStream digitsA digitsB
        (digitsA.length + digitsB.length + 1)) 0).2 = 0 := by
  let length := digitsA.length + digitsB.length + 1
  have hdegree : (digitPolynomial digitsA * digitPolynomial digitsB).natDegree < length := by
    have hAdeg : (digitPolynomial digitsA).natDegree < digitsA.length + 1 :=
      digitPolynomial_natDegree_lt digitsA (by omega) (by omega)
    have hBdeg : (digitPolynomial digitsB).natDegree < digitsB.length + 1 :=
      digitPolynomial_natDegree_lt digitsB (by omega) (by omega)
    have hmul := Polynomial.natDegree_mul_le
      (p := digitPolynomial digitsA) (q := digitPolynomial digitsB)
    dsimp [length]
    omega
  have hstream :
      littleEndianValue B (digitProductCoeffStream digitsA digitsB length) =
        littleEndianValue B digitsA * littleEndianValue B digitsB := by
    exact_mod_cast digitProductCoeffStream_eval hdegree
  have hAvalue := littleEndianValue_lt_pow B hB digitsA hA
  have hBvalue := littleEndianValue_lt_pow B hB digitsB hDigitsB
  have hProduct :
      littleEndianValue B digitsA * littleEndianValue B digitsB <
        B ^ (digitsA.length + digitsB.length) := by
    have hPowA : 1 ≤ B ^ digitsA.length := Nat.one_le_pow _ _ (by omega)
    have hPowB : 1 ≤ B ^ digitsB.length := Nat.one_le_pow _ _ (by omega)
    have hA' : littleEndianValue B digitsA ≤ B ^ digitsA.length - 1 := by omega
    have hB' : littleEndianValue B digitsB ≤ B ^ digitsB.length - 1 := by omega
    calc
      littleEndianValue B digitsA * littleEndianValue B digitsB ≤
          (B ^ digitsA.length - 1) * (B ^ digitsB.length - 1) :=
        Nat.mul_le_mul hA' hB'
      _ < B ^ digitsA.length * B ^ digitsB.length := by
        calc
          (B ^ digitsA.length - 1) * (B ^ digitsB.length - 1) ≤
              (B ^ digitsA.length - 1) * B ^ digitsB.length :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ < B ^ digitsA.length * B ^ digitsB.length :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.sub_lt hPowA (by decide)) (Nat.pow_pos (by omega))
      _ = B ^ (digitsA.length + digitsB.length) := by rw [← pow_add]
  have hlengthPow : B ^ (digitsA.length + digitsB.length) ≤ B ^ length := by
    dsimp [length]
    rw [Nat.pow_succ]
    simpa using Nat.mul_le_mul_left
      (B ^ (digitsA.length + digitsB.length)) (show 1 ≤ B by omega)
  have hProduct' : littleEndianValue B digitsA * littleEndianValue B digitsB < B ^ length :=
    lt_of_lt_of_le hProduct hlengthPow
  have hnorm := carryNormalize_value B
    (digitProductCoeffStream digitsA digitsB length) 0
  have hstreamLength :
      (digitProductCoeffStream digitsA digitsB length).length = length := by
    simp [digitProductCoeffStream]
  simp only [Nat.add_zero] at hnorm
  rw [hstream] at hnorm
  rw [hstreamLength] at hnorm
  by_contra hne
  have hcarryPos : 1 ≤
      (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 :=
    Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hne)
  have hpowerLe : B ^ length ≤
      (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 * B ^ length :=
    by simpa using Nat.mul_le_mul_right (B ^ length) hcarryPos
  omega

/-- For two nonempty digit vectors, the product polynomial has degree below
the sum of their lengths. Therefore no extra output slot is needed: processing
exactly `lengthA + lengthB` coefficients leaves no overflow. -/
theorem digitProductCoeffStream_finalCarry_zero_exactLength
    (digitsA digitsB : List ℕ) {B : ℕ} (hB : 1 < B)
    (hneA : 0 < digitsA.length) (hneB : 0 < digitsB.length)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    (carryNormalize B
      (digitProductCoeffStream digitsA digitsB
        (digitsA.length + digitsB.length)) 0).2 = 0 := by
  let length := digitsA.length + digitsB.length
  have hdegree : (digitPolynomial digitsA * digitPolynomial digitsB).natDegree < length := by
    have hAdeg : (digitPolynomial digitsA).natDegree < digitsA.length :=
      digitPolynomial_natDegree_lt digitsA hneA (by omega)
    have hBdeg : (digitPolynomial digitsB).natDegree < digitsB.length :=
      digitPolynomial_natDegree_lt digitsB hneB (by omega)
    have hmul := Polynomial.natDegree_mul_le
      (p := digitPolynomial digitsA) (q := digitPolynomial digitsB)
    dsimp [length]
    omega
  have hstream :
      littleEndianValue B (digitProductCoeffStream digitsA digitsB length) =
        littleEndianValue B digitsA * littleEndianValue B digitsB := by
    exact_mod_cast digitProductCoeffStream_eval hdegree
  have hProduct : littleEndianValue B digitsA * littleEndianValue B digitsB <
      B ^ length := by
    have hAvalue := littleEndianValue_lt_pow B hB digitsA hA
    have hBvalue := littleEndianValue_lt_pow B hB digitsB hDigitsB
    have hPowA : 1 ≤ B ^ digitsA.length := Nat.one_le_pow _ _ (by omega)
    have hPowB : 1 ≤ B ^ digitsB.length := Nat.one_le_pow _ _ (by omega)
    have hA' : littleEndianValue B digitsA ≤ B ^ digitsA.length - 1 := by omega
    have hB' : littleEndianValue B digitsB ≤ B ^ digitsB.length - 1 := by omega
    calc
      littleEndianValue B digitsA * littleEndianValue B digitsB ≤
          (B ^ digitsA.length - 1) * (B ^ digitsB.length - 1) :=
        Nat.mul_le_mul hA' hB'
      _ < B ^ digitsA.length * B ^ digitsB.length := by
        calc
          (B ^ digitsA.length - 1) * (B ^ digitsB.length - 1) ≤
              (B ^ digitsA.length - 1) * B ^ digitsB.length :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ < B ^ digitsA.length * B ^ digitsB.length :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.sub_lt hPowA (by decide)) (Nat.pow_pos (by omega))
      _ = B ^ length := by rw [← pow_add]
  have hnorm := carryNormalize_value B
    (digitProductCoeffStream digitsA digitsB length) 0
  have hstreamLength :
      (digitProductCoeffStream digitsA digitsB length).length = length := by
    simp [digitProductCoeffStream]
  simp only [Nat.add_zero] at hnorm
  rw [hstream, hstreamLength] at hnorm
  by_contra hne
  have hcarryPos : 1 ≤
      (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 :=
    Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hne)
  have hpowerLe : B ^ length ≤
      (carryNormalize B (digitProductCoeffStream digitsA digitsB length) 0).2 * B ^ length :=
    by simpa using Nat.mul_le_mul_right (B ^ length) hcarryPos
  omega

/-- With nonempty inputs, normalizing exactly the natural product width gives
valid base-`B` digits, no final carry, and the exact input product. -/
theorem digitProductCoeffStream_exactWidth_correct (digitsA digitsB : List ℕ)
    {B : ℕ} (hB : 1 < B)
    (hneA : 0 < digitsA.length) (hneB : 0 < digitsB.length)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    let result := carryNormalize B
      (digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length)) 0
    (∀ d ∈ result.1, d < B) ∧ result.2 = 0 ∧
      littleEndianValue B result.1 =
        littleEndianValue B digitsA * littleEndianValue B digitsB := by
  dsimp
  have hfinal := digitProductCoeffStream_finalCarry_zero_exactLength
    digitsA digitsB hB hneA hneB hA hDigitsB
  have hdigits : ∀ d ∈
      (carryNormalize B
        (digitProductCoeffStream digitsA digitsB
          (digitsA.length + digitsB.length)) 0).1, d < B :=
    fun d hd => carryNormalize_digits_lt B (by omega) _ 0 d hd
  have hdegree :
      (digitPolynomial digitsA * digitPolynomial digitsB).natDegree <
        digitsA.length + digitsB.length := by
    have hAdeg : (digitPolynomial digitsA).natDegree < digitsA.length :=
      digitPolynomial_natDegree_lt digitsA hneA (by omega)
    have hBdeg : (digitPolynomial digitsB).natDegree < digitsB.length :=
      digitPolynomial_natDegree_lt digitsB hneB (by omega)
    have hmul := Polynomial.natDegree_mul_le
      (p := digitPolynomial digitsA) (q := digitPolynomial digitsB)
    omega
  have hvalue := digitProductCoeffStream_carry_value_of_degree
    digitsA digitsB B (digitsA.length + digitsB.length) hdegree
  rw [hfinal] at hvalue
  norm_num at hvalue
  exact ⟨hdigits, hfinal, by exact_mod_cast hvalue⟩

/-- Exact-width multiplication also covers zero operands represented by empty
lists. The nonempty case uses the degree argument above; if either input is
empty, the finite product coefficient stream consists only of zeroes. -/
theorem digitProductCoeffStream_exactWidth_correct_all (digitsA digitsB : List ℕ)
    {B : ℕ} (hB : 1 < B)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    let result := carryNormalize B
      (digitProductCoeffStream digitsA digitsB (digitsA.length + digitsB.length)) 0
    (∀ d ∈ result.1, d < B) ∧ result.2 = 0 ∧
      littleEndianValue B result.1 =
        littleEndianValue B digitsA * littleEndianValue B digitsB := by
  cases digitsA with
  | nil =>
      let length := digitsB.length
      have hstream : digitProductCoeffStream [] digitsB length =
          List.replicate length 0 := by
        simp [digitProductCoeffStream, digitPolynomial]
      dsimp [length]
      simp only [Nat.zero_add]
      dsimp [length] at hstream
      rw [hstream, carryNormalize_zeroes]
      refine ⟨?_, rfl, ?_⟩
      · intro d hd
        have hmem : ¬ digitsB = [] ∧ d = 0 := by simpa using hd
        have hdzero : d = 0 := hmem.2
        subst d
        omega
      · simp [littleEndianValue_zeroes, littleEndianValue]
  | cons a as =>
      cases digitsB with
      | nil =>
          let length := (a :: as).length
          have hstream : digitProductCoeffStream (a :: as) [] length =
              List.replicate length 0 := by
            simp [digitProductCoeffStream, digitPolynomial]
          dsimp [length] at hstream ⊢
          rw [hstream, carryNormalize_zeroes]
          refine ⟨?_, rfl, ?_⟩
          · intro d hd
            have hmem : ¬ (a :: as) = [] ∧ d = 0 := by simpa using hd
            have hdzero : d = 0 := hmem.2
            subst d
            omega
          · simp [littleEndianValue_zeroes, littleEndianValue]
      | cons b bs =>
          have hneA : 0 < (a :: as).length := by simp
          have hneB : 0 < (b :: bs).length := by simp
          simpa using digitProductCoeffStream_exactWidth_correct
            (a :: as) (b :: bs) hB hneA hneB hA hDigitsB

/-- Under the base-digit and output-length conditions of
`digitProductCoeffStream_finalCarry_zero`, the normalized digits themselves
represent the exact natural-number product (without an overflow component). -/
theorem digitProductCoeffStream_digits_value (digitsA digitsB : List ℕ)
    {B : ℕ} (hB : 1 < B)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    littleEndianValue B
      (carryNormalize B
        (digitProductCoeffStream digitsA digitsB
          (digitsA.length + digitsB.length + 1)) 0).1 =
      littleEndianValue B digitsA * littleEndianValue B digitsB := by
  have hfinal := digitProductCoeffStream_finalCarry_zero digitsA digitsB hB hA hDigitsB
  have hvalue := digitProductCoeffStream_carry_value digitsA digitsB B
  dsimp at hvalue
  rw [hfinal] at hvalue
  norm_num at hvalue
  exact_mod_cast hvalue

/-- Full abstract output specification for coefficient extraction and carry
normalization: the output digits are valid base-`B` digits and their represented
value is exactly the product of the represented inputs. -/
theorem digitProductCoeffStream_normalized_correct (digitsA digitsB : List ℕ)
    {B : ℕ} (hB : 1 < B)
    (hA : ∀ d ∈ digitsA, d < B) (hDigitsB : ∀ d ∈ digitsB, d < B) :
    (∀ d ∈ (carryNormalize B
      (digitProductCoeffStream digitsA digitsB
        (digitsA.length + digitsB.length + 1)) 0).1, d < B) ∧
      littleEndianValue B
        (carryNormalize B
          (digitProductCoeffStream digitsA digitsB
            (digitsA.length + digitsB.length + 1)) 0).1 =
        littleEndianValue B digitsA * littleEndianValue B digitsB := by
  constructor
  · intro d hd
    exact carryNormalize_digits_lt B (by omega) _ 0 d hd
  · exact digitProductCoeffStream_digits_value digitsA digitsB hB hA hDigitsB

theorem digitProductCoeffStream_carry_le {digitsA digitsB : List ℕ} {u r length : ℕ}
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u) (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    (carryNormalize (2 ^ u) (digitProductCoeffStream digitsA digitsB length) 0).2 ≤
      r * 2 ^ u := by
  apply carryNormalize_final_le (2 ^ u) r
  · exact Nat.one_le_pow u 2 (by decide : 0 < 2)
  · intro coefficient hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
    exact digitPolynomial_mul_coeff_nat_bound hr hlenA hA hB
  · omega

/-- The finite polynomial-product stream followed by the abstract carry pass
has both the correct integer value and the same `r * 2^u` final-carry bound
as the coefficient estimate. -/
theorem digitProductCoeffStream_carry_correct {digitsA digitsB : List ℕ} {u r : ℕ}
    (hr : 0 < r) (hlenA : digitsA.length ≤ r)
    (hA : ∀ d ∈ digitsA, d < 2 ^ u) (hB : ∀ d ∈ digitsB, d < 2 ^ u) :
    let length := digitsA.length + digitsB.length + 1
    let result := carryNormalize (2 ^ u)
      (digitProductCoeffStream digitsA digitsB length) 0
    result.2 ≤ r * 2 ^ u ∧
      (littleEndianValue (2 ^ u) result.1 : ℤ) +
        (result.2 : ℤ) * ((2 ^ u : ℕ) : ℤ) ^ length =
        (littleEndianValue (2 ^ u) digitsA : ℤ) *
          (littleEndianValue (2 ^ u) digitsB : ℤ) := by
  dsimp
  constructor
  · exact digitProductCoeffStream_carry_le hr hlenA hA hB
  · exact digitProductCoeffStream_carry_value digitsA digitsB (2 ^ u)

end AdaptiveTape

#print axioms AdaptiveTape.prod_erase_eq_succAbove
#print axioms AdaptiveTape.lagrangeDenominator_succAbove
#print axioms AdaptiveTape.lagrangeDenominator_eq_signed_factorials
#print axioms AdaptiveTape.lagrange_factorial_denominator_dvd
#print axioms AdaptiveTape.lagrangeFactorialWeight_mul_denominator
#print axioms AdaptiveTape.lagrangeFactorialBasis_map
#print axioms AdaptiveTape.coeff_lagrangeNumerator_abs_le
#print axioms AdaptiveTape.coeff_lagrangeFactorialBasis_abs_le
#print axioms AdaptiveTape.coeff_mul_nonneg_bound
#print axioms AdaptiveTape.coeff_mul_nonneg_bound_degree
#print axioms AdaptiveTape.coeff_mul_digit_bound
#print axioms AdaptiveTape.digitPolynomial_mul_coeff_bound
#print axioms AdaptiveTape.digitPolynomial_mul_coeff_nat_bound
#print axioms AdaptiveTape.digitPolynomial_eval
#print axioms AdaptiveTape.baseCarry_step_bounded
#print axioms AdaptiveTape.carryNormalize_final_le
#print axioms AdaptiveTape.carryNormalize_digits_lt
#print axioms AdaptiveTape.carryNormalize_value
#print axioms AdaptiveTape.digitProductCoeffStream_carry_le
#print axioms AdaptiveTape.littleEndianValue_range
#print axioms AdaptiveTape.coefficientStream_eval
#print axioms AdaptiveTape.digitProductCoeffStream_eval
#print axioms AdaptiveTape.digitProductCoeffStream_carry_value_of_degree
#print axioms AdaptiveTape.digitProductCoeffStream_carry_value
#print axioms AdaptiveTape.digitProductCoeffStream_finalCarry_zero
#print axioms AdaptiveTape.digitProductCoeffStream_finalCarry_zero_exactLength
#print axioms AdaptiveTape.digitProductCoeffStream_exactWidth_correct
#print axioms AdaptiveTape.digitProductCoeffStream_exactWidth_correct_all
#print axioms AdaptiveTape.digitProductCoeffStream_digits_value
#print axioms AdaptiveTape.digitProductCoeffStream_normalized_correct
#print axioms AdaptiveTape.digitProductCoeffStream_carry_correct
#print axioms AdaptiveTape.lagrangeDenominator_intCast
#print axioms AdaptiveTape.lagrangeDenominator_ne_zero
#print axioms AdaptiveTape.lagrangeNumerator_map
#print axioms AdaptiveTape.lagrangeBasis_clearDenominatorQ
#print axioms AdaptiveTape.lagrangeBasis_clearDenominator
#print axioms AdaptiveTape.lagrangeInterpolant_mul_of_degree
#print axioms AdaptiveTape.eval_lagrangeBasis_self
#print axioms AdaptiveTape.eval_lagrangeBasis_of_ne
#print axioms AdaptiveTape.lagrangeInterpolant_eval
#print axioms AdaptiveTape.natDegree_lagrangeBasis_le
#print axioms AdaptiveTape.natDegree_lagrangeInterpolant_le
#print axioms AdaptiveTape.lagrangeInterpolant_eq_of_degree
#print axioms AdaptiveTape.polynomial_eq_of_natNode_eval_eq
#print axioms AdaptiveTape.natDegree_mul_le_twice_sub_two
#print axioms AdaptiveTape.polynomial_product_of_natNode_eval_eq
#print axioms AdaptiveTape.polynomial_product_of_natNode_eval_eq_of_degree
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
