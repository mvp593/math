/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The power identity for two clock advances with a central phase. -/

namespace AdaptiveTape

open Finset

private def gaussian {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * gaussian q n (k + 1) + gaussian q n k

private theorem gaussian_outside {R : Type*} [CommRing R] (q : R) (n k : ℕ)
    (hk : n < k) : gaussian q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [gaussian]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [gaussian, ih k (by omega), ih (k + 1) (by omega)]

private theorem gaussian_diagonal {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    gaussian q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussian, gaussian_outside q n (n + 1) (by omega), ih]

private theorem gaussian_ratio {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (k + 1)) * gaussian q n (k + 1) =
      (1 - q ^ (n - k)) * gaussian q n k := by
  induction n generalizing k with
  | zero => simp [gaussian]
  | succ n ih =>
    by_cases h : k ≤ n
    · have hp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
        rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
      calc
        _ = q ^ (k + 1) * ((1 - q ^ (k + 1)) * gaussian q n (k + 1)) +
              (1 - q ^ (k + 1)) * gaussian q n k := by rw [gaussian]; ring
        _ = (1 - q ^ (n + 1)) * gaussian q n k := by
          rw [ih k]
          linear_combination -gaussian q n k * hp
        _ = _ := by
          cases k with
          | zero => simp [gaussian]
          | succ k =>
            have hp' : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
              rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
            rw [gaussian, Nat.succ_sub_succ_eq_sub]
            linear_combination gaussian q n (k + 1) * hp' + ih k
    · rw [gaussian_outside q (n + 1) (k + 1) (by omega),
        show n + 1 - k = 0 by omega]
      simp

private theorem phase_pow_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {q : R} {u v : A} (phase : v * u = q • (u * v)) (k : ℕ) :
    v ^ k * u = q ^ k • (u * v ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = v * (v ^ k * u) := by rw [pow_succ' v, mul_assoc]
      _ = q ^ k • ((v * u) * v ^ k) := by rw [ih, Algebra.mul_smul_comm, ← mul_assoc]
      _ = _ := by rw [phase, Algebra.smul_mul_assoc, smul_smul, pow_succ q, pow_succ' v, mul_assoc]

private theorem gaussian_expansion {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {q : R} {u v : A} (phase : v * u = q • (u * v)) (n : ℕ) :
    (u + v) ^ n =
      ∑ i ∈ range (n + 1), gaussian q n i • (u ^ (n - i) * v ^ i) := by
  let t n i := gaussian q n i • (u ^ (n - i) * v ^ i)
  change (u + v) ^ n = ∑ i ∈ range (n + 1), t n i
  have first (n : ℕ) : t n 0 = u ^ n := by simp [t, gaussian]
  have last (n : ℕ) : t n (n + 1) = 0 := by
    simp [t, gaussian_outside q n (n + 1) (by omega)]
  have middle (n i : ℕ) (hi : i ∈ range (n + 1)) :
      t (n + 1) (i + 1) = t n (i + 1) * u + t n i * v := by
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [t, gaussian, Nat.succ_sub_succ_eq_sub, add_smul, Algebra.smul_mul_assoc]
    congr 1
    · by_cases eq : i = n
      · subst i
        simp [gaussian_outside q n (n + 1) (by omega)]
      · rw [mul_assoc, phase_pow_mul phase, Algebra.mul_smul_comm, smul_smul, mul_comm (q ^ (i + 1)),
          ← mul_assoc, ← pow_succ, show n - (i + 1) + 1 = n - i by omega]
    · rw [mul_assoc, pow_succ v i]
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [pow_succ (u + v), ih, mul_add, sum_mul, sum_mul,
      sum_range_succ' (f := t (n + 1)), first,
      sum_congr rfl (middle n), sum_add_distrib,
      sum_range_succ' (f := fun i => t n i * u), first, ← pow_succ,
      sum_range_succ (f := fun i => t n (i + 1) * u), last, zero_mul, add_zero]
    simp only [add_assoc, add_comm (u ^ (n + 1))]

/-- A full cycle eliminates mixed advances when every shorter phase
difference is a unit. The coefficient ring need only be commutative. -/
theorem add_pow_of_phase {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {q : R} {u v : A} {h : ℕ} (hp : 0 < h) (root : q ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (phase : v * u = q • (u * v)) :
    (u + v) ^ h = u ^ h + v ^ h := by
  have vanish (i : ℕ) (hi : 0 < i) (hlt : i < h) : gaussian q h i = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have he : q ^ (j + 1) * q ^ (n - j) = q ^ (n + 1) := by
      rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
    apply (primitive (j + 1) hi hlt).mul_right_inj.mp
    rw [mul_zero, gaussian]
    calc
      _ = q ^ (j + 1) * ((1 - q ^ (j + 1)) * gaussian q n (j + 1)) +
            (1 - q ^ (j + 1)) * gaussian q n j := by ring
      _ = (1 - q ^ (n + 1)) * gaussian q n j := by
        rw [gaussian_ratio q n j]
        linear_combination -gaussian q n j * he
      _ = 0 := by rw [root]; ring
  rw [gaussian_expansion phase h, sum_range_succ, gaussian_diagonal, Nat.sub_self,
    pow_zero, one_mul, one_smul]
  congr 1
  rw [sum_eq_single 0]
  · simp [gaussian]
  · intro i hi hne
    rw [vanish i (Nat.pos_of_ne_zero hne) (mem_range.mp hi), zero_smul]
  · exact fun hmem => (hmem (mem_range.mpr hp)).elim

/-- A clock grade may contain powers of the characteristic. After the
prime-to-characteristic cycle, the two remaining advances commute. -/
theorem add_pow_of_phase_char {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {p : ℕ} [ExpChar A p] {q : R} {u v : A} {h : ℕ} (e : ℕ)
    (hp : 0 < h) (root : q ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (phase : v * u = q • (u * v)) :
    (u + v) ^ (h * p ^ e) = u ^ (h * p ^ e) + v ^ (h * p ^ e) := by
  have hcomm : Commute (v ^ h) u := by
    change v ^ h * u = u * v ^ h
    rw [phase_pow_mul phase h, root, one_smul]
  simp only [pow_mul]
  rw [add_pow_of_phase hp root primitive phase]
  exact add_pow_expChar_pow_of_commute p e (hcomm.pow_right h).symm

open Polynomial in
/-- In the cyclotomic quotient every proper phase difference is a unit.
Any common irreducible factor would have a root of order both `h` and
a divisor of `i` in its own root field. -/
theorem cyclotomic_phase_unit {K : Type*} [Field K] {h i : ℕ} [NeZero (h : K)]
    (hi : 0 < i) (hlt : i < h) :
    IsUnit (1 - AdjoinRoot.root (cyclotomic h K) ^ i) := by
  let f := cyclotomic h K
  have hcoprime : IsCoprime f (1 - X ^ i) := by
    apply isCoprime_of_irreducible_dvd
    · exact fun hz => (cyclotomic.monic h K).ne_zero hz.1
    intro d hd hdf hdi
    let : Fact (Irreducible d) := ⟨hd⟩
    let z := AdjoinRoot.root d
    let ι := algebraMap K (AdjoinRoot d)
    have hcast : (h : AdjoinRoot d) ≠ 0 := by
      simpa only [map_natCast, map_zero] using ι.injective.ne (NeZero.ne (h : K))
    let : NeZero (h : AdjoinRoot d) := ⟨hcast⟩
    have eval_zero (g : K[X]) (hg : d ∣ g) : (g.map ι).eval z = 0 := by
      rw [eval_map]
      change aeval (AdjoinRoot.root d) g = 0
      exact (AdjoinRoot.aeval_eq g).trans ((AdjoinRoot.mk_eq_zero).2 hg)
    have hr : (cyclotomic h (AdjoinRoot d)).IsRoot z := by
      rw [IsRoot.def, ← map_cyclotomic h ι]
      exact eval_zero f hdf
    have hz : 1 = z ^ i := by
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, map_X,
        eval_sub, eval_pow, eval_one, eval_X, sub_eq_zero] using eval_zero _ hdi
    have hh := (isRoot_cyclotomic_iff.mp hr).dvd_of_pow_eq_one i hz.symm
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hi hh)
  obtain ⟨a, b, hab⟩ := hcoprime
  refine isUnit_iff_exists_inv'.2 ⟨AdjoinRoot.mk f b, ?_⟩
  simpa only [map_add, map_mul, map_sub, map_one, map_pow, AdjoinRoot.mk_self,
    AdjoinRoot.mk_X, mul_zero, zero_add] using congrArg (AdjoinRoot.mk f) hab

open Polynomial in
theorem cyclotomic_phase_pow {K : Type*} [Field K] (h : ℕ) :
    AdjoinRoot.root (cyclotomic h K) ^ h = 1 := by
  have hz := (AdjoinRoot.mk_eq_zero).2 (cyclotomic.dvd_X_pow_sub_one h K)
  simpa only [map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] using hz

open Polynomial in
/-- The sum clock identity in its actual coefficient ring, including when
the cycle length is divisible by the characteristic. -/
theorem cyclotomic_add_pow {K A : Type*} [Field K] [Ring A] {p h : ℕ}
    [ExpChar A p] [NeZero (h : K)] [Algebra (AdjoinRoot (cyclotomic h K)) A]
    {u v : A} (e : ℕ) (hp : 0 < h)
    (phase : v * u = AdjoinRoot.root (cyclotomic h K) • (u * v)) :
    (u + v) ^ (h * p ^ e) = u ^ (h * p ^ e) + v ^ (h * p ^ e) :=
  add_pow_of_phase_char e hp (cyclotomic_phase_pow h)
    (fun _ => cyclotomic_phase_unit) phase

/-- The coefficient used by the second clock advances by the same factor
at the wrap position as at every other position. -/
theorem cyclicPhase_succ {R : Type*} [Monoid R] {q : R} {b i : ℕ}
    (hi : i < b) (root : q ^ b = 1) :
    q ^ ((i + 1) % b) = q ^ i * q := by
  rw [← pow_succ]
  by_cases h : i + 1 = b
  · rw [h, Nat.mod_self, pow_zero, root]
  · rw [Nat.mod_eq_of_lt (show i + 1 < b by omega)]

end AdaptiveTape

#print axioms AdaptiveTape.cyclotomic_add_pow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
