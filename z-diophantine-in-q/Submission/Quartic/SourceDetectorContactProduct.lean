/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactConstant

/-!
# The integer product certificate for the contact-height constant

`SourceDetectorContactConstant.lean` reduces the source's numerical claim
`C₂ = 67 · 210 ^ 300 · B_*² · E(B_*) · log B_* < 2 ^ 221231` to the single
integer comparison

`67 * 210 ^ 300 * 76176 * (∏ p ∈ sourceCutoffPrimes, p * (p + 1)) < 2 ^ 221230`,

see `sourceContactConstant_lt_of_product_certificate`. This file proves the
trial-division and splitting lemmas used by `SourceDetectorContactProductCertificate`.

## How the computation is organised

The product `∏_{p ≤ 76176} p (p + 1)` is not evaluated by a single kernel
`decide` over `Finset.range 76177` (which is far too slow, and whose recursion
depth is unwieldy). Instead:

* the primes below the cutoff are described by *trial division* against the
  primes `≤ 276 = ⌊√76176⌋` (`sourceTrialPrime`), a predicate provably
  equivalent to `Nat.Prime` on the cutoff range
  (`sourceTrialPrime_iff_prime`, `mem_sourceCutoffPrimes_iff_trial`);
* the resulting product is split into `19` consecutive *blocks*
  (`sourceChunkProd`, `sourceBlocksProd`). The certificate module checks each
  block separately and combines their upper bounds.
-/

namespace Quartic

/-! ## Trial division below the cutoff -/

/-- The primes up to `276`, a cutoff above `√76176`. -/
def sourceTrialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271]

/-- Trial-division primality test: `n` has no divisor `d ∈ sourceTrialPrimes`
with `d * d ≤ n`. This is correct for `2 ≤ n ≤ 76176`. -/
def sourceTrialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && sourceTrialPrimes.all fun d => Nat.blt n (d * d) || Nat.blt 0 (n % d)

theorem sourceTrialPrime_iff (n : ℕ) :
    sourceTrialPrime n = true ↔ 2 ≤ n ∧ ∀ d ∈ sourceTrialPrimes, n < d * d ∨ 0 < n % d := by
  simp only [sourceTrialPrime, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq,
    decide_eq_true_eq]

set_option maxRecDepth 400000 in
/-- The trial-division list is exactly the list of primes below `277`. -/
theorem sourceTrialPrimes_eq : sourceTrialPrimes = (List.range 277).filter Nat.Prime := by
  decide

theorem sourceTrialPrimes_prime {d : ℕ} (hd : d ∈ sourceTrialPrimes) : Nat.Prime d := by
  rw [sourceTrialPrimes_eq] at hd
  simpa using (List.mem_filter.mp hd).2

theorem sourceTrialPrimes_complete {p : ℕ} (hp : Nat.Prime p) (h : p ≤ 276) :
    p ∈ sourceTrialPrimes := by
  rw [sourceTrialPrimes_eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hp⟩

/-- **Trial division is correct on the range of the cutoff.** -/
theorem sourceTrialPrime_iff_prime {n : ℕ} (h2 : 2 ≤ n) (hN : n ≤ 76176) :
    sourceTrialPrime n = true ↔ Nat.Prime n := by
  rw [sourceTrialPrime_iff]
  constructor
  · rintro ⟨-, hfree⟩
    by_contra hnp
    have hne1 : n ≠ 1 := by omega
    have hpos : 0 < n := by omega
    have hmin : Nat.Prime (Nat.minFac n) := Nat.minFac_prime hne1
    have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self hpos hnp
    have hle : Nat.minFac n ≤ 276 := by
      rcases Nat.lt_or_ge (Nat.minFac n) 277 with h | h
      · omega
      · exfalso
        have : 277 * 277 ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul h h
        omega
    obtain h | h := hfree (Nat.minFac n) (sourceTrialPrimes_complete hmin hle)
    · omega
    · have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
  · intro hp
    refine ⟨h2, fun d hd => ?_⟩
    rcases Nat.lt_or_ge n (d * d) with hlt | hge
    · exact Or.inl hlt
    · refine Or.inr ?_
      by_contra hcon
      have hmod : n % d = 0 := by omega
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := (sourceTrialPrimes_prime hd).two_le
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h
        nlinarith

/-- The primes below the cutoff are exactly those accepted by trial division. -/
theorem mem_sourceCutoffPrimes_iff_trial (n : ℕ) :
    n ∈ sourceCutoffPrimes ↔ n < 76177 ∧ sourceTrialPrime n = true := by
  rw [sourceCutoffPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (sourceTrialPrime_iff_prime hp.two_le (by omega)).mpr hp⟩
  · rintro ⟨hlt, h⟩
    have h2 : 2 ≤ n := (sourceTrialPrime_iff n).mp h |>.1
    exact ⟨hlt, (sourceTrialPrime_iff_prime h2 (by omega)).mp h⟩

/-! ## Rewriting the cutoff product as an `if`-product over the range

This is the step that removes `Nat.Prime` from the computation: the kernel only
ever evaluates `sourceTrialPrime`. -/

/-- A product over a filtered finset is a product of `if`-terms. -/
theorem source_prod_filter_ite (s : Finset ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (∏ n ∈ s.filter (fun n => p n = true), f n) = ∏ n ∈ s, (if p n then f n else 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert]
    by_cases hp : p a = true
    · rw [if_pos hp, Finset.prod_insert (s := s.filter fun n => p n = true) (by simp [ha]),
        Finset.prod_insert ha, if_pos hp, ih]
    · rw [if_neg hp, Finset.prod_insert ha, if_neg hp, one_mul, ih]

theorem sourceCutoffPrimes_eq_filter :
    sourceCutoffPrimes = (Finset.range 76177).filter (fun n => sourceTrialPrime n = true) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, mem_sourceCutoffPrimes_iff_trial]

theorem sourceCutoffPairProduct_eq_finset :
    (∏ p ∈ sourceCutoffPrimes, p * (p + 1)) =
      ∏ n ∈ Finset.range 76177, (if sourceTrialPrime n then n * (n + 1) else 1) := by
  rw [sourceCutoffPrimes_eq_filter, source_prod_filter_ite]

/-! ## Blocks

The product is split into consecutive blocks of `4096` candidates, and the last
block of `2449 = 76177 - 18 * 4096` candidates. -/

/-- The `if`-product over the block `[lo, lo + k)` of candidates. -/
def sourceChunkProd (lo k : ℕ) : ℕ :=
  (List.range' lo k).foldl (fun acc n => acc * (if sourceTrialPrime n then n * (n + 1) else 1)) 1

/-- The product of the first `k` full blocks of size `4096`, starting at `lo`. -/
def sourceBlocksProd (lo : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => sourceChunkProd lo 4096 * sourceBlocksProd (lo + 4096) k

theorem sourceChunkProd_eq_prod (lo k : ℕ) :
    sourceChunkProd lo k =
      ((List.range' lo k).map fun n => if sourceTrialPrime n then n * (n + 1) else 1).prod := by
  simp only [sourceChunkProd, List.prod_eq_foldl, List.foldl_map]

theorem sourceChunkProd_split (lo k m : ℕ) :
    sourceChunkProd lo (k + m) = sourceChunkProd lo k * sourceChunkProd (lo + k) m := by
  rw [sourceChunkProd_eq_prod, sourceChunkProd_eq_prod, sourceChunkProd_eq_prod,
    ← List.range'_append_1, List.map_append, List.prod_append]

theorem sourceBlocksProd_spec (lo k : ℕ) :
    sourceChunkProd lo (k * 4096) = sourceBlocksProd lo k := by
  induction k generalizing lo with
  | zero => simp [sourceBlocksProd, sourceChunkProd]
  | succ k ih =>
    have h : (k + 1) * 4096 = 4096 + k * 4096 := by ring
    rw [h, sourceChunkProd_split, ih (lo + 4096), sourceBlocksProd]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
