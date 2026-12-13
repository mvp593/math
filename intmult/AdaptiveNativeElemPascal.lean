/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

open OAI.LinearAlgebra.FiniteFourier

namespace AdaptiveTape.NativePairLoop.Path.Formula

private theorem list_range_map_sum_eq_finset_sum {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]

/-- Pascal/Vandermonde convolution for a signed integer binomial coefficient
and a natural binomial coefficient, in list-range form. -/
theorem signedBinomial_pascal_int (c i : ℕ) (s : ℤ) :
    ((List.range (i + 1)).map
      (fun j => signedBinomial (-s) (i - j) * (Nat.choose c j : ℤ))).sum
      = signedBinomial ((c : ℤ) - s) i := by
  rw [list_range_map_sum_eq_finset_sum]
  have hterm :
      (∑ j ∈ Finset.range (i + 1),
        signedBinomial (-s) (i - j) * (Nat.choose c j : ℤ))
        = ∑ j ∈ Finset.range (i + 1),
          Ring.choose (c : ℤ) j * Ring.choose (-s) (i - j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [signedBinomial_eq_choose, ← Ring.choose_natCast]
    exact mul_comm _ _
  rw [hterm,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Ring.choose (c : ℤ) a * Ring.choose (-s) b) i,
    ← Ring.add_choose_eq i (Commute.all (c : ℤ) (-s)), signedBinomial_eq_choose,
    sub_eq_add_neg]

/-- Pascal/Vandermonde convolution for two natural binomial coefficients,
in list-range form. -/
theorem nat_choose_add_list (u v i : ℕ) :
    ((List.range (i + 1)).map
      (fun j => Nat.choose u j * Nat.choose v (i - j))).sum
      = Nat.choose (u + v) i := by
  rw [list_range_map_sum_eq_finset_sum,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Nat.choose u a * Nat.choose v b) i,
    ← Nat.add_choose_eq]

#print axioms signedBinomial_pascal_int
#print axioms nat_choose_add_list

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
