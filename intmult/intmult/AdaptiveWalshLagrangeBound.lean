/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSolveRowSum
import Mathlib.Algebra.Order.Field.Basic

namespace AdaptiveTape
open private lagrangeFactor from AdaptiveHermiteSolve

/-- One stored linear factor increases the maximum coefficient magnitude by
at most `1 + B` when its denominator has magnitude at least one. -/
private theorem lagrangeFactor_bound {j : ℕ} (x y B C : ℚ) (hC : 0 ≤ C)
    (hy : |y| ≤ B) (hxy : 1 ≤ |x - y|) (a : Vector ℚ j)
    (ha : ∀ t : Fin j, |a[t.val]| ≤ C) (t : Fin j) :
    |(lagrangeFactor x y a)[t.val]| ≤ C * (1 + B) := by
  have hr : |(x-y)⁻¹| ≤ 1 := by
    rw [abs_inv, inv_le_one₀ (by linarith)]
    exact hxy
  simp only [lagrangeFactor, Vector.getElem_ofFn]
  let b := if ht : 0 < t.val then a[t.val - 1]'(by omega) else 0
  change |b * (x-y)⁻¹ - a[t.val] * y * (x-y)⁻¹| ≤ _
  have hb : |b| ≤ C := by
    dsimp [b]
    split
    · exact ha ⟨t.val - 1, by omega⟩
    · simpa using hC
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  have h1 : |b| * |(x-y)⁻¹| ≤ C := by
    simpa using mul_le_mul hb hr (abs_nonneg _) hC
  have h2 : |a[t.val]| * |y| * |(x-y)⁻¹| ≤ C * B := by
    have hB : 0 ≤ B := (abs_nonneg _).trans hy
    simpa using mul_le_mul (mul_le_mul (ha t) hy (abs_nonneg _) hC)
      hr (abs_nonneg _) (mul_nonneg hC hB)
  rw [mul_add, mul_one]
  exact add_le_add h1 h2

/-- The truncated executable coefficient fold obeys an exponential bound in
its actual number of factors. No bound on discarded coefficients is needed. -/
private theorem lagrangeFold_bound {j : ℕ} (node : Fin j → ℚ) (i : Fin j) (B : ℚ)
    (hB : 0 ≤ B) (L : List (Fin j))
    (hL : ∀ h ∈ L, |node h| ≤ B ∧ 1 ≤ |node i - node h|)
    (a : Vector ℚ j) (C : ℚ) (hC : 0 ≤ C)
    (ha : ∀ t : Fin j, |a[t.val]| ≤ C) (t : Fin j) :
    |(L.foldl (fun b h => lagrangeFactor (node i) (node h) b) a)[t.val]| ≤
      C * (1+B)^L.length := by
  induction L generalizing a C with
  | nil => simpa using ha t
  | cons h L ih =>
    have hh := hL h (by simp)
    rw [List.foldl_cons, List.length_cons, pow_succ']
    rw [← mul_assoc]
    exact ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) _ _ (by positivity)
      (lagrangeFactor_bound _ _ B C hC hh.1 hh.2 a ha)

/-- At unit-separated bounded nodes every coefficient used by the repair
solver is at most `(1+B)^j`. -/
theorem lagrangeCoefficients_abs_le {j : ℕ} (node : Fin j → ℚ) (B : ℚ)
    (hB : 0 ≤ B) (hn : ∀ i, |node i| ≤ B)
    (hsep : ∀ i h, h ≠ i → 1 ≤ |node i - node h|) (i t : Fin j) :
    |(lagrangeCoefficients node i)[t.val]| ≤ (1+B)^j := by
  let L := (List.finRange j).filter (fun h => h != i)
  have hl : L.length ≤ j := by
    simpa [L] using List.length_filter_le (fun h : Fin j => h != i) (List.finRange j)
  have hh : ∀ h ∈ L, |node h| ≤ B ∧ 1 ≤ |node i - node h| := by
    intro h hL
    exact ⟨hn h, hsep i h (by simpa [L] using (List.mem_filter.mp hL).2)⟩
  unfold lagrangeCoefficients
  refine (lagrangeFold_bound node i B hB L hh _ 1 (by norm_num) ?_ t).trans ?_
  · intro b
    simp only [Vector.getElem_ofFn]
    split <;> norm_num
  · rw [one_mul]
    exact pow_le_pow_right₀ (by linarith) hl

#print axioms lagrangeCoefficients_abs_le
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
