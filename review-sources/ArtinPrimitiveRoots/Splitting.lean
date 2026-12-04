import Mathlib
import ArtinPrimitiveRoots.Splitting.FieldBoundsOfHecke
import ArtinPrimitiveRoots.Splitting.ElementaryCountFromFieldBounds
import ArtinPrimitiveRoots.Hecke.Boundary

/-!
# A uniform bound for complete splitting (paper: Proposition `prop:splitting`)

Source: `01a-reduction.tex`, lines 50–63; proved in `07-splitting.tex` from Theorem
`thm:hecke-zero-free`. Frozen interface, consumed by `thm_main`.

The paper counts primes `p` that split completely in `K_q = ℚ(μ_q, a^{1/q})`. This interface uses
the elementary condition `q ∣ p - 1 ∧ a^{(p-1)/q} ≡ 1 (mod p)`, which by the splitting test
(`alg:splitting-test`) implies complete splitting in `K_q` (the condition already forces `p ∤ a q`),
so the statement below follows from the paper's.
-/

namespace ArtinPrimitiveRoots

/-- **Proposition `prop:splitting`**, elementary form. Fix an integer `a` with `|a| > 1` and put
`δ₀ = 10⁻⁶`. There are `C`, `q₀` and `X` such that for every real `x ≥ X` and every prime
`q ≥ q₀` with `q ≤ x`, the number of primes `p ∈ (x, 2x]` with `q ∣ p - 1` and
`a^{(p-1)/q} ≡ 1 (mod p)` is at most `C (x / (q (q - 1) log x) + x^{1-δ₀})`. -/
theorem prop_splitting_le_x (a : ℤ) (ha : 1 < |a|) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, q.Prime → q₀ ≤ q →
      (q : ℝ) ≤ x →
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ q ∣ p - 1 ∧
            (a : ZMod p) ^ ((p - 1) / q) = 1} : Set ℕ).ncard : ℝ) ≤
          C * (x / ((q : ℝ) * ((q : ℝ) - 1) * Real.log x) + x ^ (1 - (1 / 1000000 : ℝ))) := by
  rw [show (1 / 1000000 : ℝ) = HeckeBoundary.δ₀ by norm_num [HeckeBoundary.δ₀]]
  exact prop_splitting_le_x_of_field_bounds a ha HeckeBoundary.δ₀
    (by norm_num [HeckeBoundary.δ₀]) (by norm_num [HeckeBoundary.δ₀])
    (Splitting.spl_field_bounds_of_hecke_zero_free HeckeBoundary.hecke_zero_free a ha)

/-- The original narrower interface, retained for the exponent-two proof. -/
theorem prop_splitting (a : ℤ) (ha : 1 < |a|) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, q.Prime → q₀ ≤ q →
      (q : ℝ) ≤ Real.exp (Real.log x ^ (3 / 10 : ℝ)) →
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ q ∣ p - 1 ∧
            (a : ZMod p) ^ ((p - 1) / q) = 1} : Set ℕ).ncard : ℝ) ≤
          C * (x / ((q : ℝ) * ((q : ℝ) - 1) * Real.log x) + x ^ (1 - (1 / 1000000 : ℝ))) := by
  obtain ⟨C, hC, q₀, X, h⟩ := prop_splitting_le_x a ha
  refine ⟨C, hC, q₀, max X (Real.exp 1), ?_⟩
  intro x hx q hq hq₀ hqexp
  have hxlog : 1 ≤ Real.log x := by
    have he := (le_max_right X (Real.exp 1)).trans hx
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le ((le_max_right X (Real.exp 1)).trans hx)
  have hexp : Real.exp (Real.log x ^ (3 / 10 : ℝ)) ≤ x := by
    calc
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hxlog (by norm_num : (3 / 10 : ℝ) ≤ 1))
      _ = x := Real.exp_log hxpos
  exact h x ((le_max_left ..).trans hx) q hq hq₀ (hqexp.trans hexp)

end ArtinPrimitiveRoots
