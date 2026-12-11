/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthSharpEvents

namespace OAI.QuantitativeVanDerWaerden

open Filter

/-- The exact sharp outer premise for the cyclic closure at `1/9`:
one short-word-avoiding coloring, with `97/200` opposite density for both
target bits on every non-affine progression of nonzero cyclic step. -/
theorem eventually_oneNinth_sharp_outer :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s, OneNinthShortAvoids s o ∧
        ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
          (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
          ∀ b : Bool, OneNinthTargetRich s o a d b := by
  filter_upwards [eventually_oneNinthOuter_row_budget, eventually_oneNinth_sharp_local_budget,
    eventually_oneNinth_sharp_outside_budget, eventually_oneNinth_mesh_third_family_incidence,
    eventually_oneNinth_third_family_scalar_margins, eventually_oneNinth_sharp_scalar_margins,
    eventually_oneNinth_sharp_denominator, eventually_oneNinth_sharp_threshold_bound,
    OneNinthPrimeScale.eventually_dimension_le_k, eventually_ge_atTop (22517998136852480000 : ℕ)]
    with k hrowBudget hlocalBudget houtBudget hthird hthirdScalar hm hcut hMk hDk hk
  intro s
  have hrow : (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1 := by
    have hn : (1010 : ℝ) ≤ (k / 2 : ℕ) := by
      exact_mod_cast (show 1010 ≤ k / 2 by omega)
    linarith
  obtain ⟨o, hs, hp, ho⟩ := exists_oneNinthSharpOuter_of_budgets s hk hrow
    (hrowBudget s) (hlocalBudget s) (houtBudget s) (hthird s) hthirdScalar.2 hm.1 hm.2
  exact ⟨o, hs, oneNinth_sharp_outer_of_tests s o (by omega) (hDk s) (hcut s) hMk hp ho⟩

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
