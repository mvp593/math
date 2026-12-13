/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-! A finite maximum for tape budgets with multiple legal schedules at each width. -/

namespace AdaptiveTape

/-- A budget uniform over all legal selector counts at a given width. -/
noncomputable def widthBudget (k : ℕ → ℕ) (cost : (n : ℕ) → Fin (k n + 1) → ℕ)
    (n : ℕ) : ℕ :=
  Finset.univ.sup (cost n)

theorem le_widthBudget (k : ℕ → ℕ) (cost : (n : ℕ) → Fin (k n + 1) → ℕ)
    (n : ℕ) (s : Fin (k n + 1)) : cost n s ≤ widthBudget k cost n :=
  Finset.le_sup (f := cost n) (Finset.mem_univ s)

/-- If every choice of selectors yields an eventual bound (possibly with its own
constant), then so does the width budget. Choose a maximizing selector at each
width, rather than attempting to take a maximum over eventual cutoffs. -/
theorem widthBudget_property (k : ℕ → ℕ) (cost : (n : ℕ) → Fin (k n + 1) → ℕ)
    (P : (ℕ → ℕ) → Prop)
    (h : ∀ s : (n : ℕ) → Fin (k n + 1), P (fun n => cost n (s n))) :
    P (widthBudget k cost) := by
  classical
  have argmax (n : ℕ) : ∃ s : Fin (k n + 1), widthBudget k cost n = cost n s := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ
      (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (k n + 1))).Nonempty) (cost n)
    exact ⟨s, hs⟩
  choose s hs using argmax
  rw [show widthBudget k cost = fun n => cost n (s n) from funext hs]
  exact h s

#print axioms le_widthBudget
#print axioms widthBudget_property

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
