-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Pi
import Lean.Elab.Tactic.Omega
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# Contingency tables with arbitrary margins

The feasible sets in result 200 are represented by natural-valued
matrices, without a positivity, balance, or sparsity restriction on
the margins. The finite encoding bound is proved rather than assumed.
-/

namespace ContingencyTables

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]



/-- The entry constraints for the companion paper, including structural zeros. -/
def BoundedTable (r : I → ℕ) (c : J → ℕ) (b : I → J → ℕ) :=
  {X : Table r c // ∀ i j, X.val i j ≤ b i j}

theorem totals_equal {X : I → J → ℕ} {r : I → ℕ} {c : J → ℕ}
    (h : HasMargins X r c) : ∑ i, r i = ∑ j, c j := by
  simp_rw [← h.1, ← h.2]
  exact sum_comm





noncomputable instance boundedTable_fintype (r : I → ℕ) (c : J → ℕ) (b : I → J → ℕ) :
    Fintype (BoundedTable r c b) := by
  classical
  unfold BoundedTable
  infer_instance

/-- The bound used in the exact correction's exhaustive branch. -/
theorem table_card_le (r : I → ℕ) (c : J → ℕ) :
    Fintype.card (Table r c) ≤ ((∑ i, r i) + 1) ^ (Fintype.card I * Fintype.card J) := by
  classical
  let encode : Table r c → I → J → Fin ((∑ i, r i) + 1) :=
    fun X i j => ⟨X.val i j, Nat.lt_succ_of_le (entry_le_total X.property i j)⟩
  have hinj : Function.Injective encode := by
    intro X Y h
    apply Subtype.ext
    funext i j
    exact congrArg Fin.val (congrFun (congrFun h i) j)
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm] using h

section Existence

variable [DecidableEq I] [DecidableEq J]




end Existence

end ContingencyTables

end OAI
