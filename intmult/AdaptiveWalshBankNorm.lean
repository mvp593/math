/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankAgenda
import AdaptiveWalshPacketNorm

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical FlatWalshNode
noncomputable section
set_option maxHeartbeats 300000

theorem root_norm {m k : ℕ} (vol : m ≤ 2^(2*k)) (e : EuclideanSpace ℂ (Fin m))
    (h : ∀ i, ‖e i‖ ≤ 1/(2:ℝ)^(53*k)) : ‖e‖ ≤ allowance k := by
  have size : (m:ℝ) ≤ 2^(2*k) := by exact_mod_cast vol
  apply le_of_sq_le_sq _ (by unfold allowance; positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have he := sum_norm_sq_le_of_bound e _ (by positivity : 0 ≤ 1/(2:ℝ)^(53*k)) h
  rw [Fintype.card_fin] at he
  refine he.trans ((mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans_eq ?_)
  unfold allowance
  rw [show 53*k = k + 52*k by omega,pow_add,Nat.mul_comm 2 k,pow_mul]
  field_simp

theorem Accurate.of_point {n : Node} {δ : ℝ} (vol : count (A n.k) n.s ≤ 2^(2*n.k))
    (hd : δ ≤ 1/(2:ℝ)^(53*n.k)) (h : ∀ y : ℕ → ℂ,
      (∀ i : Fin (count (A n.k) n.s), y i.val = value n.k (n.x i)) →
      ∀ i : Fin (count (A n.k) n.s), ‖value n.k (n.y i) - idealRow (A n.k) n.s y i.val‖ ≤ δ) :
    Accurate n := by
  let y := fun j => if hj : j < count (A n.k) n.s then value n.k (n.x ⟨j,hj⟩) else 0
  have eq (i : Fin (count (A n.k) n.s)) : y i.val = value n.k (n.x i) := by simp [y,i.isLt]
  have id : nodeIsometry (A n.k) n.s (recordArray n.x) = WithLp.toLp 2
      (fun i => idealRow (A n.k) n.s y i.val) := by
    rw [idealRow_isometry]; congr 1; ext1 i; exact (eq i).symm
  unfold Accurate
  rw [id]
  exact root_norm vol _ fun i => (h y eq i).trans hd

#print axioms Accurate.of_point
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
