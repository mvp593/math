/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankSafe
import AdaptiveWalshAstraWeightedLeaf

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AstraWeighted
noncomputable section
set_option maxHeartbeats 380000
variable {t : TreeRun} {cap : ℕ → ℕ → ℝ} {n : Node}

theorem Safe.volume (h : t.Safe cap n) (g : Range cap n.k) : count (A n.k) n.s ≤ 2^(2*n.k) := by
  obtain ⟨σ,hs,_,r,d,hr,path⟩ := h.2.1
  exact (g.sizes σ hs r n.s d hr path).2.2

theorem Safe.leaf_error (h : t.Safe cap n) (g : Range cap n.k) (hz : n.s.level = 0)
    (hc : cap n.k 0 ≤ (2:ℝ)^(16*n.k)) (hb : Budget n.k 2 3 0) (y : ℕ → ℂ)
    (hy : ∀ i : Fin (count (A n.k) n.s), y i.val = value n.k (n.x i))
    (i : Fin (count (A n.k) n.s)) :
    ‖value n.k (n.y i) - FlatWalshNode.idealRow (A n.k) n.s y i.val‖ ≤ eps n.k := by
  have vol := h.volume g
  have size : ‖recordArray n.x‖ ≤ (2:ℝ)^(17*n.k) := by
    refine (norm_le_sqrt _ (by positivity : (0:ℝ) ≤ 2^(16*n.k)) ?_).trans ?_
    · intro j
      have e := h.2.2 j
      rw [hz] at e
      exact e.trans hc
    · refine (mul_le_mul_of_nonneg_right (sqrt_le vol) (by positivity)).trans_eq ?_
      rw [← pow_add,show n.k + 16*n.k = 17*n.k by omega]
  have err := (certified_output (leaf_certified (A n.k) n.k n.s hz) hb vol n.x size).2.1
  rw [leaf_finish] at err
  rw [t.rule.leaf h.1 hz,← leaf_action (A n.k) n.k n.s hz (recordArray n.x) y hy i]
  exact (PiLp.norm_apply_le (recordArray (VisitBase.finished (VisitStrideIndex.stridedEquiv (A n.k) n.s hz) n.x)
    - op (leaf (A n.k) n.k n.s hz) (recordArray n.x)) i).trans err

#print axioms Safe.leaf_error
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
