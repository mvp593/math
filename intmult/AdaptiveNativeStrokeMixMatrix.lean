/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialMatrix

namespace AdaptiveTape.StrokeMinor.LinearRows
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
open NativeSite.AstraMint.StrokeStageOps
noncomputable section
set_option maxHeartbeats 540000
variable {L B Q H : Type} [DecidableEq L] [DecidableEq B] [DecidableEq Q]
  [Fintype L] [Fintype B] [Fintype Q] [Fintype H] {p : ℕ} [Fact p.Prime]
  (r : B → Rectangle L) (I : H → L) (M : Matrix H H (ZMod p))

def mixFactor : ((L ⊕ Q × B) ⊕ Q × H) → ((L ⊕ Q × B) ⊕ Q × RankTerm r true I) → ZMod p
  | .inl d, .inl a => indicator p d a
  | .inr (j,i), .inr (q,t) => if j = q then M i t.1 else 0
  | _, _ => 0

/-- Each retained row is a singleton. The remaining coefficients depend only
on the query and selected matrix row/column, not the incident rectangle. -/
theorem mixMatrix {n : ℕ} (x : ((L ⊕ Q × B) ⊕ Q × RankTerm r true I) → Fin n → ZMod p)
    (d : (L ⊕ Q × B) ⊕ Q × H) (k : Fin n) :
    mixTable r I M x d k = ∑ a, mixFactor r I M d a * x a k := by
  rw [mixTable_eval,Fintype.sum_sum_type]
  rcases d with u | ⟨j,i⟩
  · simp [mixTable,mixFactor,indicator,ite_mul]
  · rw [Fintype.sum_prod_type]
    simp only [mixFactor,zero_mul,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single j]
    · rw [mixTable,applyRows,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro h _
      rw [Fintype.sum_option]
      simp only [ite_true,smul_eq_mul,mul_add,Finset.mul_sum]
    · intro q _ h
      simp [Ne.symm h]
    · simp

#print axioms mixMatrix
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
