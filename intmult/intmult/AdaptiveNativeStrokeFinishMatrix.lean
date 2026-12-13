/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialMatrix

namespace AdaptiveTape.StrokeMinor.LinearRows
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
open NativeSite.AstraMint.StrokeStageOps
noncomputable section
variable {L B : Type} [DecidableEq L] [Fintype L] [Fintype B] {p : ℕ} [Fact p.Prime]
  (r : B → Rectangle L)

def finishTag : L ⊕ Endpoint r true → L := Sum.elim id Sigma.fst

theorem finishMatrix {n : ℕ} (x : (L ⊕ Endpoint r true) → Fin n → ZMod p) (d : L) (k : Fin n) :
    finishTable r x d k = ∑ a, indicator p d (finishTag r a) * x a k := by
  rw [finishTable_eval,finishTable,Fintype.sum_sum_type,Fintype.sum_sigma]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_eq_single d]
    · simp [finishTag,indicator]
    · intro a _ h
      simp [finishTag,indicator,Ne.symm h]
    · simp
  · rw [Finset.sum_eq_single d]
    · simp [finishTag,indicator]
    · intro a _ h
      simp [finishTag,indicator,Ne.symm h]
    · simp

#print axioms finishMatrix
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
