/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialMatrix

namespace AdaptiveTape.StrokeMinor.LinearRows
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
open NativeSite.AstraMint.StrokeStageOps
noncomputable section
set_option maxHeartbeats 610000
variable {L B Q H : Type} [DecidableEq L] [DecidableEq B] [DecidableEq Q]
  [Fintype L] [Fintype B] [Fintype Q] [Fintype H] {p : ℕ} [Fact p.Prime]
  (r : B → Rectangle L) (J : H → L)

abbrev Scattered (L Q B : Type) := (L ⊕ Q × L) ⊕ Q × B

def scatterPoint : ((L ⊕ Q × B) ⊕ Q × RankTerm r false J) → Bool × Scattered L Q B
  | .inl (.inl v) => (false,.inl (.inl v))
  | .inl (.inr z) => (true,.inr z)
  | .inr (j,⟨i,none⟩) => (false,.inl (.inr (j,J i)))
  | .inr (j,⟨_,some b⟩) => (false,.inr (j,b.val))

def signed {D : Type} [DecidableEq D] (p : ℕ) (d : D) (z : Bool × D) : ZMod p :=
  if d = z.2 then (if z.1 then -1 else 1) else 0

private theorem incidentSum (v : L) (b : B) (x : Incident r false v → ZMod p) :
    (∑ c, if b = c.val then x c else 0) = if h : v ∈ (r b).sources then x ⟨b,h⟩ else 0 := by
  split
  next h =>
    rw [Finset.sum_eq_single (⟨b,h⟩ : Incident r false v)]
    · simp
    · intro a _ ha
      exact if_neg (fun e => ha (Subtype.ext e.symm))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    rintro ⟨a,ha⟩ _
    exact if_neg (fun e : b = a => h (e.symm ▸ ha))

theorem scatterMatrix {n : ℕ} (x : ((L ⊕ Q × B) ⊕ Q × RankTerm r false J) → Fin n → ZMod p)
    (d : Scattered L Q B) (k : Fin n) :
    scatterTable r J x d k = ∑ a, signed p d (scatterPoint r J a) * x a k := by
  rw [scatterTable_eval,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁ := Q) (α₂ := RankTerm r false J)]
  rcases d with (v | ⟨j,w⟩) | ⟨j,b⟩
  · simp [scatterTable,Fintype.sum_sigma,Fintype.sum_option,scatterPoint,signed,ite_mul]
  · simp [scatterTable,Fintype.sum_sigma,Fintype.sum_option,scatterPoint,signed,ite_mul,ite_and]
  · simp [scatterTable,Fintype.sum_sigma,Fintype.sum_option,scatterPoint,signed,ite_mul,ite_and,
      incidentSum,sub_eq_add_neg,add_comm]

#print axioms scatterMatrix
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
