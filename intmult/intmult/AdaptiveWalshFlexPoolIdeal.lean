/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTermRead
import AdaptiveWalshFlexLiftRead

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Matrix
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film
open private endpoints from AdaptiveWalshChargedRectangleExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 380000
variable {P : Parent} (v : View P) (x : P.Bank) (i : Film.Index P.k) (q : Query P.k)

def pooled : Line P.k (H P.k P.s) := fun z =>
  ((Gather.destinations (rowAt i)).map fun w =>
    (Film.Port.enter P.k q.1 w).act (extract v (read x) w q.2) z).sum

def outgoing := (Film.Port.leave P.k q.1 v.w).act (spineQ (commonAxes P.k) (pooled v x i q))

theorem pooled_eq : pooled v x i q = ∑ w ∈ (chargedEndpoint (rowAt i)).toFinset,
    (Film.Port.enter P.k q.1 w).act (extract v (read x) w q.2) := by
  funext z
  rw [pooled,((Gather.perm (rowAt i)).map _).sum_eq,endpoints,Finset.sum_map_toList,Finset.sum_apply]

theorem act_sum {a h : ℕ} {J : Type} (s : Signed a) (l : Finset J) (f : J → Addr a h → ℚ) :
    s.act (∑ j ∈ l, f j) = ∑ j ∈ l, s.act (f j) := by
  funext z
  simp only [Signed.act,Finset.sum_apply]
  split <;> simp [*,Finset.sum_neg_distrib]

theorem outgoing_eq : outgoing v x i q = ∑ w ∈ (chargedEndpoint (rowAt i)).toFinset,
    Film.Port.action P.k q.1 v.w w (extract v (read x) w q.2) := by
  rw [outgoing,pooled_eq,spineQ,mulVec_sum,act_sum]
  exact Finset.sum_congr rfl fun w _ => Film.Port.common_action _ _ _ _

theorem pooled_term (z : Addr (A P.k) (H P.k P.s)) : chargedTerm x i q v v.w v.b z =
    if v.w ∈ chargedEndpoint (rowAt i) ∧ v.b = q.2 then factor i q * outgoing v x i q z else 0 := by
  rw [charged_read]
  by_cases b : v.b = q.2
  · by_cases w : v.w ∈ chargedEndpoint (rowAt i)
    · rw [ite_eq_left b.symm,ite_eq_left w,ite_eq_left ⟨w,b⟩,outgoing_eq,Finset.sum_apply,
        Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero]
      have e : Finset.univ.filter (fun u => u ∈ chargedEndpoint (rowAt i)) =
          (chargedEndpoint (rowAt i)).toFinset := by ext; simp
      rw [e,b]; rfl
    · simp [w,b]
  · simp [b,Ne.symm b]

#print axioms pooled_term
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
