/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPoolMac
import AdaptiveWalshFlexRectangleLaw

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
noncomputable section
set_option maxHeartbeats 380000
variable {P : Parent}

theorem pool_trace (c : Calls P) (src : CoreSource) (saved x y : P.Bank) (n : ℕ)
    (i : Film.Index P.k) (q : Query P.k) :
    trace (Board.ports.operations P) c src saved (common n i.val q) (base saved x y) =
      poolJobs c src x n i q := by
  rw [common,trace_cons,trace_skip _ c src saved _ _ rfl,List.append_nil]
  simp only [Forecast.wrap,driver,work,base,read_back,poolJobs,inputBank]

theorem charged_law (P : Parent) : ChargedLaw (Board.ports.operations P) := by
  intro U D ε a c src saved x n hx i q y Y _ hy fit jobs z h
  unfold jobs at h ⊢
  rw [pool_trace] at h ⊢
  have ok := clear_pool c src x n i q a hx h
  have e : z = base saved x (scattered c src x n i q y) := by
    simp only [z,common,List.foldl_cons,List.foldl_nil,prepare,Pencil.collect,scattered,chargedOne]
  rw [e]
  exact ⟨ok,rfl,scattered_ok c src x n i q a hx ok y hy fit⟩

#print axioms charged_law
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
