/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingAdd
import AdaptiveWalshFlexRectangleLaw

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent}

theorem wing_trace (c : Calls P) (src : CoreSource) (saved x y : P.Bank) (n : ℕ) (f : Rect P.k) :
    trace (Board.ports.operations P) c src saved (sides n f) (base saved x y) =
      frontJobs c src x n f ++ backJobs c src x n f := by
  rw [sides,trace_cons,trace_cons,trace_skip _ c src saved _ _ rfl,List.append_nil,Pencil.source]
  simp only [Forecast.wrap,driver,work,exposed,base,read_back]
  rfl

theorem free_law (P : Parent) : FreeLaw (Board.ports.operations P) := by
  intro U D ε a c src saved x n hx f y Y _ hy fit jobs z h
  unfold jobs at h ⊢
  rw [wing_trace] at h ⊢
  have b := clear_front c src x n f a hx h.split.1
  have d := clear_back c src x n f a hx b h.split.2
  have e : z = base saved x (stored c src x n f + y) := by
    unfold z
    rw [sides,List.foldl_cons,List.foldl_cons,List.foldl_cons,List.foldl_nil,
      Pencil.source,Pencil.deliver,Pencil.commit]
    rfl
  rw [e]
  exact ⟨b.append d,rfl,committed_ok c src x n f a hx b d y hy fit⟩

#print axioms free_law
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
