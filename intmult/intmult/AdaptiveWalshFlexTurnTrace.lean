/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSweepLaw

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
open private turns_append from AdaptiveWalshAstraPredictReady
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent} (o : Ops P) (c : Calls P) (src : CoreSource) (saved : P.Bank)

theorem trace_append (l r : List (Block P.k)) (s : State P) :
    trace o c src saved (l ++ r) s = trace o c src saved l s ++
      trace o c src saved r (l.foldl (step o c src saved) s) := by
  unfold trace; dsimp only; rw [turns_append,List.flatMap_append]; rfl

theorem trace_cons (b : Block P.k) (l : List (Block P.k)) (s : State P) :
    trace o c src saved (b :: l) s =
      firing c src b ((Forecast.wrap P saved (driver o c)).work b s).1 ++
      trace o c src saved l (step o c src saved s b) := by
  unfold trace; dsimp only; rw [turns,List.flatMap_cons]; rfl

theorem trace_skip (b : Block P.k) (s : State P)
    (h : Tape.visits src (scheduledFreeRoles P.k) b = []) : trace o c src saved [b] s = [] := by
  rw [trace_cons,firing,h,Parent.jobs]; rfl

def logs (l : List ℕ) (x : P.Bank) :=
  trace o c src saved (l.flatMap (pass P.k)) (Forecast.single P saved x)

theorem logs_cons (n : ℕ) (l : List ℕ) (x : P.Bank) :
    logs o c src saved (n::l) x =
      trace o c src saved (Forecast.body P.k n) (Lookup.start P saved x) ++
      logs o c src saved l (Lookup.advance P (driver o c) src saved x n) := by
  rw [logs,List.flatMap_cons,trace_append,pass_split,trace_append,trace_skip o c src saved _ _ rfl,
    List.append_nil,trace_append,trace_skip o c src saved _ _ rfl,List.nil_append,List.foldl_append,List.foldl_append]
  rfl

theorem tasks_eq : tasks o c src saved = logs o c src saved (degreeWord P.k) (Forecast.seed P saved) := by
  change trace o c src saved (plan P.k) (Route.empty P saved) = _
  rw [plan,trace_append,trace_skip o c src saved _ _ rfl,List.append_nil,
    trace_append,trace_skip o c src saved _ _ rfl,List.nil_append]
  rfl

#print axioms tasks_eq
#print axioms logs_cons
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
