/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitActionRec
import AdaptiveWalshAstraPredictCircuit

namespace AdaptiveTape.SharedExecution.VisitSplice.BranchRule
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical AstraPredict Tape
noncomputable section
set_option maxHeartbeats 380000
variable {p : Parent} {f : BranchRule}

def Served (f : BranchRule) (qs : List Job) := ∀ j ∈ qs, f.Realized j.node

theorem Served.append {qs rs : List Job} (h : Served f qs) (g : Served f rs) :
    Served f (qs ++ rs) := fun j hj => (List.mem_append.mp hj).elim (h j) (g j)

def Recursive (f : BranchRule) (d : Driver p) := ∀ b, d.prog b = f.children p

theorem Recursive.served {d : Driver p} (h : Recursive f d) (src : CoreSource) (x : p.Bank) :
    Served f (Route.jobs p (Forecast.wrap p x d) src x) := by
  intro j hj
  unfold Route.jobs reachedJobs at hj
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hj
  unfold calls at ht
  rw [show (Forecast.wrap p x d).prog t.1 = f.children p from h t.1] at ht
  exact all_children f p _ _ j ht

theorem ordered {c : Lookup.Circuit p} (x : p.Bank)
    (one : Recursive f c.first) (two : Recursive f c.second)
    (three : Recursive f c.third) (four : Recursive f c.fourth)
    (middle : Served f c.middle) : Served f (c.ordered x) :=
  ((((one.served .input x).append middle).append (two.served .px (c.px x))).append
    (three.served .ppx (c.ppx x))).append (four.served .z c.z)

#print axioms ordered
end
end AdaptiveTape.SharedExecution.VisitSplice.BranchRule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
