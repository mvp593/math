/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankEval
import AdaptiveWalshStrokeJobsCore
import AdaptiveWalshStrokeTailPath

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict AstraPredict.Pencil Route Tape
noncomputable section
set_option maxHeartbeats 380000
variable {p : Parent}

theorem reached_image (c : Calls p) (src : CoreSource) (x : p.Bank) :
    image p (Film.script c x) src x = Lookup.evaluate p (driver (Film.ops p) c) src x := by
  rw [Film.eval_actual,Pencil.predict]
  let l := scheduledDescending (walshWindowDegree p.k)
  have eq : image p (Film.script c x) src x =
      Phase.scale p (((l.flatMap (pass p.k)).foldl (Film.walk c src x)
        (Forecast.single p x (Forecast.seed p x))).1) := by
    unfold image Tape.result
    rw [Tape.plan,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons,List.foldl_nil]
    have last (s : State p) : (Film.walk c src x s (0,.finish)).1 = Phase.scale p s.1 := rfl
    exact last _
  rw [eq,Film.prefix_actual]
  simp only [Forecast.single,l]

def path (a : Casts p) (x : p.Bank) : Route.Path p :=
  let c := circuit (wired a) x
  { x := x, px := c.px x, ppx := c.ppx x, pppx := c.pppx x, z := c.z, fz := c.fz, pz := c.pz
    first := Film.script a.input x
    second := Film.script a.px (c.px x)
    third := Film.script a.ppx (c.ppx x)
    fourth := Film.script a.z c.z
    middle := c.middle
    order := c.order
    e1 := reached_image a.input .input x
    e2 := reached_image a.px .px _
    e3 := reached_image a.ppx .ppx _
    e4 := reached_image a.z .z _ }

theorem path_jobs (a : Casts p) (x : p.Bank) :
    (path a x).ordered = (circuit (wired a) x).ordered x := rfl

theorem path_output (a : Casts p) (x : p.Bank) :
    (path a x).corrected = core (circuit (wired a) x) x := rfl

#print axioms reached_image
#print axioms path_jobs
#print axioms path_output
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
