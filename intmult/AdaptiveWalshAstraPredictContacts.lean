/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTerminal

/-! Child closure can be checked on the actual physical mixed-script
contacts, rather than the logical ledger. This includes all reached
input and output records of each child, not just its site. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Routes
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Lookup
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def child : Event → List Node
  | .work .. => []
  | .child j _ => [j.node]

def contacts (p : Parent) (d : Driver p) (src : CoreSource) (x : p.Bank) :=
  (events p d src (Route.empty p x)).flatMap child

private theorem project_nodes (qs : List Job) (y : Tree) :
    (qs.map (fun j => Event.child j y)).flatMap child = qs.map Job.node := by
  induction qs with
  | nil => rfl
  | cons j js ih => simp only [List.map_cons,List.flatMap_cons,ih,child,List.singleton_append]

theorem transfer (p : Parent) (d : Driver p) (src : CoreSource) (x : p.Bank) :
    (contacts p d src x).Perm ((jobs p d src x).map Job.node) := by
  simp only [contacts,events,List.flatMap_assoc,jobs,reachedJobs,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro u hu
  simp only [span,List.flatMap_cons,child,List.nil_append,project_nodes]
  have h := (((same p (d.prog u.1) src u.1) (d.work u.1 u.2).1).2.map Port.node)
  simp only [List.map_map,Function.comp_def,Port.reached_node] at h
  exact h

variable {p : Parent} (c : Circuit p) (x : p.Bank)

def physical := contacts p (Forecast.wrap p x c.first) .input x ++ c.middle.map Job.node ++
  contacts p (Forecast.wrap p (c.px x) c.second) .px (c.px x) ++
  contacts p (Forecast.wrap p (c.ppx x) c.third) .ppx (c.ppx x) ++
  contacts p (Forecast.wrap p c.z c.fourth) .z c.z

theorem exact_nodes : (physical c x).Perm ((c.ordered x).map Job.node) := by
  simp only [physical,Circuit.ordered,List.map_append]
  exact ((((transfer _ _ _ _).append (List.Perm.refl _)).append (transfer _ _ _ _)).append
    (transfer _ _ _ _)).append (transfer _ _ _ _)

theorem physical_step (ok : Node → Prop) (op : Cmd) (L : ℕ) (cs : (i : Active ok) → Circuit (parent i))
    (good : ∀ i : Active ok, Good (parent i) i.val.k)
    (valid : ∀ i, Valid (cs i) i.val.x op L)
    (terminal : ∀ i, (cs i).answer i.val.x = i.val.y)
    (children : ∀ i, ∀ n ∈ physical (cs i) i.val.x, ok n)
    (mid : Pipe parent (fun i => (cs i).ask i.val.x) (fun i => (cs i).got) (fun i => (cs i).middle)) :
    ∃ N K : ℕ, ∃ cmd : Cmd, Node.FundedStep (fun n => ok n ∧ N ≤ n.k) K cmd := by
  refine Routes.step ok op L cs good valid terminal ?_ mid
  intro i j hj
  exact children i _ ((exact_nodes _ _).mem_iff.mpr (List.mem_map_of_mem hj))

#print axioms transfer
#print axioms exact_nodes
#print axioms physical_step
end
end AdaptiveTape.SharedExecution.AstraPredict.Routes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
