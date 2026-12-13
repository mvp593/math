/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedPipe
import AdaptiveWalshInverseSolverRows

/-! Connect the four serial blocks, in order, on real reached banks.
There are exactly three nonrecursive arithmetic boundaries. The fixed
intermediate function below allows a fused local implementation: it does
not require storing full solver lists simultaneously. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open AstraPredict.Route (Pipe Light Good Runs request row_light request_light wire_light)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I : Type} {p : Parent} {k : ℕ}

abbrev Answers := List Reply × List Reply

def pick (rr : Answers) (part right : Bool) (j : Fin (sites p)) (l : Check p.k) :=
  walshInverseSolverPick right l ((decoded part rr j.val).getD ([],[]))

def encode (k : ℕ) (a b : HermiteFraction) : Record k :=
  ⟨(walshRecordAt k (walshInverseScaledFraction k a)).re,
   (walshRecordAt k (walshInverseScaledFraction k b)).re⟩

def inverseInput (p : Parent) (rr : Answers) (right : Bool) : p.Bank :=
  store p fun l j => encode p.k (pick (p := p) rr true right j l) (pick (p := p) rr false right j l)

theorem inverse_slot (rr : Answers) (a : Place p) (l : Check p.k) (right : Bool) :
    inverseInput p rr right (checkSlot a l) = encode p.k
      (pick rr true right (placeRank p a) l) (pick rr false right (placeRank p a) l) :=
  store_at _ _ _

theorem pick_solve (u v : p.Bank) (part right : Bool) (a : Place p) (l : Check p.k) :
    pick (results u v) part right (placeRank p a) l =
      walshInverseSolverPick right l (solve part (nodeSigns p a) u v a) := by
  rw [pick,results_get]; rfl

/-- Descending Horner lift at the selected physical shift; compensate
once after summation, not before the inverse axes. -/
def horner (b : Shift k) (f : Check k → Record k) : Record k :=
  (List.finRange (walshRepairChecks k)).reverse.foldl
    (fun a l => walshGrainMulAdd (encFraction (b.val:ℚ)) a (f l)) 0

def restore (k : ℕ) (x : Record k) := walshGrainMulAdd (encFraction ((2:ℚ)^(9*k))) x 0

def leg (u : p.Bank) : p.Bank := fun i =>
  let j := (physical p).symm i
  let a := (placeRank p).symm j.2
  restore p.k (horner j.1 (fun l => u (checkSlot a l)))

theorem leg_slot (u : p.Bank) (a : Place p) (b : Shift p.k) :
    leg u (slot a b) = restore p.k (horner b (fun l => u (checkSlot a l))) := by
  rw [← physical_slot]; simp only [leg,Equiv.symm_apply_apply]

structure Programs (p : Parent) where
  px : p.Programs
  x : p.Programs
  z : p.Programs
  fz : p.Programs

namespace Programs
variable (d : Programs p) (a : Route.Path p)

def u := checked d.px .checkPX a.px
def v := checked d.x .checkX a.x
def replies := results (d.u a) (d.v a)
def iz := inverseInput p (d.replies a) false
def ifz := inverseInput p (d.replies a) true
def rz := converted d.z .inverseZ (d.iz a)
def rfz := converted d.fz .inverseFZ (d.ifz a)
def forward := pairJobs d.px d.x a.px a.x
def backward := serialJobs .inverseZ .inverseFZ d.z d.fz (d.iz a) (d.ifz a)
def jobs := d.forward a ++ d.backward a

theorem order : (d.jobs a).map Job.p = (Route.checks p).map p.site := by
  simp only [jobs,forward,pairJobs,backward,serialJobs,Route.checks,List.map_append,
    Parent.jobs_visits,List.append_assoc]

/-- The equations on a reached path: not just equality of rank tags. -/
structure Matches : Prop where
  list : a.middle = d.jobs a
  left : a.z = leg (d.rz a)
  right : a.fz = leg (d.rfz a)

end Programs

variable (P : I → Parent) (a : (i : I) → Route.Path (P i)) (d : (i : I) → Programs (P i))

def readyPair (a : Route.Path p) := packTwo (formed a.px) (formed a.x)
def prepareInverse (u v : p.Bank) := packTwo (inverseInput p (results u v) false)
  (inverseInput p (results u v) true)
def lifted (u v : p.Bank) := twins (leg u) (leg v)

/-- Three precise *ordinary* tape obligations. The recursor is absent
from all three. Local work is charged only to the adjacent serial lists. -/
structure Arithmetic : Prop where
  rows : Local P (fun i => (a i).ask) (fun i => readyPair (a i)) (fun i => (d i).forward (a i))
  point : Local P (fun i => post ((d i).u (a i)) ((d i).v (a i)))
    (fun i => prepareInverse ((d i).u (a i)) ((d i).v (a i))) (fun i => (d i).forward (a i))
  shifts : Local P (fun i => post ((d i).rz (a i)) ((d i).rfz (a i)))
    (fun i => lifted ((d i).rz (a i)) ((d i).rfz (a i))) (fun i => (d i).backward (a i))

theorem middle (eqs : ∀ i, (d i).Matches (a i)) (ops : Arithmetic P a d) : Route.Middle P a := by
  have fwd := dual_pipe P .checkPX .checkX (fun i => (d i).px) (fun i => (d i).x)
    (fun i => formed (a i).px) (fun i => formed (a i).x)
  have bwd := dual_pipe P .inverseZ .inverseFZ (fun i => (d i).z) (fun i => (d i).fz)
    (fun i => (d i).iz (a i)) (fun i => (d i).ifz (a i))
  have first := ops.point.after (ops.rows.before fwd)
  have last := ops.shifts.after bwd
  have both := first.join last
  unfold Route.Middle
  simp only [Route.Path.got,fun i => (eqs i).left,fun i => (eqs i).right,fun i => (eqs i).list]
  exact both

#print axioms pick_solve
#print axioms inverse_slot
#print axioms leg_slot
#print axioms Programs.order
#print axioms middle
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
