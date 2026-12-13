/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexKeep
import AdaptiveWalshAstraPredictLegs

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AstraPredict Tape Route
open private prepare resume_light again liftZ from AdaptiveWalshAstraPredictLegs
noncomputable section
set_option maxHeartbeats 410000
variable {I : Type} {P : I → Parent} {a : (i : I) → Path (P i)} {d : Budget}

def Pass (d : Budget) (P : I → Parent) (driver : (i : I) → Driver (P i)) (src : CoreSource)
    (x y : (i : I) → (P i).Bank) :=
  d.Pipe P (fun i => request (P i) (x i)) (fun i => (P i).words (y i))
    (fun i => jobs (P i) (driver i) src (x i))

structure Four (d : Budget) (P : I → Parent) (a : (i : I) → Path (P i)) : Prop where
  first : d.Pass P (fun i => (a i).first) .input (fun i => (a i).x) (fun i => (a i).px)
  second : d.Pass P (fun i => (a i).second) .px (fun i => (a i).px) (fun i => (a i).ppx)
  third : d.Pass P (fun i => (a i).third) .ppx (fun i => (a i).ppx) (fun i => (a i).pppx)
  fourth : d.Pass P (fun i => (a i).fourth) .z (fun i => (a i).z) (fun i => (a i).pz)

namespace Four
variable (ok : d.Four P a)
include ok

theorem one : d.Pipe P (fun i => request (P i) (a i).x) (fun i => (a i).pending)
    (fun i => jobs (P i) (a i).first .input (a i).x) := by
  have h := request_light P (fun i => (a i).x)
  have q := (Pipe.keepRight ok.first h).before (d.easy h (Easy.identity.pair Easy.identity))
  have s := (row_light P (fun i => (a i).px)).pair h
  exact q.after (d.easy s (show Easy prepare by unfold prepare; fun_prop))

theorem two : d.Pipe P (fun i => (a i).resume) (fun i => (a i).twoOut)
    (fun i => jobs (P i) (a i).second .px (a i).px) :=
  (Pipe.keepRight ok.second (resume_light P a)).before (d.easy (resume_light P a) (Easy.snd.pair Easy.identity))

theorem three : d.Pipe P (fun i => (a i).twoOut) (fun i => (a i).threeOut)
    (fun i => jobs (P i) (a i).third .ppx (a i).ppx) := by
  have h := (row_light P (fun i => (a i).ppx)).pair (resume_light P a)
  exact (Pipe.keepRight ok.third (resume_light P a)).before (d.easy h (show Easy again by unfold again; fun_prop))

theorem four : d.Pipe P (fun i => (a i).threeOut) (fun i => (a i).fourOut)
    (fun i => jobs (P i) (a i).fourth .z (a i).z) := by
  have h := (row_light P (fun i => (a i).pppx)).pair (resume_light P a)
  have s := (row_light P (fun i => (a i).pppx)).pair ((row_light P (fun i => (a i).px)).pair
    ((row_light P (fun i => (a i).fz)).pair (wire_light P)))
  exact (Pipe.keepRight ok.fourth s).before (d.easy h (show Easy liftZ by unfold liftZ; fun_prop))

#print axioms one
#print axioms two
#print axioms three
#print axioms four
end Four
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
