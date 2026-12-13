/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictPath

/-! Execute the four predictors with the correct successive input rows.
The first creates PX for both checks and P²X. The two subsequent powers
retain the pending check-lift outputs and PX. PZ reads the *returned* Z. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter Tape
noncomputable section
set_option maxHeartbeats 1200000

variable {I : Type} {P : I → Parent} {a : (i : I) → Path (P i)}
variable {op : Cmd} {L : ℕ} (ok : ∀ i, (a i).Ordinary op L)

private def prepare (x : Row × Input) : Path.CheckInput × Input :=
  ((x.2.1,x.2.2,x.1),(x.2.1,x.1))

private theorem resume_light (P : I → Parent) (a : (i : I) → Path (P i)) :
    Light P (fun i => (a i).resume) :=
  ((row_light P (fun i => (a i).z)).pair (row_light P (fun i => (a i).fz))).pair
    (request_light P (fun i => (a i).px))

include ok in
theorem one : Pipe P (fun i => request (P i) (a i).x) (fun i => (a i).pending)
    (fun i => jobs (P i) (a i).first .input (a i).x) := by
  have h := request_light P (fun i => (a i).x)
  have pass := predictorTo P op L (fun i => (a i).first) .input (fun i => (a i).x)
    (fun i => (a i).px) (fun i => (ok i).one) (fun i => (a i).e1)
  have q := (pass.keep h).before (Pipe.easy h (Easy.identity.pair Easy.identity))
  have s := (row_light P (fun i => (a i).px)).pair h
  exact q.after (Pipe.easy s (show Easy prepare by unfold prepare; fun_prop))

theorem check (h : Middle P a) : Pipe P (fun i => (a i).pending) (fun i => (a i).resume)
    (fun i => (a i).middle) :=
  Pipe.keep h (request_light P (fun i => (a i).px))

include ok in
theorem two : Pipe P (fun i => (a i).resume) (fun i => (a i).twoOut)
    (fun i => jobs (P i) (a i).second .px (a i).px) := by
  have pass := predictorTo P op L (fun i => (a i).second) .px (fun i => (a i).px)
    (fun i => (a i).ppx) (fun i => (ok i).two) (fun i => (a i).e2)
  exact (pass.keep (resume_light P a)).before (Pipe.easy (resume_light P a) (Easy.snd.pair Easy.identity))

private abbrev Power := Row × Path.CheckOutput × Input
private def again (u : Power) : Input × Path.CheckOutput × Input := ((u.2.2.1,u.1),u.2)

include ok in
theorem three : Pipe P (fun i => (a i).twoOut) (fun i => (a i).threeOut)
    (fun i => jobs (P i) (a i).third .ppx (a i).ppx) := by
  have pass := predictorTo P op L (fun i => (a i).third) .ppx (fun i => (a i).ppx)
    (fun i => (a i).pppx) (fun i => (ok i).three) (fun i => (a i).e3)
  have h := (row_light P (fun i => (a i).ppx)).pair (resume_light P a)
  exact (pass.keep (resume_light P a)).before (Pipe.easy h (show Easy again by unfold again; fun_prop))

private def liftZ (u : Power) : Input × Row × Row × Row × Header.Wire :=
  ((u.2.2.1,u.2.1.1),u.1,u.2.2.2,u.2.1.2,u.2.2.1)

include ok in
theorem four : Pipe P (fun i => (a i).threeOut) (fun i => (a i).fourOut)
    (fun i => jobs (P i) (a i).fourth .z (a i).z) := by
  have pass := predictorTo P op L (fun i => (a i).fourth) .z (fun i => (a i).z)
    (fun i => (a i).pz) (fun i => (ok i).four) (fun i => (a i).e4)
  have h := (row_light P (fun i => (a i).pppx)).pair (resume_light P a)
  have s := (row_light P (fun i => (a i).pppx)).pair ((row_light P (fun i => (a i).px)).pair
    ((row_light P (fun i => (a i).fz)).pair (wire_light P)))
  exact (pass.keep s).before (Pipe.easy h (show Easy liftZ by unfold liftZ; fun_prop))

#print axioms one
#print axioms check
#print axioms two
#print axioms three
#print axioms four
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
