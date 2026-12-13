/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictEvents
import AdaptiveWalshAstraPredictCount

/-! Exact block boundaries and ordered job bookkeeping independent of the
ordinary arithmetic chosen for them. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable (p : Parent) (d : Driver p) (src : CoreSource)

theorem jobs_length (x : State p) : (reachedJobs p d src x).length = (p.predictorVisits src).length := by
  simpa only [List.length_map] using congrArg List.length (orderedJobs p d src x)

theorem events_length (x : State p) :
    (events p d src x).length = (plan p.k).length + (p.predictorVisits src).length := by
  have h (L : List (Turn p)) : (L.flatMap (span p d src)).length =
      L.length + (L.flatMap (calls p d src (scheduledFreeRoles p.k))).length := by
    induction L with
    | nil => rfl
    | cons u us ih =>
      have eq := ((same p (d.prog u.1) src u.1 (d.work u.1 u.2).1).2).length_eq
      simp only [List.length_map] at eq
      change (calls p d src (canonical p.k) u).length = (calls p d src (scheduledFreeRoles p.k) u).length at eq
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      rw [show (span p d src u).length = (calls p d src (canonical p.k) u).length+1 by
        simp only [span,List.length_cons,List.length_map],eq]
      omega
  have n := congrArg List.length (project p d src (plan p.k) x)
  rw [List.length_map] at n
  exact (h (log p d src x)).trans (congrArg₂ (· + ·) n (jobs_length p d src x))

theorem event_bound (x : State p) :
    (events p d src x).length ≤ 5 * ((p.predictorVisits src).length + 1) := by
  rw [events_length,Parent.predictorVisits,List.length_map]
  have := count_bound p.k; omega

theorem headers_eq (x : State p) :
    headers (send ∘ Event.header) (events p d src x) = send (script p src (canonical p.k)) := by
  rw [← event_headers p d src x,← Task.forest_send,Task.forest_map]; rfl

theorem actual (x : State p) (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ)
    (h : ∀ j ∈ reachedJobs p d src x, Port.Permit body env time S (reached j))
    (u : Turn p) (hu : u ∈ log p d src x) :
    ∀ j ∈ calls p d src (canonical p.k) u, Port.Permit body env time S (reached j) :=
  (Port.transfer (same p (d.prog u.1) src u.1) (d.work u.1 u.2).1 body env time S
    (fun j hj => h j (List.mem_flatMap.mpr ⟨u,hu,hj⟩))).1

#print axioms event_bound
#print axioms headers_eq
#print axioms actual
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
