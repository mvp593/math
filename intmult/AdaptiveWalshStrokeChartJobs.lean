/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobReply

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private jobs_append from AdaptiveWalshAstraPredictOrder
open private miss from AdaptiveWalshStrokeProjection
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} (prog : P.Programs) (src : CoreSource) (x : P.Bank) {ε : ℝ}

theorem chart_jobs (axes : WalshFilmLabel P.k → List (Fin (A P.k))) (rs : List (Lane P.k))
    (h : Job.Close ε (P.jobs prog (rs.flatMap (fun r => block (P := P) src (axes r.1) r)) x))
    (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) (mem : (w,s) ∈ rs) :
    Replies prog (selectedChart P x w s) src (w,s) (axes w) ε := by
  induction rs generalizing x with
  | nil => simp at mem
  | cons r rs ih =>
    rw [List.flatMap_cons,jobs_append] at h
    by_cases e : (w,s) = r
    · subst r
      exact block_replies prog src (w,s) x _ (fun j hj => h j (List.mem_append_left _ hj))
    · rw [← miss prog src axes w s r e x]
      exact ih _ (fun j hj => h j (List.mem_append_right _ hj)) ((List.mem_cons.mp mem).resolve_left e)

def FireOK (c : Calls P) (src : CoreSource) (b : Block P.k) (x : P.Bank) (ε : ℝ) :=
  Job.Close ε (P.jobs (c b) (Tape.visits src (scheduledFreeRoles P.k) b) x)

variable (c : Calls P) (n : ℕ) (f : Rect P.k)

theorem source_jobs (h : FireOK c src (n,.source f) x ε)
    (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) :
    Replies (c (n,.source f)) (selectedChart P x w s) src (w,s) (generatedSourceAxes f w) ε := by
  refine chart_jobs _ src x (generatedSourceAxes f) (scheduledFreeRoles P.k) ?_ w s (by simp [scheduledFreeRoles])
  simpa only [FireOK,Tape.visits,req,List.map_flatMap,generatedSourceRequests,block,List.map_map,Function.comp_def,tag] using h

theorem target_jobs (h : FireOK c src (n,.deliver f) x ε)
    (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) :
    Replies (c (n,.deliver f)) (selectedChart P x w s) src (w,s) (generatedTargetAxes f w) ε := by
  refine chart_jobs _ src x (generatedTargetAxes f) (scheduledFreeRoles P.k) ?_ w s (by simp [scheduledFreeRoles])
  simpa only [FireOK,Tape.visits,req,List.map_flatMap,block,List.map_map,Function.comp_def,tag] using h

theorem charged_jobs (i d : ℕ) (s : AstraWeighted.Shift P.k) (h : FireOK c src (n,.prepare i d s) x ε) :
    Replies (c (n,.prepare i d s)) (selectedChart P x (scratchLabel P.k) s) src (scratchLabel P.k,s)
      (sourceAxes (commonOpsAt P.k)) ε := by
  refine block_replies (c (n,.prepare i d s)) src (scratchLabel P.k,s) x (sourceAxes (commonOpsAt P.k)) ?_
  simpa only [FireOK,Tape.visits,req,chargedCommonRequests,block,List.map_map,Function.comp_def,tag] using h

#print axioms source_jobs
#print axioms target_jobs
#print axioms charged_jobs
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
