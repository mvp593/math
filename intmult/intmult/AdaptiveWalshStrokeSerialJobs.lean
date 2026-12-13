/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobReply
import AdaptiveWalshStrokeConversion

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice VisitAxisProjection VisitCheckProjection AstraPredict.Pencil.Film
open private jobs_append from AdaptiveWalshAstraPredictOrder
open private degree from AdaptiveWalshScheduledChecks
open private block_selectedChart_off pair_ne_of_lane_ne mem_serial from AdaptiveWalshVisitCheckProjection
noncomputable section
set_option maxHeartbeats 320000
variable {p : Parent} (prog : p.Programs) (src : CoreSource) (x : p.Bank) {ε : ℝ}

private theorem selected_jobs (rs : List (CheckLane p.k)) (w : WalshFilmLabel p.k) (l : Check p.k)
    (mem : (w,l) ∈ rs)
    (h : Job.Close ε (p.jobs prog (rs.flatMap fun r => p.axes src (role r.1 (degree r.2))) x)) :
    Replies prog (selectedChart p x w (degree l)) src (w,degree l) (List.finRange (A p.k)) ε := by
  induction rs generalizing x with
  | nil => simp at mem
  | cons r rs ih =>
    rw [List.flatMap_cons,jobs_append] at h
    by_cases e : r = (w,l)
    · subst r
      exact block_replies prog src (w,degree l) x _ (fun j hj => h j (List.mem_append_left _ hj))
    · have hm : (w,l) ∈ rs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      rw [← block_selectedChart_off prog src r (pair_ne_of_lane_ne e) x]
      exact ih _ hm (fun j hj => h j (List.mem_append_right _ hj))

theorem serial_jobs (h : Job.Close ε (p.jobs prog (p.serialChecks src) x)) :
    SerialReplies prog src x ε := fun w l => selected_jobs prog src x _ w l (mem_serial (w,l)) h

#print axioms serial_jobs
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
