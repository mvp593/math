/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobsSweep
import AdaptiveWalshStrokeFenced

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 480000
variable {P : Parent} {op : Cmd} {L : ℕ} {ε : ℝ}
variable (c : Calls P) (src : CoreSource) (saved : P.Bank) (u : Uniform (ops P) op L)

include u in
theorem prefix_run (l : List ℕ) (hl : l ⊆ degreeWord P.k) (x : P.Bank) :
    (l.flatMap (pass P.k)).foldl (walk c src saved) (Forecast.single P saved x) =
      Forecast.single P saved (l.foldl (update c src saved (ops P)) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons,List.foldl_append,pass_split,List.foldl_append,List.foldl_append]
    have e := (Pencil.body c src (u n (hl List.mem_cons_self) saved x) (Forecast.init P x)).out
    change (l.flatMap (pass P.k)).foldl (walk c src saved)
      (walk c src saved ((Forecast.body P.k n).foldl (walk c src saved)
        (base saved x (Forecast.init P x))) (n,.horner)) = _
    rw [show (Forecast.body P.k n).foldl (walk c src saved) (base saved x (Forecast.init P x)) =
      base saved x (total (ops P) c src x n (Forecast.init P x)) from e]
    exact ih (fun _ hj => hl (List.mem_cons_of_mem _ hj)) (update c src saved (ops P) x n)

theorem stage_read (l : List ℕ) :
    read (l.foldl (update c src saved (ops P)) (Forecast.seed P saved)) = stageR c src (read saved) l := by
  refine transport _ _ (stepR c src (read saved)) _ ?_
  intro n _ a
  unfold stepR
  rw [← sweep_reached]; rfl

theorem main_paid (h : Job.Close ε (Route.jobs P (script c saved) src saved)) :
    Paid c src saved ((degreeWord P.k).flatMap (pass P.k))
      (Forecast.single P saved (Forecast.seed P saved)) ε := by
  have paid : Paid c src saved (plan P.k) (Route.empty P saved) ε := by
    intro t ht j hj
    unfold Route.jobs reachedJobs at h
    exact h j (List.mem_flatMap.mpr ⟨t,ht,hj⟩)
  unfold plan at paid
  have a := paid.split.1
  rw [List.singleton_append] at a
  exact a.rest

theorem one_paid (x : P.Bank) (n : ℕ) (h : Paid c src saved (pass P.k n) (Forecast.single P saved x) ε) :
    SweepReplies c src (read x) n ε := by
  rw [pass_split] at h
  have a := h.split.1
  rw [List.singleton_append] at a
  exact sweep_paid c src saved x n (Forecast.init P x) a.rest

include u in
theorem predictor_paid (h : Job.Close ε (Route.jobs P (script c saved) src saved)) :
    PredictorReplies c src (read saved) ε := by
  have main := main_paid c src saved h
  intro l n r eq
  have hl : l ⊆ degreeWord P.k := by rw [eq]; exact List.subset_append_left _ _
  rw [eq,List.flatMap_append,List.flatMap_cons] at main
  have tail := main.split.2
  rw [prefix_run c src saved u l hl] at tail
  rw [← stage_read]
  exact one_paid c src saved (l.foldl (update c src saved (ops P)) (Forecast.seed P saved)) n tail.split.1

#print axioms predictor_paid
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
