/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankSweep
import AdaptiveWalshBankEval
import AdaptiveWalshStrokeJobsPass

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent} {S C D ε F : ℝ} (c : Calls P) (src : CoreSource) (saved : P.Bank)

def runJobs (l : List ℕ) := history c src saved (l.flatMap (pass P.k))
  (Forecast.single P saved (Forecast.seed P saved))

theorem clear_prefix (f : Fence P S C ε F) (a : Enclosed P (2*F) D ε)
    (hs : Strong (read saved) S) (l : List ℕ) (len : l.length ≤ (degreeWord P.k).length)
    (h : Pending D ε (runJobs c src saved l)) :
    Cleared D ε (runJobs c src saved l) ∧
      Strong (stageR c src (read saved) l) (prefixPeak P S C ε l.length) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [runJobs,history_nil,Cleared],?_⟩
    have seed := (seed_strength (read saved) hs f.coeff f.initial).2
    intro v
    refine (seed v).trans ?_
    simp only [prefixPeak,List.length_nil,pow_zero,mul_one,intercept]
    exact add_le_add le_rfl (le_add_of_nonneg_right f.positive.2.1)
  | append_singleton l n ih =>
    rw [List.length_append,List.length_singleton] at len
    have ll := (Nat.le_succ l.length).trans len
    simp only [runJobs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      history_append,prefix_actual] at h ⊢
    obtain ⟨pre,strong⟩ := ih ll h.split.1
    let x := l.foldl (update c src saved (ops P)) (Forecast.seed P saved)
    have bound : Strong (stageR c src (read saved) l) F := by
      have hq : (1:ℝ) ≤ (walshQueryCount P.k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact fun v => (strong v).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq ll) f.positive.2.2.1).trans f.peak)
    have quiet : Quiet x (2*F) := by
      intro v; unfold x; rw [stage_read]; exact Strong.small v _ bound
    have post := clear_pass c src saved x n a quiet h.split.2
    refine ⟨pre.append post,?_⟩
    have r := one_paid c src saved x n (history_paid c src saved post)
    unfold x at r
    rw [stage_read] at r
    have turn := (f.turn c src (read saved) hs _ n _ ll strong r).2
    rw [stageR,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    exact turn

theorem clear_predictor (f : Fence P S C ε F) (a : Enclosed P (2*F) D ε)
    (hs : Strong (read saved) S) : Clear D ε (Route.jobs P (script c saved) src saved) := by
  change Clear D ε (history c src saved (plan P.k) (Route.empty P saved))
  rw [plan,history_append,history_skip c src saved _ _ rfl,List.append_nil,
    history_append,history_skip c src saved _ _ rfl,List.nil_append]
  exact fun h => (clear_prefix c src saved f a hs (degreeWord P.k) le_rfl h).1

#print axioms clear_predictor
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
