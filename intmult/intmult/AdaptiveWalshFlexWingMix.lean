/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingSource

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) (f : Rect P.k)

def middleBank := Cross.mix (u:=P) f (Board.ports.bridge P.k f) (loaded c src x n f)

def backJobs := firing c src (n,.deliver f) (middleBank c src x n f)

def bridgeCost (k : ℕ) (ε : ℝ) := mixCost k (massBound k) (axisBound k * ε)

theorem middle_ok (a : Enclosed P U D ε) (hx : Quiet x U) (h : Cleared D ε (frontJobs c src x n f))
    (v : View P) :
    SmallRows (read (middleBank c src x n f) v.g v.t) (mixPeak P U ε) ∧
    Near v.part (read (middleBank c src x n f) v.g v.t) (middleQ v x f) (bridgeCost P.k ε) := by
  have hu := a.hu
  have he := a.he
  obtain ⟨b,e⟩ := loaded_ok c src x n f a hx h v
  exact Cross.mix_bound v f (Board.ports.bridge P.k f) (loaded c src x n f) (wingQ v x f)
    (by unfold amplitude lineCost axisBound; positivity : 0 ≤ amplitude P U (axisBound P.k) ε)
    (by unfold axisBound; positivity : 0 ≤ axisBound P.k * ε) b e a.caps.middle

theorem back_len (w : WalshFilmLabel P.k) : ((generatedTargetAxes f w).length : ℝ) ≤ axisBound P.k := by
  unfold axisBound; exact_mod_cast dst_length f w

theorem clear_back (a : Enclosed P U D ε) (hx : Quiet x U) (h : Cleared D ε (frontJobs c src x n f))
    (d : Pending D ε (backJobs c src x n f)) : Cleared D ε (backJobs c src x n f) := by
  simp only [backJobs,firing,Tape.visits,req,List.map_flatMap,List.map_map,Function.comp_def,tag] at d ⊢
  refine clear_chart (c (n,.deliver f)) src (middleBank c src x n f) (generatedTargetAxes f)
    (scheduledFreeRoles P.k) (Finset.nodup_toList _) (peaks_nonneg P a.hu a.he).1 a.he
    (back_len f) a.deliver ?_ d
  rintro ⟨w,b⟩ _ ⟨g,z,t⟩
  exact (middle_ok c src x n f a hx h ⟨g,t,false,w,b⟩).1 w b z

#print axioms clear_back
#print axioms middle_ok
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
