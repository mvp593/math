/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingMix

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) (f : Rect P.k)

def stored := routeBank (Board.ports.last P.k f) (fire c src (n,.deliver f) (middleBank c src x n f))

def storeCost (P : Parent) (ε : ℝ) := axisBound P.k * ε + lineCost P (bridgeCost P.k ε)

theorem stored_read (v : View P) (w : WalshFilmLabel P.k) (b : AstraWeighted.Shift P.k) :
    read (stored c src x n f) v.g v.t w b = (Board.ports.last P.k f w).act (fun z =>
      advance (c (n,.deliver f)) src (generatedTargetAxes f w) (w,b)
        (selectedChart P (middleBank c src x n f) w b) (v.g,z,v.t)) := by
  rw [stored,routeBank,liftRows,read_write,shuffle,← target_fire]; rfl

theorem stored_ok (a : Enclosed P U D ε) (hx : Quiet x U) (h : Cleared D ε (frontJobs c src x n f))
    (d : Cleared D ε (backJobs c src x n f)) (v : View P) :
    SmallRows (read (stored c src x n f) v.g v.t) (freePeak P U ε) ∧
    ∀ z, ‖(component v.part (atView v (read (stored c src x n f)) z) : ℂ) -
      (freeTerm x f v v.w v.b z : ℂ)‖ ≤ storeCost P ε := by
  have rep := target_jobs src (middleBank c src x n f) c n f d.close
  obtain ⟨b,e⟩ := middle_ok c src x n f a hx h v
  constructor
  · intro w s z
    rw [stored_read c src x n f v,act_norm]
    exact advance_range v _ _ _ _ _ (peaks_nonneg P a.hu a.he).1 a.he (back_len f w) (rep w s) (b w s) _
  · intro z
    have he := a.he
    have nn : 0 ≤ bridgeCost P.k ε := by unfold bridgeCost mixCost delta massBound axisBound; positivity
    let u := selectedChart P (middleBank c src x n f) v.w v.b
    let t := middleQ v x f v.w v.b
    have init : ‖lineVec (slice v u) - lineVec t‖ ≤ lineCost P (bridgeCost P.k ε) := by
      unfold lineCost
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
      exact sum_norm_sq_le_of_bound _ _ nn (e v.w v.b)
    have err := (chain_error v _ _ _ u _ (chain_of_replies v _ _ _ _ _ (rep v.w v.b)) t).trans
      (add_le_add (mul_le_mul_of_nonneg_right (back_len f v.w) he) init)
    rw [atView,stored_read c src x n f v,wing_term,finish,signed_gap]
    exact (PiLp.norm_apply_le _ _).trans err

#print axioms stored_ok
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
