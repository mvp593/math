/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingIdeal

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) (f : Rect P.k)

def frontBank := routeBank (Board.ports.first P.k f) x

def frontJobs := firing c src (n,.source f) (frontBank x f)

def loaded := fire c src (n,.source f) (frontBank x f)

theorem front_read (v : View P) (w : WalshFilmLabel P.k) (b : AstraWeighted.Shift P.k)
    (z : AstraWeighted.Address P) : selectedChart P (frontBank x f) w b (v.g,z,v.t) =
      (Board.ports.first P.k f w).act (read x v.g v.t w b) z := by
  change read (frontBank x f) v.g v.t w b z = _
  rw [frontBank,routeBank,liftRows,read_write]; rfl

theorem front_len (w : WalshFilmLabel P.k) : ((generatedSourceAxes f w).length : ℝ) ≤ axisBound P.k := by
  unfold axisBound; exact_mod_cast src_length f w

theorem clear_front (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Pending D ε (frontJobs c src x n f)) : Cleared D ε (frontJobs c src x n f) := by
  simp only [frontJobs,firing,Tape.visits,req,List.map_flatMap,generatedSourceRequests,List.map_map,
    Function.comp_def,tag] at h ⊢
  refine clear_chart (c (n,.source f)) src (frontBank x f) (generatedSourceAxes f)
    (scheduledFreeRoles P.k) (Finset.nodup_toList _) a.hu a.he (front_len f) a.source ?_ h
  rintro ⟨w,b⟩ _ ⟨g,z,t⟩
  let v : View P := ⟨g,t,false,w,b⟩
  rw [front_read x f v,act_norm]
  exact hx v w b _

theorem loaded_ok (a : Enclosed P U D ε) (hx : Quiet x U) (h : Cleared D ε (frontJobs c src x n f))
    (v : View P) :
    SmallRows (read (loaded c src x n f) v.g v.t) (amplitude P U (axisBound P.k) ε) ∧
    Near v.part (read (loaded c src x n f) v.g v.t) (wingQ v x f) (axisBound P.k * ε) := by
  have rep := source_jobs src (frontBank x f) c n f h.close
  have init (w b) : slice v (selectedChart P (frontBank x f) w b) =
      (Board.ports.first P.k f w).act (extract v (read x) w b) := by
    funext z
    rw [slice,front_read x f v]
    exact congrFun (component_act _ _ _) z
  constructor
  · intro w b z
    change ‖value P.k (selectedChart P (fire c src (n,.source f) (frontBank x f)) w b (v.g,z,v.t))‖ ≤ _
    rw [source_fire]
    refine advance_range v _ _ _ _ _ a.hu a.he (front_len f w) (rep w b) ?_ z
    intro t; rw [front_read x f v,act_norm]; exact hx v w b _
  · intro w b z
    change ‖(slice v (selectedChart P (fire c src (n,.source f) (frontBank x f)) w b) z : ℂ) - _‖ ≤ _
    rw [source_fire,wingQ,← init]
    exact (chain_point v _ _ _ _ _ (chain_of_replies v _ _ _ _ _ (rep w b)) z).trans
      (mul_le_mul_of_nonneg_right (front_len f w) a.he)

#print axioms clear_front
#print axioms loaded_ok
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
