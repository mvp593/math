/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingStore

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent} {U D ε Y : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) (f : Rect P.k)

theorem committed_ok (a : Enclosed P U D ε) (hx : Quiet x U) (h : Cleared D ε (frontJobs c src x n f))
    (d : Cleared D ε (backJobs c src x n f)) (y : P.Bank) (hy : Quiet y Y)
    (cap : Y + freePeak P U ε ≤ limit P.k) :
    Quiet (stored c src x n f + y) (Y + freePeak P U ε) ∧
    ∀ v, gap v (read (stored c src x n f + y)) (extract v (read y) + freeTerm x f v) ≤
      freeCost P (massBound P.k) (axisBound P.k) ε := by
  have endStep (v : View P) w b z := add_range _ _ ((stored_ok c src x n f a hx h d v).1 w b z)
    (hy v w b z) ((add_comm _ Y).le.trans cap)
  constructor
  · rw [add_comm Y]
    exact fun v w b z => (endStep v w b z).2
  · intro v
    have he := a.he
    have nn : 0 ≤ storeCost P ε := by
      unfold storeCost lineCost bridgeCost mixCost delta massBound axisBound; positivity
    apply gap_of_point _ _ _ nn
    intro z
    let u := atView v (read (stored c src x n f)) z
    let t := atView v (read y) z
    have add : component v.part (u+t) = component v.part u + component v.part t := by
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        component_sum v.part [u,t] (by simpa [u,t,atView] using (endStep v v.w v.b z).1)
    rw [show atView v (read (stored c src x n f + y)) z = u + t from rfl,add]
    simp only [Pi.add_apply,Rat.cast_add]
    rw [add_comm (component v.part u : ℂ)]
    change ‖(component v.part t : ℂ) + _ - ((component v.part t : ℂ) + _)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (stored_ok c src x n f a hx h d v).2 z

#print axioms committed_ok
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
