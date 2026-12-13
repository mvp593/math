/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPoolFire

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape Film
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private queries_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ)
    (i : Film.Index P.k) (q : Query P.k) (v : View P)

def sent (w : WalshFilmLabel P.k) := (Film.Port.leave P.k q.1 w).act
  (read (fired c src x n i q) v.g v.t (scratchLabel P.k) q.2)

theorem sent_range (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Cleared D ε (poolJobs c src x n i q)) (w : WalshFilmLabel P.k) (z : AstraWeighted.Address P) :
    ‖value P.k (sent c src x n i q v w z)‖ ≤ commonPeak P U ε := by
  rw [sent,act_norm]
  exact (fire_estimate c src x n i q a hx h v).1 _

theorem sent_gap (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Cleared D ε (poolJobs c src x n i q)) (z : AstraWeighted.Address P) :
    ‖(component v.part (sent c src x n i q v v.w z) : ℂ) - (outgoing v x i q z : ℂ)‖ ≤
      (commonAxes P.k).length * ε := by
  rw [sent,outgoing,signed_gap]
  exact (fire_estimate c src x n i q a hx h v).2 _

def scattered (y : P.Bank) := chargedOne (Board.ports.operations P) c src x n i.val y q

theorem scattered_read (y : P.Bank) (w : WalshFilmLabel P.k) (b : AstraWeighted.Shift P.k)
    (z : AstraWeighted.Address P) : read (scattered c src x n i q y) v.g v.t w b z =
    if w ∈ chargedEndpoint (rowAt i) ∧ b = q.2 then
      walshGrainMulAdd (exactFraction (factor i q)) (sent c src x n i q v w z) (read y v.g v.t w b z)
    else read y v.g v.t w b z := by
  change read ((Board.ports.operations P).scatter i.val q.1.val q.2 (fired c src x n i q) y) _ _ _ _ _ = _
  simp only [Board.Network.operations,dite_eq_left i.isLt,dite_eq_left q.1.isLt,mergeRows,routeBank,
    liftRows,read_write,addAt,shuffle,broadcast,Lookup.scatter]
  rfl

#print axioms sent_range
#print axioms sent_gap
#print axioms scattered_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
