/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexActiveAxes

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix Film
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 1024
variable {a k h : ℕ}

namespace Film.Port

theorem rational_action (M : Local a) (f : (Addr a h → ℚ) → Addr a h → ℚ)
    (hf : ∀ x, up (f x) = lift h M *ᵥ up x) (x : Addr a h → ℚ) :
    f x = rationalLift h M *ᵥ x := by
  have col (y z : Addr a h) : lift h M y z = algebraMap ℚ ℂ (f (Pi.single z 1) y) := by
    have t := congrFun (hf (Pi.single z 1)) y
    have e : up (Pi.single z 1) = Pi.single z (1:ℂ) := by
      funext i; by_cases e : i = z <;> simp [up,Pi.single_apply,e]
    rw [e,mulVec_single_one] at t
    exact t.symm
  apply up_inj
  rw [hf]
  funext y
  simp only [up,mulVec,dotProduct,rationalLift,Matrix.map_apply,col,rationalPart_cast,
    Rat.cast_sum,Rat.cast_mul]
  rfl

def action (k : ℕ) (j : Fin (p k+1)) (w v : WalshFilmLabel k) (x : Line k h) : Line k h :=
  rationalLift h (transfer k j w v) *ᵥ x

theorem common_action (j : Fin (p k+1)) (w v : WalshFilmLabel k) (x : Line k h) :
    (leave k j w).act (spineQ (commonAxes k) ((enter k j v).act x)) = action k j w v x := by
  refine rational_action (transfer k j w v)
    (fun z => (leave k j w).act (spineQ (commonAxes k) ((enter k j v).act z))) ?_ x
  intro z
  rw [act_lift,spine_lift,act_lift,common_local,← exact_transfer]
  simp only [lift_mul,← mulVec_mulVec]

#print axioms common_action
end Film.Port

end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
