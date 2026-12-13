/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDistribute
import AdaptiveWalshStrokeRational

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 1024
variable {k h : ℕ}

def freeQ (x : RationalRows k h) (f : Rect k) : RationalRows k h :=
  let y : RationalRows k h := fun v b => useQ (source_split f v).wings (x v b)
  let z := distributeQ f y
  fun w b => useQ (target_split f w).wings (z w b)

theorem free_exact (x : RationalRows k h) (f : Rect k) :
    freeQ x f = delivery (.inr f,walshRectangleAtCoefficientWord k (.inr f)) x := by
  unfold freeQ
  have src : (fun v b => useQ (source_split f v).wings (x v b)) = freeSourceRows f x := by
    funext v b; rw [sourceQ]; rfl
  rw [src]
  dsimp only
  rw [distribute_exact,← freeMiddle_target_eq_delivery]
  funext w b z
  rw [targetQ]
  by_cases hw : w ∈ bitTargets f.val
  · rw [ite_eq_left hw]; rfl
  · simp [applyQ,freeMiddleRows,hw,mulVec,dotProduct]

#print axioms free_exact
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
