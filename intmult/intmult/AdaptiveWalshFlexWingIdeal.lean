/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingSum
import AdaptiveWalshFlexPairRead

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Film
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} (v : View P) (x : P.Bank) (f : Rect P.k)

def wingQ : Sheet P := fun u b => spineQ (generatedSourceAxes f u)
  ((Board.ports.first P.k f u).act (extract v (read x) u b))

def middleQ := Cross.ideal f (Board.ports.bridge P.k f) (wingQ v x f)

theorem wing_term (z : AstraWeighted.Address P) : freeTerm x f v v.w v.b z =
    finish (Board.ports.last P.k f v.w) (generatedTargetAxes f v.w) (middleQ v x f v.w v.b) z := by
  rw [free_read,middleQ,bridge_sum]
  simp only [finish_sum,Finset.sum_apply]
  by_cases hw : v.w ∈ bitTargets f.val
  · rw [ite_eq_left hw]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ bitSources f.val
    · rw [ite_eq_left hu,ite_eq_left ⟨hu,hw⟩,finish_smul,Pi.smul_apply,smul_eq_mul]
      exact congrArg (Cross.coeff f v.b (j,u) * ·) (congrFun
        (Board.free_action f (j,u,v.w,v.b) hu hw (extract v (read x) u v.b)) z).symm
    · simp [hu,finish_zero]
  · simp [hw,finish_zero]

#print axioms wing_term
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
