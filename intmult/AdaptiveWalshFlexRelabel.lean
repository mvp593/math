/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCommute
import AdaptiveWalshFlexShuffle
import AdaptiveWalshStrokeCoreStage

namespace AdaptiveTape.SharedExecution.Gauge
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice AstraWeighted Recenter AstraPredict.Pencil Film
noncomputable section
set_option maxHeartbeats 420000
variable {P : Parent}

def pull (x : P.Bank) : P.Bank := liftRows (fun r w b z => r w b (reindex w _ z)) x

def push (x : P.Bank) : P.Bank := liftRows (fun r w b z => r w b ((reindex w _).symm z)) x

theorem pull_push (x : P.Bank) : pull (push x) = x := by
  apply Film.ext
  intro g t
  funext w b z
  simp only [pull,push,liftRows,read_write,Equiv.symm_apply_apply]

theorem push_pull (x : P.Bank) : push (pull x) = x := by
  apply Film.ext
  intro g t
  funext w b z
  simp only [pull,push,liftRows,read_write,Equiv.apply_symm_apply]

theorem push_peak {x : P.Bank} {M : ℝ} (h : Peak x M) : Peak (push x) M := fun _ => h _

theorem spatial_pull (x : P.Bank) (a : Place P) (part : Bool) (b : Shift P.k) (z : Address P) :
    spatial part (pull x) a b z = spatial part x a b (reindex a.1.2 _ z) := by
  change rational part (Film.read (pull x) a.1.1 a.2.2 a.1.2 b z) = _
  rw [pull,liftRows,read_write]; rfl

theorem ideal_pull (x : P.Bank) (a : Place P) (part : Bool) (b : Shift P.k) (z : Address P) :
    walshGeneratedPredictor (spatial part (pull x) a) b z =
      walshGeneratedPredictor (spatial part x a) b (reindex a.1.2 _ z) := by
  rw [← read_part,← read_part]
  unfold idealAt
  have e : extract (P:=P) ⟨a.1.1,a.2.2,!part,a.1.2,b⟩ (Film.read (pull x)) =
      changeRows (extract ⟨a.1.1,a.2.2,!part,a.1.2,b⟩ (Film.read x)) := by
    funext v j y
    simp only [Film.extract,pull,liftRows,read_write,changeRows]
  rw [e,predictor]; rfl

theorem pull_predicts {x y : P.Bank} {d : ℝ} (h : PredictsAt x y d) : PredictsAt (pull x) (pull y) d := by
  intro a part b z
  rw [spatial_pull,ideal_pull]
  exact h a part b _

#print axioms pull_predicts
#print axioms push_peak
end
end AdaptiveTape.SharedExecution.Gauge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
