/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeKernel
import AdaptiveWalshAstraWeightedMiddle

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Matrix
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 650000
variable {k : ℕ} {p : Parent}

def raw (part : Bool) (x : p.Bank) (a : Place p) (j : Check p.k) :=
  Grid.whole (Grid.pull (walshLiveSampleWord part (Dusk.mark (x (checkSlot a j)))))

def liftFactor (j : Check k) : ℕ := 2 ^ min (fractionBits k) (walshScaledScale k j.val)

theorem scale_raw (part : Bool) (x : p.Bank) (a : Place p) (j : Check p.k) :
    hermiteFractionValue (sample part x a j) * 2 ^ fractionBits p.k =
      (liftFactor j : ℚ) * (raw part x a j : ℚ) := by
  unfold raw sample liftFactor
  rw [walshCompensatedSampleFraction_value,Nat.cast_pow,Nat.cast_ofNat]
  generalize fractionBits p.k = n
  generalize walshScaledScale p.k j.val = l
  rw [show (2:ℚ)^n = 2^(n-l)*2^(min n l) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- Both directions and both components read the same exact response matrix.
The sum is in integer grid units before division by the inverse scale. -/
theorem pick_scaled (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (part right : Bool) (i : Check p.k) :
    let sign := nodeSigns p a
    hermiteFractionValue (pick (results u v) part right (placeRank p a) i) * 2 ^ fractionBits p.k =
      ∑ j, (hermiteFractionValue (weight sign right i j) * (liftFactor j : ℚ)) *
        ((raw part u a j : ℚ) - (querySign sign : ℚ) * raw part v a j) := by
  intro sign
  have h := solve_correct width part sign u v a
  rw [pick_solve]
  have e : hermiteFractionValue (walshInverseSolverPick right i (solve part sign u v a)) =
      read sign right i (hermiteFractionValue ∘ sample part u a) (hermiteFractionValue ∘ sample part v a) :=
    walshInverseSolverPick_value right i _ _ _ h.2.2
  rw [e,row,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,mul_assoc,sub_mul,scale_raw]
  ring

theorem picked_valid (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (part right : Bool) (i : Check p.k) :
    hermiteFractionValid (pick (results u v) part right (placeRank p a) i) := by
  rw [pick_solve]
  have h := solve_correct width part (nodeSigns p a) u v a
  exact walshInverseSolverPick_valid right i _ h.1 h.2.1

#print axioms pick_scaled
#print axioms picked_valid
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
