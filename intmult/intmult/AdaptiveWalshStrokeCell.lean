/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeClear
import AdaptiveWalshStrokeRound

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict.Mac
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 650000
variable {k : ℕ} {p : Parent}

def dot (sign : Fin (walshQueryCount k) → ZMod 2) (right : Bool) (i : Check k)
    (u v : Check k → ℤ) : ℤ := ∑ j, numerator sign right i j * (u j - querySign sign * v j)

theorem dot_scaled (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (part right : Bool) (i : Check p.k) :
    (dot (nodeSigns p a) right i (raw part u a) (raw part v a) : ℚ) =
      (divisor p.k : ℚ) * (hermiteFractionValue (pick (results u v) part right (placeRank p a) i) *
        2^fractionBits p.k) := by
  rw [pick_scaled width,dot,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul,Int.cast_sub,Int.cast_mul,numerator_spec,mul_assoc]

def rounded (k : ℕ) (d : Word) (x : Grid.S) :=
  (Grid.wrapMap (componentBits k)
    ⟨Grid.whole (shiftDivide (tally (componentBits k),tally (9*k),d,x)),0⟩).re

theorem cell (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (right : Bool) (i : Check p.k) (d : Word) (x : Bool → Grid.S)
    (hd : Bits.value d = divisor p.k)
    (hx : ∀ b, Grid.whole (x b) = dot (nodeSigns p a) right i (raw b u a) (raw b v a)) :
    (⟨rounded p.k d (x true),rounded p.k d (x false)⟩ : FixedPoint.Record p.k) =
      inverseInput p (results u v) right (checkSlot a i) := by
  have h (b : Bool) := shiftDivide_record p.k d (x b) _ (hd.symm ▸ divisor_pos p.k)
    (picked_valid width u v a b right i) (by rw [hx,hd]; exact dot_scaled width u v a b right i)
  rw [inverse_slot]
  unfold rounded encode
  rw [h true,h false]

#print axioms cell
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
