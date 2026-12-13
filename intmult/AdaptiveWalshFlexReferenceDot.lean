/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPivotBits

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier
open private walshFeatureIndex from AdaptiveWalshRectangleSystem
open private walshFeatureLetter walshFreeConstraintShift walshFreeDualColumn from AdaptiveWalshFreeCoordinates
noncomputable section
set_option maxHeartbeats 450000
variable {L b : ℕ} (f : FreeBitRectangle 2 L b)

def refVector (row : Fin L → Bool) : Bits (L*2^b) :=
  fun t => if row (pos t).1 && isRef f t then 1 else 0

theorem ref_dot (row : Fin L → Bool) (x : Bits (1+L*2^b)) :
    refVector f row ⬝ᵥ (splitBits 1 (L*2^b) x).2 =
      ∑ i, if row i then walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference f.val i)) else 0 := by
  rw [dotProduct,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [refVector,isRef,pos,Equiv.symm_apply_apply]
  cases e : row i with
  | false => simp
  | true =>
    simp only [Bool.true_and,decide_eq_true_eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rfl

def rowSelect (t : Fin (L*2^b)) (i : Fin L) := isPivot f t && decide (i = (pos t).1)

theorem dual_tail (x : Bits (1+L*2^b)) (t : Fin (L*2^b)) :
    (splitBits 1 _ (walshFreeDualCoordinates f.val x)).2 t =
      (splitBits 1 _ x).2 t + refVector f (rowSelect f t) ⬝ᵥ (splitBits 1 _ x).2 := by
  rw [ref_dot]
  change x (Fin.natAdd 1 t) + walshFreeConstraintShift f.val x (Fin.natAdd 1 t) = x (Fin.natAdd 1 t) + _
  simp only [walshFreeConstraintShift,feature_tail,rowSelect,isPivot,walshFreeConstraintCoordinate]
  split
  · rename_i h
    simp only [decide_eq_true h,Bool.true_and,decide_eq_true_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · rename_i h
    simp only [decide_eq_false h,Bool.false_and,Bool.false_eq_true,ite_false,Finset.sum_const_zero]

theorem dual_head (x : Bits (1+L*2^b)) (t : Fin 1) :
    (splitBits 1 _ (walshFreeDualCoordinates f.val x)).1 t =
      (splitBits 1 _ x).1 t + refVector f (fun _ => true) ⬝ᵥ (splitBits 1 _ x).2 := by
  rw [ref_dot]
  change x (Fin.castAdd _ t) + walshFreeConstraintShift f.val x (Fin.castAdd _ t) = x (Fin.castAdd _ t) + _
  simp only [walshFreeConstraintShift,walshFeatureIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,ite_true]
  rfl

#print axioms dual_tail
#print axioms dual_head
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
