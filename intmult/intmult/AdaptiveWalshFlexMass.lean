/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexQueue

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode PhysicalWalsh
open Controlled.PositionProgram.FlexStream (mass padded raw padded_eq raw_eq spanBits)
open WalshGeneratedPhysical VisitSplice
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 360000

theorem mass_le (P : Parent) (h : Route.Good P P.k) : mass (predecessor P.k) P.s ≤ P.volume := by
  let a := predecessor P.k
  have e : a+1 = A P.k := Nat.sub_add_cancel (arity_pos _)
  have hp : padded a P.s ≤ 2 * raw a P.s := SwapPrefix.paddedSize_le ..
  rw [padded_eq,raw_eq,e] at hp
  unfold mass Parent.volume
  rw [show predecessor P.k + 1 = A P.k from e,h.width]
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [Nat.mul_comm 2 (count _ _),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (show 2 * (2 * (componentBits P.k + 1)) ≤ 384 * P.k + 24 by
    unfold componentBits; omega)).trans (Nat.le_succ _)

theorem spans (P : Parent) (h : Route.Good P P.k) :
    spanBits (predecessor P.k) P.s ≤ grow (A P.k) P.s.level ∧ grow (A P.k) P.s.level ≤ 2 * P.k := by
  constructor
  · unfold spanBits grow
    rw [show predecessor P.k + 1 = A P.k from Nat.sub_add_cancel (arity_pos _)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (arity_pos _) (Nat.sub_le ..))
  · have lower : 2 ^ grow (A P.k) P.s.level ≤ count (A P.k) P.s :=
      (Nat.le_mul_of_pos_right _ P.s.suff_pos).trans (Nat.le_mul_of_pos_left _ P.s.pref_pos)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lower.trans h.high)

#print axioms mass_le
#print axioms spans
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
