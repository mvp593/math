/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPass
import AdaptiveWalshVisitFunding

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open Filter WalshGeneratedPhysical VisitSplice
open OAI.Computability.NearSquareRoot
noncomputable section
set_option maxHeartbeats 410000

theorem predecessor_large (k : ℕ) : 4 ≤ predecessor k ∧ 2^walshQueryExponent k ≤ predecessor k / 2 := by
  have pos : 1 ≤ walshQueryExponent k := Nat.two_pow_pos _
  have two : 2 ≤ 2^walshQueryExponent k := (show 2^1 ≤ 2^walshQueryExponent k from Nat.pow_le_pow_right (by decide) pos)
  unfold predecessor A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
  omega

theorem exponent_top : Tendsto walshQueryExponent atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2^(32*n^5))] with k hk
  by_contra! e
  have up := (walshQueryExponent_fifthPower k).1.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left e.le 5))
  have z := Nat.le_pow_clog (by decide : 1 < 2) (2+k)
  have small : Nat.clog 2 (2+k) ≤ 32*n^5 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans up
  have := z.trans (Nat.pow_le_pow_right (by decide : 0 < 2) small)
  omega

/-- All fixed polynomial setup is paid by either half of the centered gate,
including the smallest positive recursion level. -/
theorem reserve_eventual (C d : ℕ) : ∀ᶠ k : ℕ in atTop,
    C*(k+1)^d ≤ 2^(predecessor k/2-2) := by
  filter_upwards [exponent_top.eventually (eventually_poly_compactBound_le_pow_half (C+32*d+2) 5)] with k pay
  let e := walshQueryExponent k
  let x := Nat.clog 2 (2+k)
  have xle : x ≤ 32*e^5 := (Nat.le_self_pow (by decide : 2 ≠ 0) x).trans (walshQueryExponent_fifthPower k).1
  have le : e ≤ compactBound e+1 := by unfold compactBound; omega
  have main : C+x*d+2 ≤ predecessor k/2 := by
    apply le_trans _ (predecessor_large k).2
    apply le_trans _ ((show (C+32*d+2)*(compactBound e+1)^5 ≤ 2^(e/2) from pay).trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)))
    have one : 1 ≤ (compactBound e+1)^5 := Nat.one_le_pow _ _ (by omega)
    have xx := xle.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left le 5))
    rw [Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ one) _) (Nat.le_mul_of_pos_right _ one)
    exact (Nat.mul_le_mul_right d xx).trans_eq (by ring)
  have base : k+1 ≤ 2^x := le_trans (by omega : k+1 ≤ 2+k) (Nat.le_pow_clog (by decide) _)
  apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=C)).le (Nat.pow_le_pow_left base d))
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms reserve_eventual
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
