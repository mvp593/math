/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankBudget

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 300000

def width (k l : ℕ) := (2:ℝ)^(A k ^ l)

def localGain (b k : ℕ) := (2:ℝ)^(W k ^ b)

theorem width_eq (p : Parent) :
    Real.sqrt (Fintype.card (Addr (A p.k) (H p.k p.s))) = width p.k p.s.level := by
  have h : Fintype.card (Addr (A p.k) (H p.k p.s)) = (2^(A p.k ^ p.s.level) : ℕ)^2 := by
    simp only [Addr,Column,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
    have e : A p.k ^ p.s.level = A p.k * H p.k p.s := by
      unfold H; rw [← pow_succ',Nat.sub_add_cancel p.hl]
    rw [e,Nat.mul_assoc,Nat.mul_comm 2]
  rw [h,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_sq (by positivity)]; rfl

theorem two_width (k l : ℕ) : 2 ≤ width k l := by
  have ha := arity k
  exact le_self_pow₀ (by norm_num) (by positivity : A k ^ l ≠ 0)

theorem two_W (k : ℕ) : 2 ≤ W k := by have := arity k; have := A_le_W k; omega

theorem two_local (b k : ℕ) : 2 ≤ localGain b k := by
  have hw := two_W k
  exact le_self_pow₀ (by norm_num) (by positivity : W k ^ b ≠ 0)

theorem pay (b k l n : ℕ) : width k l ^ 6 * localGain b k ^ n ≤ gain (b+n) k l := by
  unfold width localGain gain
  rw [← pow_mul,← pow_mul,← pow_add,pow_add (W k),Nat.mul_comm _ 6]
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (two_W k) n))) _

theorem local_small {d k l : ℕ} (h : spent d k (l+1) ≤ 2*k) :
    gain d k (l+1) ≤ (2:ℝ)^(2*k) := by
  unfold gain
  exact pow_le_pow_right₀ (by norm_num) ((Nat.le_add_left _ _).trans ((step d k l).trans h))

#print axioms width_eq
#print axioms pay
#print axioms local_small
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
