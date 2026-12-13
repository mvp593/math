/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexClock
import AdaptiveWalshFlexRates
import AdaptiveWalshVisitRateW

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot
open WalshGeneratedPhysical AstraPredict.Pencil.Film MultiplierWorkDraft PositionSharpRate Filter
noncomputable section
set_option maxHeartbeats 400000

theorem batch_pos (k : ℕ) : 1 ≤ W k := by
  have := A_ge_two k
  have := A_le_W k
  omega

def allowance (p : InterchangeProgram) (d : ℕ) : Budget where
  K := 0
  time k := W k ^ (3+d) * boost p k
  room k := wingRoom k + 2
  ht k := Nat.mul_pos (Nat.one_le_pow _ _ (batch_pos k)) (boost_pos p k)
  hs _ := by omega

theorem allowance_fast (p : InterchangeProgram) (d : ℕ) : (allowance p d).Fast := by
  obtain ⟨c,hc,h⟩ := walshBatchWidth_pow_eventually_exp_adaptiveSharpTargetPenalty (3+d)
  have := p.packetTimeConstant_pos
  refine ⟨c+(p.packetTimeConstant+1),by positivity,?_⟩
  filter_upwards [h] with k hk
  change ((W k ^ (3+d) * boost p k : ℕ) : ℝ) ≤ Real.exp ((_+_) * penalty k)
  rw [Nat.cast_mul,Nat.cast_pow,add_mul,Real.exp_add]
  exact mul_le_mul hk (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem allowance_small (p : InterchangeProgram) (d : ℕ) : (allowance p d).Small := by
  refine ⟨5,by norm_num,Eventually.of_forall fun k => ?_⟩
  let x := (2+(k:ℝ)) ^ (1/12:ℝ)
  have h : 1 ≤ x := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
  change ((⌈x⌉₊ + 1 + 2 : ℕ) : ℝ) ≤ 5 * x
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

#print axioms allowance_fast
#print axioms allowance_small
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
