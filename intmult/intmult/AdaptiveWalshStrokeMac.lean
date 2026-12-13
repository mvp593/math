/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCongruence

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open AstraPredict.Mac
open private component from AdaptiveWalshAstraPredictCongruence
open private component_length from AdaptiveWalshPackedRational
open private input_size from AdaptiveWalshRationalRecord
noncomputable section
set_option maxHeartbeats 570000

abbrev MultiplyIn := Grid.S × Grid.S × Grid.S

def args (p : MultiplyIn) : WalshRationalMulAddInput :=
  (ruler p.1.2 ++ ruler p.2.1.2 ++ [()],(p.2.1,[true]),p.2.2,p.1)

def update (p : MultiplyIn) := walshRationalMulAdd (args p)

theorem update_width (a c x : Grid.S) :
    (update (a,c,x)).2.length = a.2.length + c.2.length + 1 := by
  rw [update,component_length]; simp [args,Nat.add_assoc]

/-- The width increases by only the multiplier length plus one. The raw
sample never enters the accumulator through an intermediate rounding. -/
theorem update_whole (a c x : Grid.S) (h : x.2.length ≤ a.2.length) :
    Grid.whole (update (a,c,x)) = Grid.whole a + Grid.whole c * Grid.whole x := by
  have hx : |Grid.whole x| < (2:ℤ)^a.2.length :=
    (Grid.zone x).trans_le (pow_le_pow_right₀ (by norm_num) h)
  have ha : |Grid.whole a| < (2:ℤ)^(a.2.length+c.2.length) :=
    (Grid.zone a).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
  have hp : |Grid.whole x * Grid.whole c| < (2:ℤ)^(a.2.length+c.2.length) := by
    rw [abs_mul,pow_add]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx.le (Grid.zone c) (abs_nonneg _) (by positivity)
  have hl : (Grid.whole x * Grid.whole c + Grid.whole a).natAbs < 2^(a.2.length+c.2.length+1) := by
    have he : |Grid.whole x * Grid.whole c + Grid.whole a| < (2:ℤ)^(a.2.length+c.2.length+1) := by
      rw [pow_succ]; exact (abs_add_le ..).trans_lt (by omega)
    rw [← Int.natCast_natAbs] at he
    exact_mod_cast he
  unfold update args
  rw [component _ (show hermiteFractionValid (c,[true]) from Nat.zero_lt_one)]
  simp only [Code.ruler_length,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    show value [true] = 1 by decide,Nat.cast_one,mul_one,quant,Nat.div_one,Nat.mod_eq_of_lt hl,
    Int.sign_mul_natAbs]
  ring

theorem update_task : BoundedTask (fun p : MultiplyIn => 8192*((size p+1)*(p.2.1.2.length+2)))
    (fun p => 8192*(size p+1)) send (fun p => send (update p)) := by
  have prep : Easy args := by unfold args; fun_prop
  refine ((BoundedTask.of_time prep).compose (walshRationalMulAdd_bounded.on args)).mono ?_ ?_ <;> intro p
  all_goals
    have hs : size (args p)+1 ≤ 4*(size p+1) := by
      rw [input_size]
      simp only [args,List.length_append,Code.ruler_length,List.length_cons,List.length_nil,
        size_prod,size_word,size_bit]
      omega
  · change size p + 1024*((size (args p)+1)*(p.2.1.2.length+1+1)) ≤ _
    have h := Nat.mul_le_mul_right (p.2.1.2.length+2) hs
    rw [Nat.mul_assoc 4] at h
    have b : size p+1 ≤ (size p+1)*(p.2.1.2.length+2) := Nat.le_mul_of_pos_right _ (by omega)
    change size p + 1024*((size (args p)+1)*(p.2.1.2.length+2)) ≤ _
    omega
  · change max (size p + size p) (1024*(size (args p)+1)) ≤ _
    omega

#print axioms update_whole
#print axioms update_task
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
