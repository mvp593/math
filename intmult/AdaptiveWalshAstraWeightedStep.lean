/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedRational

/-! Numeric lift layer; decoupled from all route and command imports. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 450000

variable {k : ℕ}

def spike (m : ℕ) := 1/(2:ℝ)^m

theorem spike_le (m : ℕ) : spike m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem spike_pair {m n r : ℕ} (hm : r+1 ≤ m) (hn : r+1 ≤ n) :
    spike m + spike n ≤ spike r := by
  have h (t : ℕ) (ht : r+1 ≤ t) : spike t ≤ spike (r+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
  apply (add_le_add (h _ hm) (h _ hn)).trans
  unfold spike; rw [pow_succ]; apply le_of_eq; field_simp; ring

/-- The step error against the exact recurrence. Use a semantic integer
coefficient; no assumption about its word encoding except the value. -/
theorem step (hk : 0 < k) {b : ℕ} {q : HermiteFraction}
    (valid : hermiteFractionValid q) (cast : hermiteFractionValue q = b)
    (f a : Record k) (x y : ℂ) (e d : ℝ)
    (hf : ‖value k f - x‖ ≤ e) (ha : ‖value k a - y‖ ≤ d)
    (small : ‖(b:ℂ) * x + y‖ ≤ (2:ℝ)^(23*k)) (he : (b:ℝ)*e+d ≤ 1) :
    ‖value k (walshGrainMulAdd q f a) - ((b:ℂ)*x+y)‖ ≤ (b:ℝ)*e+d+spike (70*k) := by
  let z := (b:ℂ) * value k f + value k a
  have fault : ‖z - ((b:ℂ)*x+y)‖ ≤ (b:ℝ)*e+d := by
    rw [show z - ((b:ℂ)*x+y) = b*(value k f - x) + (value k a - y) by unfold z; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) ha
  have fit : ‖z‖ ≤ (2:ℝ)^(24*k) := by
    apply ((norm_le_norm_sub_add z ((b:ℂ)*x+y)).trans (add_le_add (fault.trans he) small)).trans
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 23*k+1 ≤ 24*k))
    rw [pow_succ,mul_two]; exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  have err : ‖value k (walshGrainMulAdd q f a) - z‖ ≤ spike (70*k) := by
    have hv : ((hermiteFractionValue q:ℝ):ℂ) = b := by rw [cast]; push_cast; rfl
    have hh := walshFixedPointMulAdd_accuracy q f a valid (walshFixedPoint_headroom _ (by rw [hv]; exact fit))
    rw [hv] at hh; exact hh
  rw [add_comm (_+_) (spike _)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add err fault)

#print axioms step
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
