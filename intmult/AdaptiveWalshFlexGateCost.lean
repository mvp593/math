/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSpan

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot Controlled.PositionProgram.FlexStream
open PositionSharpRate MultiplierWorkDraft Filter
noncomputable section
set_option maxHeartbeats 400000

theorem gate_table (p : InterchangeProgram) (n : ℕ) :
    gateRate p n + 1 ≤ 5 * table p.packetTimeConstant (3*n) := by
  have hc := p.packetTimeConstant_pos.le
  have w : wingRoom n ≤ opcode p.packetTimeConstant n + 1 := by
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    apply le_trans _ (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (Real.one_le_exp (mul_nonneg hc (penalty_nonneg n))))
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)
  have a : opcode p.packetTimeConstant n ≤ table p.packetTimeConstant (3*n) :=
    (opcode_mono hc (show n ≤ 3*n by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have := table_positive hc (3*n)
  unfold gateRate swapRate
  omega

theorem penalty_mono : Monotone penalty := by
  intro h k hk
  let a := Real.log (2 + (h : ℝ))
  let b := Real.log (2 + (k : ℝ))
  have ah : 0 ≤ a := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have hw : (2 : ℝ) + h ≤ 2 + k := by gcongr
  have ab : a ≤ b := Real.log_le_log (by positivity) hw
  have xa : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have xb : Real.log (2 + a) ≤ Real.log (2 + b) := Real.log_le_log (by linarith) (by linarith)
  exact mul_le_mul (Real.rpow_le_rpow ah ab (by norm_num)) (Real.rpow_le_rpow xa xb (by norm_num))
    (Real.rpow_nonneg xa _) (Real.rpow_nonneg (ah.trans ab) _)

theorem all_tables {C : ℝ} (hc : 0 ≤ C) : ∃ B : ℝ, 0 < B ∧ ∀ n k : ℕ, n ≤ k →
    (table C n : ℝ) ≤ B * Real.sqrt (2 + n) * Real.exp ((C+1) * penalty k) := by
  obtain ⟨b,hb,e⟩ := table_sharp hc
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  refine ⟨max b (table C N : ℝ),lt_of_lt_of_le hb (le_max_left ..),?_⟩
  intro n k hn
  by_cases big : N ≤ n
  · apply (h n big).trans
    have := penalty_mono hn
    gcongr
    exact le_max_left ..
  · have small : table C n ≤ table C N := Nat.mul_le_mul
      (Nat.add_le_add_left (Nat.clog_mono_right 2 (by omega)) _) (opcode_mono hc (by omega))
    have one := rectangle_one (show 0 ≤ C+1 by linarith) n
    have top : (1:ℝ) ≤ Real.sqrt (2+n) * Real.exp ((C+1) * penalty k) := by
      apply one.trans
      unfold PositionSharpRate.rectangle
      have := penalty_mono hn
      gcongr
    rw [mul_assoc]
    exact (Nat.cast_le.mpr small).trans ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) top))

#print axioms gate_table
#print axioms all_tables
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
