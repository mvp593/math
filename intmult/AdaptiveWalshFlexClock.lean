/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGateCost

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot Controlled.PositionProgram.FlexStream
open PositionSharpRate MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 400000

def boost (p : InterchangeProgram) (k : ℕ) := ⌊Real.exp ((p.packetTimeConstant+1)*penalty k)⌋₊

theorem boost_pos (p : InterchangeProgram) (k : ℕ) : 1 ≤ boost p k := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_exp (mul_nonneg (by linarith [p.packetTimeConstant_pos]) (penalty_nonneg k))

private theorem floor_cover {x : ℝ} (h : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have a : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using h)
  have b : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast a
  linarith [Nat.lt_floor_add_one x]

theorem clock (p : InterchangeProgram) : ∃ B : ℕ, ∀ n k g : ℕ, 3*n ≤ k → n ≤ g → 1 ≤ g →
    gateRate p n + 1 ≤ B * boost p k * ⌊Real.sqrt g⌋₊ := by
  obtain ⟨b,hb,all⟩ := all_tables p.packetTimeConstant_pos.le
  refine ⟨⌈60*b⌉₊,?_⟩
  intro n k g hk hn hg
  have r : Real.sqrt (2 + ((3*n:ℕ):ℝ)) ≤ 3 * Real.sqrt g := by
    have h : (1:ℝ) ≤ g := by exact_mod_cast hg
    have j : (n:ℝ) ≤ g := by exact_mod_cast hn
    rw [show (3:ℝ) = Real.sqrt 9 by norm_num,← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    push_cast; linarith
  have t := floor_cover (x:=Real.sqrt g) (Real.one_le_sqrt.mpr (by exact_mod_cast hg))
  have u : Real.exp ((p.packetTimeConstant+1)*penalty k) ≤ 2 * (boost p k : ℝ) :=
    floor_cover (Real.one_le_exp (mul_nonneg (by linarith [p.packetTimeConstant_pos]) (penalty_nonneg k)))
  apply (gate_table p n).trans
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 5 * (b * (3 * (2 * (⌊Real.sqrt g⌋₊:ℝ))) * (2 * (boost p k:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (all (3*n) k hk).trans
      have hr := r.trans (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 3))
      gcongr
    _ = 60*b * (boost p k:ℝ) * (⌊Real.sqrt g⌋₊:ℝ) := by ring
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

#print axioms clock
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
