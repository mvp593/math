/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedSolveBound
import AdaptiveWalshFitBothChecks

namespace AdaptiveTape

/-- Uniform dyadic bound on the amplification in the generated solve.
The actual number of repair positions is bounded by the check budget. -/
theorem walshSolveAmplification_le (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (j : ℕ) (hj : j ≤ walshRepairChecks k) :
    let C : ℚ := (1 + walshShiftCount k)^j
    (walshRepairChecks k : ℚ) * (j * (C * ((2:ℚ)^k + 1) * C)) ≤ (2:ℚ)^(8*k) := by
  intro C
  let b := 6 * walshShiftDegree k ^ 2
  let s := walshRepairChecks k
  have hcrit : b*s + 2 + b ≤ k := criterion_of_log_two k hx
  have hb : b ≤ k := by omega
  have hk : 1 ≤ k := by omega
  have hbj : b*j ≤ k := (Nat.mul_le_mul_left b (show j ≤ s from hj)).trans (by omega)
  have hw : (walshShiftCount k : ℚ) = 2^b := by rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hwp : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have hC : C ≤ (2:ℚ)^(2*k) := by
    dsimp only [C]
    rw [hw]
    calc
      _ ≤ ((2:ℚ)^b * 2)^j := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (2:ℚ)^((b+1)*j) := by rw [pow_mul (2:ℚ) (b+1) j, pow_succ (2:ℚ) b]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        have h1 : 1 ≤ b := by
          dsimp [b]
          have hd := two_le_shiftDegree k
          have hp : 0 < walshShiftDegree k ^ 2 := pow_pos (by omega) _
          omega
        have h2 : j ≤ b*j := by simpa using Nat.mul_le_mul_right j h1
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hs : (s:ℚ) ≤ (2:ℚ)^k := by
    calc
      _ ≤ (walshShiftCount k : ℚ) := by exact_mod_cast repairChecks_le_shiftCount k
      _ ≤ _ := hw.le.trans (pow_le_pow_right₀ (by norm_num) hb)
  have hj' : (j:ℚ) ≤ (2:ℚ)^k := (show (j:ℚ) ≤ s by exact_mod_cast hj).trans hs
  have hd : (2:ℚ)^k + 1 ≤ (2:ℚ)^(2*k) := by
    have h1 : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2:ℚ)^(k+1) := by rw [pow_succ]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℚ)^k * ((2:ℚ)^k * ((2:ℚ)^(2*k) * (2:ℚ)^(2*k) * (2:ℚ)^(2*k))) := by
      gcongr
    _ = _ := by
      simp only [← pow_add]
      congr 1
      omega

#print axioms walshSolveAmplification_le
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
