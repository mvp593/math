/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.MachineTarget
import IntegerFactoring.FactoringSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace IntegerFactoring

open Computability Filter Turing

/-- The natural-log scale in the upstream two-thirds charge bound. -/
noncomputable def twoThirdsScale (n : ℕ) : ℝ :=
  Real.log n ^ ((2 : ℝ) / 3) * Real.log (Real.log n) ^ ((1 : ℝ) / 3)

private theorem eventually_log_ge (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a)

private theorem tendsto_size : Tendsto Nat.size atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  exact ⟨2 ^ k, fun n hn => ((Nat.lt_size).mpr hn).le⟩

private theorem log_value_le_size (n : ℕ) (hn : 0 < n) : Real.log n ≤ (n.size : ℝ) := by
  have hcast : (n : ℝ) ≤ (2 : ℝ) ^ n.size := by
    exact_mod_cast (Nat.lt_size_self n).le
  have hlogtwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    Real.log n ≤ Real.log ((2 : ℝ) ^ n.size) := Real.log_le_log (Nat.cast_pos.mpr hn) hcast
    _ = (n.size : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (n.size : ℝ) * 1 := mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg _)
    _ = (n.size : ℝ) := mul_one _

/-- Convert the two-thirds logarithmic step bound for a TM2 machine to the board's
rate in the input bit length. -/
theorem twoThirds_of_logarithmic_steps (M : TM2Computable encodeNat encodeNat Nat.minFac)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (C : ℝ) (hC : 0 ≤ C)
    (htime : ∀ᶠ n : ℕ in atTop, ((M.outputsFun n).steps : ℝ) ≤
      Real.exp (C * twoThirdsScale n)) :
    TwoThirdsBound := by
  apply twoThirds_of_pointwise_steps M hfin (C / Real.log 2)
  intro ε hε
  have hgrowth := ((isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop.comp tendsto_size)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [htime, hgrowth, eventually_log_ge 1, eventually_ge_atTop (1 : ℕ)]
    with n htime hsmall hlog hn
  have hb : (0 : ℝ) < n.size := Nat.cast_pos.mpr (Nat.size_pos.mpr (Nat.succ_le_iff.mp hn))
  have hwidth := log_value_le_size n (Nat.succ_le_iff.mp hn)
  have hlogpos : 0 < Real.log n := zero_lt_one.trans_le hlog
  have hloglog : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlog
  have hsmall' : Real.log (n.size : ℝ) ^ ((1 : ℝ) / 3) ≤ (n.size : ℝ) ^ ε := by
    exact (le_abs_self _).trans (by
      simpa only [Function.comp_apply, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hb.le ε)] using hsmall)
  have hscale : twoThirdsScale n ≤ (n.size : ℝ) ^ ((2 : ℝ) / 3 + ε) := by
    rw [twoThirdsScale, Real.rpow_add hb]
    exact mul_le_mul
      (Real.rpow_le_rpow hlogpos.le hwidth (by norm_num))
      ((Real.rpow_le_rpow hloglog (Real.log_le_log hlogpos hwidth) (by norm_num)).trans hsmall')
      (Real.rpow_nonneg hloglog _)
      (Real.rpow_nonneg hb.le _)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine htime.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
    mul_comm (Real.log 2) (C / Real.log 2), div_mul_cancel₀ C htwo.ne']
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hscale hC)

/-- A fixed polynomial overhead in an accounted bit charge preserves the score.
The overhead premise is an inequality about actual halting computation witnesses. -/
theorem twoThirds_of_polynomial_simulation (M : TM2Computable encodeNat encodeNat Nat.minFac)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (charge : ℕ → ℕ)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (d : ℕ)
    (hcharge : ∀ᶠ n : ℕ in atTop, (charge n : ℝ) ≤ Real.exp (A * twoThirdsScale n))
    (hsim : ∀ᶠ n : ℕ in atTop, ((M.outputsFun n).steps : ℝ) ≤ D * ((charge n : ℝ) + 1) ^ d) :
    TwoThirdsBound := by
  apply twoThirds_of_logarithmic_steps M hfin (D + (A + 1) * d) (by positivity)
  filter_upwards [hcharge, hsim, eventually_log_ge (Real.exp 1)] with n hcharge hsim hlog
  let S := twoThirdsScale n
  have hone := (Real.add_one_le_exp 1)
  have hlog₁ : 1 ≤ Real.log n := (by norm_num : (1 : ℝ) ≤ 1 + 1).trans (hone.trans hlog)
  have hlog₂ : 1 ≤ Real.log (Real.log n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog
  have hS : 1 ≤ S := by
    dsimp only [S, twoThirdsScale]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hlog₁ (by norm_num)) (Real.one_le_rpow hlog₂ (by norm_num))
  have hbase : 1 ≤ Real.exp (A * S) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonneg hA (zero_le_one.trans hS)
  have hexpS : 2 ≤ Real.exp S := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ S + 1 := add_le_add hS (le_refl 1)
      _ ≤ Real.exp S := Real.add_one_le_exp _
  have htotal : (charge n : ℝ) + 1 ≤ Real.exp ((A + 1) * S) := by
    calc
      (charge n : ℝ) + 1 ≤ Real.exp (A * S) + Real.exp (A * S) := add_le_add hcharge hbase
      _ = 2 * Real.exp (A * S) := (two_mul _).symm
      _ ≤ Real.exp S * Real.exp (A * S) :=
        mul_le_mul_of_nonneg_right hexpS (Real.exp_pos _).le
      _ = Real.exp ((A + 1) * S) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hDexp : D ≤ Real.exp (D * S) := by
    calc
      D = D * 1 := (mul_one _).symm
      _ ≤ D * S := mul_le_mul_of_nonneg_left hS hD
      _ ≤ D * S + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (D * S) := Real.add_one_le_exp _
  refine hsim.trans ?_
  calc
    D * ((charge n : ℝ) + 1) ^ d ≤ Real.exp (D * S) * Real.exp ((A + 1) * S) ^ d := by
      exact mul_le_mul hDexp (pow_le_pow_left₀ (by positivity) htotal _) (by positivity)
        (Real.exp_pos _).le
    _ = Real.exp ((D + (A + 1) * d) * S) := by
      rw [← Real.rpow_natCast _ d, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring

theorem factoringScale_le_rpow (bits : Nat) :
    (factoringScale bits : ℝ) ≤ (bits : ℝ) ^ ((2 : ℝ) / 3) * (factoringLog bits : ℝ) ^ ((1 : ℝ) / 3) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0) (by positivity)
  have hb : ((bits : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : Nat) = (bits : ℝ) ^ (2 : Nat) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num [Real.rpow_two]
  have hz : ((factoringLog bits : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : Nat) = (factoringLog bits : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [mul_pow, hb, hz]
  exact_mod_cast factoringScale_cubed_le bits

private theorem factoringLog_le_log {bits : Nat} (hb : 2 ≤ bits) :
    (factoringLog bits : ℝ) ≤ (2 / Real.log 2) * Real.log (bits : ℝ) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbq : (2 : ℝ) ≤ bits := by exact_mod_cast hb
  have hpow : (2 : ℝ) ^ bits.log2 ≤ bits := by
    exact_mod_cast Nat.log2_self_le (n := bits) (by omega)
  have hlo := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlo
  have hcast : (bits.log2 : ℝ) ≤ Real.log (bits : ℝ) / Real.log 2 :=
    (le_div_iff₀ htwo).mpr hlo
  have hone : (1 : ℝ) ≤ Real.log (bits : ℝ) / Real.log 2 :=
    (le_div_iff₀ htwo).mpr (by simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hbq)
  rw [factoringLog, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ Real.log (bits : ℝ) / Real.log 2 + Real.log (bits : ℝ) / Real.log 2 := add_le_add hcast hone
    _ = _ := by ring

private theorem factoringScale_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      (factoringScale b : ℝ) ≤ (2 / Real.log 2) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ((2 : ℝ) / 3 + ε) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) hε).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hsmall, eventually_ge_atTop (2 : Nat)] with b hn hb
  have hbq : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : (0 : ℝ) < b := by linarith
  have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ 2 / Real.log 2 := div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
  have hslow : Real.log (b : ℝ) ^ ((1 : ℝ) / 3) ≤ (b : ℝ) ^ ε := by
    exact (le_abs_self _).trans (by
      simpa only [Function.comp_apply, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbp.le ε)] using hn)
  have hlogpow := Real.rpow_le_rpow (Nat.cast_nonneg (factoringLog b)) (factoringLog_le_log hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow hc hlog] at hlogpow
  calc
    (factoringScale b : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) * (factoringLog b : ℝ) ^ ((1 : ℝ) / 3) :=
      factoringScale_le_rpow b
    _ ≤ (b : ℝ) ^ ((2 : ℝ) / 3) * ((2 / Real.log 2) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ε) := by
      exact mul_le_mul_of_nonneg_left
        (hlogpow.trans (mul_le_mul_of_nonneg_left hslow (Real.rpow_nonneg hc _))) (Real.rpow_nonneg hbp.le _)
    _ = _ := by rw [Real.rpow_add hbp]; ac_rfl

/-- A bound in the executable schedule's integer scale yields the requested
two-thirds exponent for the actual halting computations. -/
theorem twoThirds_of_schedule_steps (M : TM2Computable encodeNat encodeNat Nat.minFac)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (C : ℝ) (hC : 0 ≤ C)
    (htime : ∀ᶠ n : ℕ in atTop, ((M.outputsFun n).steps : ℝ) ≤
      (2 : ℝ) ^ (C * (factoringScale n.size : ℝ))) : TwoThirdsBound := by
  apply twoThirds_of_pointwise_steps M hfin (C * (2 / Real.log 2) ^ ((1 : ℝ) / 3))
  intro ε hε
  filter_upwards [htime, tendsto_size.eventually (factoringScale_eventually_le hε)] with n ht hs
  refine ht.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hC

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
