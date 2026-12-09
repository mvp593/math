/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Generated exact certificate for a PROPOSED weighted-cache ledger.
No theorem here asserts that a complete 3SUM program has this runtime.
Log proof technique: Mathlib finite atanh remainder, as in the existing
ternary parameter certificates. No floating-point arithmetic is trusted. -/
noncomputable section
namespace WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

def pi0 : ℝ := (81205593548273811 / 100000000000000000 : ℝ)
def pi1 : ℝ := (7932553934156059 / 50000000000000000 : ℝ)
def pi2 : ℝ := (2929298583414071 / 100000000000000000 : ℝ)
def alpha0 : ℝ := (270343741030703681 / 300000000000000000 : ℝ)
def alpha1 : ℝ := (3340870048235281 / 37500000000000000 : ℝ)
def alpha2 : ℝ := (2929298583414071 / 300000000000000000 : ℝ)
def deficit : ℝ := (460269804621859523 / 34225000000000000000 : ℝ)
def yRoot : ℝ := (124844369752533043 / 125000000000000000 : ℝ)
def zRoot : ℝ := (499056182253069627 / 500000000000000000 : ℝ)
def cutSlope : ℝ := (2790453157178640599 / 10000000000000000 : ℝ)
def dropSlope : ℝ := (460269804621859523 / 25000000000000000 : ℝ)
def targetExponent : ℝ := (2400349260231 / 1250000000000 : ℝ)
theorem positive_parameters :
    0 < pi0 ∧ 0 < pi1 ∧ 0 < pi2 ∧
    0 < yRoot ∧ yRoot < 1 ∧ 0 < zRoot ∧ zRoot < 1 ∧
    0 < cutSlope ∧ 0 < dropSlope := by
  norm_num [pi0, pi1, pi2, yRoot, zRoot, cutSlope, dropSlope]
theorem pi_sum : pi0 + pi1 + pi2 = 1 := by norm_num [pi0, pi1, pi2]
theorem alpha_schedule : alpha0 = pi0 + pi1 / 2 + pi2 / 3 ∧
    alpha1 = pi1 / 2 + pi2 / 3 ∧ alpha2 = pi2 / 3 := by
  norm_num [alpha0, alpha1, alpha2, pi0, pi1, pi2]
theorem cut_drop_schedule : cutSlope + dropSlope = 1369 * pi1 + 2740 * pi2 := by
  norm_num [cutSlope, dropSlope, pi1, pi2]
theorem base_layer_margin : 2740 * (alpha1 + 2 * alpha2) < 2 * cutSlope := by
  norm_num [alpha1, alpha2, cutSlope]
def bankArg : ℝ := 1 + yRoot ^ 1369 + yRoot ^ 2740
def queryArg1 : ℝ := 1 + zRoot ^ 1369
def queryArg2 : ℝ := 1 + zRoot ^ 1371 + zRoot ^ 2740

private theorem log_two_raw :
    (693147180559945309417 / 1000000000000000000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (346573590279972654709 / 500000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 3 : ℝ)| < 1) 25
  have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

private theorem log_pi0_raw :
    (48496112542943571907 / 100000000000000000000 : ℝ) ≤ Real.log (81205593548273811 / 50000000000000000 : ℝ) ∧ Real.log (81205593548273811 / 50000000000000000 : ℝ) ≤ (484961125429435719071 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(31205593548273811 / 131205593548273811 : ℝ)| < 1) 19
  have heq : (1 + (31205593548273811 / 131205593548273811 : ℝ)) / (1 - (31205593548273811 / 131205593548273811 : ℝ)) = (81205593548273811 / 50000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-52046513782627397587 / 250000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-104093027565254795173 / 500000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (81205593548273811 / 50000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (119196789920508577643 / 500000000000000000000 : ℝ) ≤ Real.log (7932553934156059 / 6250000000000000 : ℝ) ∧ Real.log (7932553934156059 / 6250000000000000 : ℝ) ≤ (238393579841017155287 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1682553934156059 / 14182553934156059 : ℝ)| < 1) 13
  have heq : (1 + (1682553934156059 / 14182553934156059 : ℝ)) / (1 - (1682553934156059 / 14182553934156059 : ℝ)) = (7932553934156059 / 6250000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-230130995229852346621 / 125000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-460261990459704693241 / 250000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (7932553934156059 / 6250000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (157118975103905850327 / 250000000000000000000 : ℝ) ≤ Real.log (2929298583414071 / 1562500000000000 : ℝ) ∧ Real.log (2929298583414071 / 1562500000000000 : ℝ) ≤ (628475900415623401309 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1366798583414071 / 4491798583414071 : ℝ)| < 1) 23
  have heq : (1 + (1366798583414071 / 4491798583414071 : ℝ)) / (1 - (1366798583414071 / 4491798583414071 : ℝ)) = (2929298583414071 / 1562500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-4413008978680060569 / 1250000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-3530407182944048455193 / 1000000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (2929298583414071 / 1562500000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (117811794021403034203 / 200000000000000000000 : ℝ) ≤ Real.log (270343741030703681 / 150000000000000000 : ℝ) ∧ Real.log (270343741030703681 / 150000000000000000 : ℝ) ≤ (73632371263376896377 / 125000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(120343741030703681 / 420343741030703681 : ℝ)| < 1) 22
  have heq : (1 + (120343741030703681 / 420343741030703681 : ℝ)) / (1 - (120343741030703681 / 420343741030703681 : ℝ)) = (270343741030703681 / 150000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-104088210452930138403 / 1000000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-104088210452930138401 / 1000000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (270343741030703681 / 150000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (354479055813105656139 / 1000000000000000000000 : ℝ) ≤ Real.log (3340870048235281 / 2343750000000000 : ℝ) ∧ Real.log (3340870048235281 / 2343750000000000 : ℝ) ≤ (17723952790655282807 / 50000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(997120048235281 / 5684620048235281 : ℝ)| < 1) 16
  have heq : (1 + (997120048235281 / 5684620048235281 : ℝ)) / (1 - (997120048235281 / 5684620048235281 : ℝ)) = (3340870048235281 / 2343750000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-2418109666426675581533 / 1000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-302263708303334447691 / 125000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (3340870048235281 / 2343750000000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (22301079230745901933 / 100000000000000000000 : ℝ) ≤ Real.log (2929298583414071 / 2343750000000000 : ℝ) ∧ Real.log (2929298583414071 / 2343750000000000 : ℝ) ≤ (223010792307459019331 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(585548583414071 / 5273048583414071 : ℝ)| < 1) 13
  have heq : (1 + (585548583414071 / 5273048583414071 : ℝ)) / (1 - (585548583414071 / 5273048583414071 : ℝ)) = (2929298583414071 / 2343750000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-1157254867903039536649 / 250000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-1157254867903039536647 / 250000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (2929298583414071 / 2343750000000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (691901362871517230187 / 1000000000000000000000 : ℝ) ≤ Real.log (124844369752533043 / 62500000000000000 : ℝ) ∧ Real.log (124844369752533043 / 62500000000000000 : ℝ) ≤ (172975340717879307547 / 250000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(62344369752533043 / 187344369752533043 : ℝ)| < 1) 25
  have heq : (1 + (62344369752533043 / 187344369752533043 : ℝ)) / (1 - (62344369752533043 / 187344369752533043 : ℝ)) = (124844369752533043 / 62500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-1245817688428079231 / 1000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-1245817688428079229 / 1000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (124844369752533043 / 62500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (172814440309259892539 / 250000000000000000000 : ℝ) ≤ Real.log (499056182253069627 / 250000000000000000 : ℝ) ∧ Real.log (499056182253069627 / 250000000000000000 : ℝ) ≤ (691257761237039570157 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(249056182253069627 / 749056182253069627 : ℝ)| < 1) 25
  have heq : (1 + (249056182253069627 / 749056182253069627 : ℝ)) / (1 - (249056182253069627 / 749056182253069627 : ℝ)) = (499056182253069627 / 250000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-944709661452869631 / 500000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-94470966145286963 / 50000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (499056182253069627 / 250000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_three_raw :
    (202732554054082190989 / 500000000000000000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (405465108108164381979 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 5 : ℝ)| < 1) 17
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = (3 / 2 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_three_bounds :
    (219722457733621938279 / 200000000000000000000 : ℝ) ≤ Real.log ((3 : ℝ)) ∧ Real.log ((3 : ℝ)) ≤ (1098612288668109691397 / 1000000000000000000000 : ℝ) := by
  have h := log_three_raw
  have ht := log_two_raw
  have heq : ((3 : ℝ)) = (3 / 2 : ℝ) * (2 : ℝ) ^ 1 := by norm_num []
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_bankArg_lower_raw :
    (24302006257027957001 / 125000000000000000000 : ℝ) ≤ Real.log ((1214601512876198419 / 1000000000000000000 : ℝ)) ∧ Real.log ((1214601512876198419 / 1000000000000000000 : ℝ)) ≤ (194416050056223656009 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601512876198419 / 2214601512876198419 : ℝ)| < 1) 12
  have heq : (1 + (214601512876198419 / 2214601512876198419 : ℝ)) / (1 - (214601512876198419 / 2214601512876198419 : ℝ)) = ((1214601512876198419 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (24302006257027957001 / 125000000000000000000 : ℝ) ≤ Real.log (((1214601512876198419 / 1000000000000000000 : ℝ))) ∧ Real.log (((1214601512876198419 / 1000000000000000000 : ℝ))) ≤ (194416050056223656009 / 1000000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (194416050056223676591 / 1000000000000000000000 : ℝ) ≤ Real.log ((303650378219049611 / 250000000000000000 : ℝ)) ∧ Real.log ((303650378219049611 / 250000000000000000 : ℝ)) ≤ (12151003128513979787 / 62500000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(53650378219049611 / 553650378219049611 : ℝ)| < 1) 12
  have heq : (1 + (53650378219049611 / 553650378219049611 : ℝ)) / (1 - (53650378219049611 / 553650378219049611 : ℝ)) = ((303650378219049611 / 250000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (194416050056223676591 / 1000000000000000000000 : ℝ) ≤ Real.log (((303650378219049611 / 250000000000000000 : ℝ))) ∧ Real.log (((303650378219049611 / 250000000000000000 : ℝ))) ≤ (12151003128513979787 / 62500000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (24302006257027957001 / 125000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (12151003128513979787 / 62500000000000000000 : ℝ) := by
  have hp : (1214601512876198419 / 1000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (303650378219049611 / 250000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1214601512876198419 / 1000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1214601512876198419 / 1000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (72575893387286850399 / 1000000000000000000000 : ℝ) ≤ Real.log ((1075274409210725071 / 1000000000000000000 : ℝ)) ∧ Real.log ((1075274409210725071 / 1000000000000000000 : ℝ)) ≤ (90719866734108563 / 1250000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274409210725071 / 2075274409210725071 : ℝ)| < 1) 8
  have heq : (1 + (75274409210725071 / 2075274409210725071 : ℝ)) / (1 - (75274409210725071 / 2075274409210725071 : ℝ)) = ((1075274409210725071 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (72575893387286850399 / 1000000000000000000000 : ℝ) ≤ Real.log (((1075274409210725071 / 1000000000000000000 : ℝ))) ∧ Real.log (((1075274409210725071 / 1000000000000000000 : ℝ))) ≤ (90719866734108563 / 1250000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (72575893387286870859 / 1000000000000000000000 : ℝ) ≤ Real.log ((1075274409210725093 / 1000000000000000000 : ℝ)) ∧ Real.log ((1075274409210725093 / 1000000000000000000 : ℝ)) ≤ (3628794669364343543 / 50000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274409210725093 / 2075274409210725093 : ℝ)| < 1) 8
  have heq : (1 + (75274409210725093 / 2075274409210725093 : ℝ)) / (1 - (75274409210725093 / 2075274409210725093 : ℝ)) = ((1075274409210725093 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (72575893387286870859 / 1000000000000000000000 : ℝ) ≤ Real.log (((1075274409210725093 / 1000000000000000000 : ℝ))) ∧ Real.log (((1075274409210725093 / 1000000000000000000 : ℝ))) ≤ (3628794669364343543 / 50000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (72575893387286850399 / 1000000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (3628794669364343543 / 50000000000000000000 : ℝ) := by
  have hp : (1075274409210725071 / 1000000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (1075274409210725093 / 1000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1075274409210725071 / 1000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1075274409210725071 / 1000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (9693645721662103309 / 125000000000000000000 : ℝ) ≤ Real.log ((540317680712841081 / 500000000000000000 : ℝ)) ∧ Real.log ((540317680712841081 / 500000000000000000 : ℝ)) ≤ (77549165773296826473 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(40317680712841081 / 1040317680712841081 : ℝ)| < 1) 9
  have heq : (1 + (40317680712841081 / 1040317680712841081 : ℝ)) / (1 - (40317680712841081 / 1040317680712841081 : ℝ)) = ((540317680712841081 / 500000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (9693645721662103309 / 125000000000000000000 : ℝ) ≤ Real.log (((540317680712841081 / 500000000000000000 : ℝ))) ∧ Real.log (((540317680712841081 / 500000000000000000 : ℝ))) ≤ (77549165773296826473 / 1000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (77549165773296846831 / 1000000000000000000000 : ℝ) ≤ Real.log ((135079420178210273 / 125000000000000000 : ℝ)) ∧ Real.log ((135079420178210273 / 125000000000000000 : ℝ)) ≤ (4846822860831052927 / 62500000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(10079420178210273 / 260079420178210273 : ℝ)| < 1) 9
  have heq : (1 + (10079420178210273 / 260079420178210273 : ℝ)) / (1 - (10079420178210273 / 260079420178210273 : ℝ)) = ((135079420178210273 / 125000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (77549165773296846831 / 1000000000000000000000 : ℝ) ≤ Real.log (((135079420178210273 / 125000000000000000 : ℝ))) ∧ Real.log (((135079420178210273 / 125000000000000000 : ℝ))) ≤ (4846822860831052927 / 62500000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (9693645721662103309 / 125000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (4846822860831052927 / 62500000000000000000 : ℝ) := by
  have hp : (540317680712841081 / 500000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (135079420178210273 / 125000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (540317680712841081 / 500000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (540317680712841081 / 500000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (564559134405285793 / 1000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (282279567202642897 / 500000000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (177213496091884451 / 500000000000000000 : ℝ) ≤ An ∧ An ≤ (354426992183768903 / 1000000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (4442193190348979 / 31250000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (142150182091167329 / 1000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (542055640250536623 / 1000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (108411128050107329 / 200000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (24285798445417251 / 500000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (48571596890834507 / 1000000000000000000 : ℝ) := by
  have hqueryArg1 := log_queryArg1_bounds
  have hqueryArg2 := log_queryArg2_bounds
  have hzRoot := log_zRoot_bounds
  norm_num [Qn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

theorem Hn_pos : 0 < Hn := by linarith [Hn_bounds.1]
theorem numerator_bounds :
    2 * Bn < targetExponent * Hn ∧
    2 * Hn - Gn + 2 * Qn < targetExponent * Hn ∧
    2 * An < targetExponent * Hn ∧
    Hn + Gn < targetExponent * Hn ∧
    2 * Hn - Gn < targetExponent * Hn := by
  obtain ⟨hH0, hH1⟩ := Hn_bounds
  obtain ⟨hA0, hA1⟩ := An_bounds
  obtain ⟨hG0, hG1⟩ := Gn_bounds
  obtain ⟨hB0, hB1⟩ := Bn_bounds
  obtain ⟨hQ0, hQ1⟩ := Qn_bounds
  norm_num [targetExponent] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

def proposedLedger : List ℝ :=
  [2 * Bn / Hn, (2 * Hn - Gn + 2 * Qn) / Hn,
   2 * An / Hn, (Hn + Gn) / Hn, (2 * Hn - Gn) / Hn, 1]
theorem proposed_ledger_lt_target : ∀ t ∈ proposedLedger, t < targetExponent := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := numerator_bounds
  intro t ht
  simp only [proposedLedger, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (div_lt_iff₀ Hn_pos).2 h1
  · exact (div_lt_iff₀ Hn_pos).2 h2
  · exact (div_lt_iff₀ Hn_pos).2 h3
  · exact (div_lt_iff₀ Hn_pos).2 h4
  · exact (div_lt_iff₀ Hn_pos).2 h5
  · norm_num [targetExponent]

theorem target_lt_record : targetExponent <
    (4800698571997281331 / 2500000000000000000 : ℝ) := by norm_num [targetExponent]
theorem target_lt_submitted : targetExponent < (96013971 / 50000000 : ℝ) := by norm_num [targetExponent]
#print axioms proposed_ledger_lt_target
#print axioms target_lt_record
end WeightedCacheParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
