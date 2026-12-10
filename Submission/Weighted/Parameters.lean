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

def pi0 : ℝ := (81205593330915811 / 100000000000000000 : ℝ)
def pi1 : ℝ := (7932554220084259 / 50000000000000000 : ℝ)
def pi2 : ℝ := (2929298228915671 / 100000000000000000 : ℝ)
def alpha0 : ℝ := (270343740881915881 / 300000000000000000 : ℝ)
def alpha1 : ℝ := (417608763893257 / 4687500000000000 : ℝ)
def alpha2 : ℝ := (2929298228915671 / 300000000000000000 : ℝ)
def deficit : ℝ := (5523237654151634227 / 410700000000000000000 : ℝ)
def yRoot : ℝ := (124844369752533043 / 125000000000000000 : ℝ)
def zRoot : ℝ := (499056182253069627 / 500000000000000000 : ℝ)
def cutSlope : ℝ := (83713594151307284819 / 300000000000000000 : ℝ)
def dropSlope : ℝ := (5523237654151634227 / 300000000000000000 : ℝ)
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
    (346573590279972654708616060729 / 500000000000000000000000000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (693147180559945309417232121459 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 3 : ℝ)| < 1) 36
  have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

private theorem log_pi0_raw :
    (121240280688199359615357747319 / 250000000000000000000000000000 : ℝ) ≤ Real.log (81205593330915811 / 50000000000000000 : ℝ) ∧ Real.log (81205593330915811 / 50000000000000000 : ℝ) ≤ (484961122752797438461430989277 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(31205593330915811 / 131205593330915811 : ℝ)| < 1) 27
  have heq : (1 + (31205593330915811 / 131205593330915811 : ℝ)) / (1 - (31205593330915811 / 131205593330915811 : ℝ)) = (81205593330915811 / 50000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-208186057807147870955801132183 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-208186057807147870955801132181 / 1000000000000000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (81205593330915811 / 50000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (238393615885927435154765637831 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (7932554220084259 / 6250000000000000 : ℝ) ∧ Real.log (7932554220084259 / 6250000000000000 : ℝ) ≤ (29799201985740929394345704729 / 125000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1682554220084259 / 14182554220084259 : ℝ)| < 1) 18
  have heq : (1 + (1682554220084259 / 14182554220084259 : ℝ)) / (1 - (1682554220084259 / 14182554220084259 : ℝ)) = (7932554220084259 / 6250000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-920523962896954246548465363273 / 500000000000000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-920523962896954246548465363271 / 500000000000000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (7932554220084259 / 6250000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (628475779397430357561810372763 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (2929298228915671 / 1562500000000000 : ℝ) ∧ Real.log (2929298228915671 / 1562500000000000 : ℝ) ≤ (157118944849357589390452593191 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1366798228915671 / 4491798228915671 : ℝ)| < 1) 33
  have heq : (1 + (1366798228915671 / 4491798228915671 : ℝ)) / (1 - (1366798228915671 / 4491798228915671 : ℝ)) = (2929298228915671 / 1562500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-3530407303962241498941582355991 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-220650456497640093683848897249 / 62500000000000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (2929298228915671 / 1562500000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (589058969556649923151464585851 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (270343740881915881 / 150000000000000000 : ℝ) ∧ Real.log (270343740881915881 / 150000000000000000 : ℝ) ≤ (147264742389162480787866146463 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(120343740881915881 / 420343740881915881 : ℝ)| < 1) 31
  have heq : (1 + (120343740881915881 / 420343740881915881 : ℝ)) / (1 - (120343740881915881 / 420343740881915881 : ℝ)) = (270343740881915881 / 150000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-13011026375411923283220941951 / 125000000000000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-52044105501647693132883767803 / 500000000000000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (270343740881915881 / 150000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (17723953732188079643890531887 / 50000000000000000000000000000 : ℝ) ≤ Real.log (417608763893257 / 292968750000000 : ℝ) ∧ Real.log (417608763893257 / 292968750000000 : ℝ) ≤ (354479074643761592877810637741 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(124640013893257 / 710577513893257 : ℝ)| < 1) 22
  have heq : (1 + (124640013893257 / 710577513893257 : ℝ)) / (1 - (124640013893257 / 710577513893257 : ℝ)) = (417608763893257 / 292968750000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-75565926487375613899722432753 / 31250000000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-2418109647596019644791117848091 / 1000000000000000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (417608763893257 / 292968750000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (223010671289265975583797257299 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (2929298228915671 / 2343750000000000 : ℝ) ∧ Real.log (2929298228915671 / 2343750000000000 : ℝ) ≤ (2230106712892659755837972573 / 10000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(585548228915671 / 5273048228915671 : ℝ)| < 1) 18
  have heq : (1 + (585548228915671 / 5273048228915671 : ℝ)) / (1 - (585548228915671 / 5273048228915671 : ℝ)) = (2929298228915671 / 2343750000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-2314509796315175595168413796457 / 500000000000000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-2314509796315175595168413796453 / 500000000000000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (2929298228915671 / 2343750000000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (138380272574303446037495835281 / 200000000000000000000000000000 : ℝ) ≤ Real.log (124844369752533043 / 62500000000000000 : ℝ) ∧ Real.log (124844369752533043 / 62500000000000000 : ℝ) ≤ (345950681435758615093739588203 / 500000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(62344369752533043 / 187344369752533043 : ℝ)| < 1) 36
  have heq : (1 + (62344369752533043 / 187344369752533043 : ℝ)) / (1 - (62344369752533043 / 187344369752533043 : ℝ)) = (124844369752533043 / 62500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-622908844214039614876472527 / 500000000000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-311454422107019807438236263 / 250000000000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (124844369752533043 / 62500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (138251552247407914031278196999 / 200000000000000000000000000000 : ℝ) ≤ Real.log (499056182253069627 / 250000000000000000 : ℝ) ∧ Real.log (499056182253069627 / 250000000000000000 : ℝ) ≤ (172814440309259892539097746249 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(249056182253069627 / 749056182253069627 : ℝ)| < 1) 36
  have heq : (1 + (249056182253069627 / 749056182253069627 : ℝ)) / (1 - (249056182253069627 / 749056182253069627 : ℝ)) = (499056182253069627 / 250000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-118088707681608703802571029 / 62500000000000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-944709661452869630420568231 / 500000000000000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (499056182253069627 / 250000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_three_raw :
    (50683138513520547747251639433 / 125000000000000000000000000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (81093021621632876395602623093 / 200000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 5 : ℝ)| < 1) 24
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = (3 / 2 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_three_bounds :
    (549306144334054845697622618461 / 500000000000000000000000000000 : ℝ) ≤ Real.log ((3 : ℝ)) ∧ Real.log ((3 : ℝ)) ≤ (274653072167027422848811309231 / 250000000000000000000000000000 : ℝ) := by
  have h := log_three_raw
  have ht := log_two_raw
  have heq : ((3 : ℝ)) = (3 / 2 : ℝ) * (2 : ℝ) ^ 1 := by norm_num []
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_bankArg_lower_raw :
    (97208025028111833153757196451 / 500000000000000000000000000000 : ℝ) ≤ Real.log ((1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ)) ∧ Real.log ((1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ)) ≤ (194416050056223666307514392903 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601512876198431509643215757 / 2214601512876198431509643215757 : ℝ)| < 1) 17
  have heq : (1 + (214601512876198431509643215757 / 2214601512876198431509643215757 : ℝ)) / (1 - (214601512876198431509643215757 / 2214601512876198431509643215757 : ℝ)) = ((1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (97208025028111833153757196451 / 500000000000000000000000000000 : ℝ) ≤ Real.log (((1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ))) ∧ Real.log (((1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ))) ≤ (194416050056223666307514392903 / 1000000000000000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (194416050056223666307514392923 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ)) ∧ Real.log ((1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ)) ≤ (48604012514055916576878598231 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601512876198431509643215783 / 2214601512876198431509643215783 : ℝ)| < 1) 17
  have heq : (1 + (214601512876198431509643215783 / 2214601512876198431509643215783 : ℝ)) / (1 - (214601512876198431509643215783 / 2214601512876198431509643215783 : ℝ)) = ((1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (194416050056223666307514392923 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ))) ∧ Real.log (((1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ))) ≤ (48604012514055916576878598231 / 250000000000000000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (97208025028111833153757196451 / 500000000000000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (48604012514055916576878598231 / 250000000000000000000000000000 : ℝ) := by
  have hp : (1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (1214601512876198431509643215783 / 1000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1214601512876198431509643215757 / 1000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (72575893387286860735759686581 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ)) ∧ Real.log ((1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ)) ≤ (36287946693643430367879843291 / 500000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274409210725082114398749803 / 2075274409210725082114398749803 : ℝ)| < 1) 12
  have heq : (1 + (75274409210725082114398749803 / 2075274409210725082114398749803 : ℝ)) / (1 - (75274409210725082114398749803 / 2075274409210725082114398749803 : ℝ)) = ((1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (72575893387286860735759686581 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ))) ∧ Real.log (((1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ))) ≤ (36287946693643430367879843291 / 500000000000000000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (72575893387286860735759686601 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((43010976368429003284575949993 / 40000000000000000000000000000 : ℝ)) ∧ Real.log ((43010976368429003284575949993 / 40000000000000000000000000000 : ℝ)) ≤ (36287946693643430367879843301 / 500000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(3010976368429003284575949993 / 83010976368429003284575949993 : ℝ)| < 1) 12
  have heq : (1 + (3010976368429003284575949993 / 83010976368429003284575949993 : ℝ)) / (1 - (3010976368429003284575949993 / 83010976368429003284575949993 : ℝ)) = ((43010976368429003284575949993 / 40000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (72575893387286860735759686601 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((43010976368429003284575949993 / 40000000000000000000000000000 : ℝ))) ∧ Real.log (((43010976368429003284575949993 / 40000000000000000000000000000 : ℝ))) ≤ (36287946693643430367879843301 / 500000000000000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (72575893387286860735759686581 / 1000000000000000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (36287946693643430367879843301 / 500000000000000000000000000000 : ℝ) := by
  have hp : (1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (43010976368429003284575949993 / 40000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1075274409210725082114398749803 / 1000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (77549165773296836718943532889 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((540317680712841086536202141921 / 500000000000000000000000000000 : ℝ)) ∧ Real.log ((540317680712841086536202141921 / 500000000000000000000000000000 : ℝ)) ≤ (7754916577329683671894353289 / 100000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(40317680712841086536202141921 / 1040317680712841086536202141921 : ℝ)| < 1) 12
  have heq : (1 + (40317680712841086536202141921 / 1040317680712841086536202141921 : ℝ)) / (1 - (40317680712841086536202141921 / 1040317680712841086536202141921 : ℝ)) = ((540317680712841086536202141921 / 500000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (77549165773296836718943532889 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((540317680712841086536202141921 / 500000000000000000000000000000 : ℝ))) ∧ Real.log (((540317680712841086536202141921 / 500000000000000000000000000000 : ℝ))) ≤ (7754916577329683671894353289 / 100000000000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (77549165773296836718943532911 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((216127072285136434614480856773 / 200000000000000000000000000000 : ℝ)) ∧ Real.log ((216127072285136434614480856773 / 200000000000000000000000000000 : ℝ)) ≤ (4846822860831052294933970807 / 62500000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(16127072285136434614480856773 / 416127072285136434614480856773 : ℝ)| < 1) 12
  have heq : (1 + (16127072285136434614480856773 / 416127072285136434614480856773 : ℝ)) / (1 - (16127072285136434614480856773 / 416127072285136434614480856773 : ℝ)) = ((216127072285136434614480856773 / 200000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (77549165773296836718943532911 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((216127072285136434614480856773 / 200000000000000000000000000000 : ℝ))) ∧ Real.log (((216127072285136434614480856773 / 200000000000000000000000000000 : ℝ))) ≤ (4846822860831052294933970807 / 62500000000000000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (77549165773296836718943532889 / 1000000000000000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (4846822860831052294933970807 / 62500000000000000000000000000 : ℝ) := by
  have hp : (540317680712841086536202141921 / 500000000000000000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (216127072285136434614480856773 / 200000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (540317680712841086536202141921 / 500000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (540317680712841086536202141921 / 500000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (564559131965690046947613130287 / 1000000000000000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (564559131965690046947613130291 / 1000000000000000000000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (70885398143776545072745529161 / 200000000000000000000000000000 : ℝ) ≤ An ∧ An ≤ (22151686919930170335232977863 / 62500000000000000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (71075091080205428215190385323 / 500000000000000000000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (142150182160410856430380770647 / 1000000000000000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (542055637908183715157202215571 / 1000000000000000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (67756954738522964394650277019 / 125000000000000000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (3035724813918693526219150497 / 62500000000000000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (48571597022699096419506407993 / 1000000000000000000000000000000 : ℝ) := by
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
