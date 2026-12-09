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

def pi0 : ℝ := (507534959676709 / 625000000000000 : ℝ)
def pi1 : ℝ := (793255393415609 / 5000000000000000 : ℝ)
def pi2 : ℝ := (146464929170719 / 5000000000000000 : ℝ)
def alpha0 : ℝ := (27034374103070297 / 30000000000000000 : ℝ)
def alpha1 : ℝ := (534539207717653 / 6000000000000000 : ℝ)
def alpha2 : ℝ := (146464929170719 / 15000000000000000 : ℝ)
def deficit : ℝ := (184107921848749529 / 13690000000000000000 : ℝ)
def yRoot : ℝ := (499377479011554667 / 500000000000000000 : ℝ)
def zRoot : ℝ := (62382022778688207 / 62500000000000000 : ℝ)
def cutSlope : ℝ := (2790453157178728033 / 10000000000000000 : ℝ)
def dropSlope : ℝ := (184107921848749529 / 10000000000000000 : ℝ)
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
    (484961125429431150419 / 1000000000000000000000 : ℝ) ≤ Real.log (507534959676709 / 312500000000000 : ℝ) ∧ Real.log (507534959676709 / 312500000000000 : ℝ) ≤ (24248056271471557521 / 50000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(195034959676709 / 820034959676709 : ℝ)| < 1) 19
  have heq : (1 + (195034959676709 / 820034959676709 : ℝ)) / (1 - (195034959676709 / 820034959676709 : ℝ)) = (507534959676709 / 312500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-208186055130514158999 / 1000000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-208186055130514158997 / 1000000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (507534959676709 / 312500000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (238393579841021063233 / 1000000000000000000000 : ℝ) ≤ Real.log (793255393415609 / 625000000000000 : ℝ) ∧ Real.log (793255393415609 / 625000000000000 : ℝ) ≤ (119196789920510531617 / 500000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(168255393415609 / 1418255393415609 : ℝ)| < 1) 13
  have heq : (1 + (168255393415609 / 1418255393415609 : ℝ)) / (1 - (168255393415609 / 1418255393415609 : ℝ)) = (793255393415609 / 625000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-1841047961838814865021 / 1000000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-1841047961838814865017 / 1000000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (793255393415609 / 625000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (628475900415728887311 / 1000000000000000000000 : ℝ) ≤ Real.log (146464929170719 / 78125000000000 : ℝ) ∧ Real.log (146464929170719 / 78125000000000 : ℝ) ≤ (39279743775983055457 / 62500000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(68339929170719 / 224589929170719 : ℝ)| < 1) 23
  have heq : (1 + (68339929170719 / 224589929170719 : ℝ)) / (1 - (68339929170719 / 224589929170719 : ℝ)) = (146464929170719 / 78125000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-3530407182943942969197 / 1000000000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-353040718294394296919 / 100000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (146464929170719 / 78125000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (58905897010701254103 / 100000000000000000000 : ℝ) ≤ Real.log (27034374103070297 / 15000000000000000 : ℝ) ∧ Real.log (27034374103070297 / 15000000000000000 : ℝ) ≤ (589058970107012541031 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(12034374103070297 / 42034374103070297 : ℝ)| < 1) 22
  have heq : (1 + (12034374103070297 / 42034374103070297 : ℝ)) / (1 - (12034374103070297 / 42034374103070297 : ℝ)) = (27034374103070297 / 15000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-26022052613233192097 / 250000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-52044105226466384193 / 500000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (27034374103070297 / 15000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (354479055813120697131 / 1000000000000000000000 : ℝ) ≤ Real.log (534539207717653 / 375000000000000 : ℝ) ∧ Real.log (534539207717653 / 375000000000000 : ℝ) ≤ (88619763953280174283 / 250000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(159539207717653 / 909539207717653 : ℝ)| < 1) 16
  have heq : (1 + (159539207717653 / 909539207717653 : ℝ)) / (1 - (159539207717653 / 909539207717653 : ℝ)) = (534539207717653 / 375000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-2418109666426660540541 / 1000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-302263708303332567567 / 125000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (534539207717653 / 375000000000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (223010792307564505333 / 1000000000000000000000 : ℝ) ≤ Real.log (146464929170719 / 117187500000000 : ℝ) ∧ Real.log (146464929170719 / 117187500000000 : ℝ) ≤ (111505396153782252667 / 500000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(29277429170719 / 263652429170719 : ℝ)| < 1) 13
  have heq : (1 + (29277429170719 / 263652429170719 : ℝ)) / (1 - (29277429170719 / 263652429170719 : ℝ)) = (146464929170719 / 117187500000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-4629019471612052660593 / 1000000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-925803894322410532117 / 200000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (146464929170719 / 117187500000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (138380272574873153347 / 200000000000000000000 : ℝ) ≤ Real.log (499377479011554667 / 250000000000000000 : ℝ) ∧ Real.log (499377479011554667 / 250000000000000000 : ℝ) ≤ (43243835179647860421 / 62500000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(249377479011554667 / 749377479011554667 : ℝ)| < 1) 25
  have heq : (1 + (249377479011554667 / 749377479011554667 : ℝ)) / (1 - (249377479011554667 / 749377479011554667 : ℝ)) = (499377479011554667 / 250000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-1245817685579542683 / 1000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-1245817685579542681 / 1000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (499377479011554667 / 250000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (43203610074363906221 / 62500000000000000000 : ℝ) ≤ Real.log (62382022778688207 / 31250000000000000 : ℝ) ∧ Real.log (62382022778688207 / 31250000000000000 : ℝ) ≤ (691257761189822499537 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(31132022778688207 / 93632022778688207 : ℝ)| < 1) 25
  have heq : (1 + (31132022778688207 / 93632022778688207 : ℝ)) / (1 - (31132022778688207 / 93632022778688207 : ℝ)) = (62382022778688207 / 31250000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-944709685061404941 / 500000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-47235484253070247 / 25000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (62382022778688207 / 31250000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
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
    (48604012712773607291 / 250000000000000000000 : ℝ) ≤ Real.log ((1214601513841649663 / 1000000000000000000 : ℝ)) ∧ Real.log ((1214601513841649663 / 1000000000000000000 : ℝ)) ≤ (38883210170218885833 / 200000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601513841649663 / 2214601513841649663 : ℝ)| < 1) 12
  have heq : (1 + (214601513841649663 / 2214601513841649663 : ℝ)) / (1 - (214601513841649663 / 2214601513841649663 : ℝ)) = ((1214601513841649663 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (48604012712773607291 / 250000000000000000000 : ℝ) ≤ Real.log (((1214601513841649663 / 1000000000000000000 : ℝ))) ∧ Real.log (((1214601513841649663 / 1000000000000000000 : ℝ))) ≤ (38883210170218885833 / 200000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (19441605085109445057 / 100000000000000000000 : ℝ) ≤ Real.log ((1214601513841649689 / 1000000000000000000 : ℝ)) ∧ Real.log ((1214601513841649689 / 1000000000000000000 : ℝ)) ≤ (194416050851094450571 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601513841649689 / 2214601513841649689 : ℝ)| < 1) 12
  have heq : (1 + (214601513841649689 / 2214601513841649689 : ℝ)) / (1 - (214601513841649689 / 2214601513841649689 : ℝ)) = ((1214601513841649689 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (19441605085109445057 / 100000000000000000000 : ℝ) ≤ Real.log (((1214601513841649689 / 1000000000000000000 : ℝ))) ∧ Real.log (((1214601513841649689 / 1000000000000000000 : ℝ))) ≤ (194416050851094450571 / 1000000000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (48604012712773607291 / 250000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (194416050851094450571 / 1000000000000000000000 : ℝ) := by
  have hp : (1214601513841649663 / 1000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (1214601513841649689 / 1000000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1214601513841649663 / 1000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1214601513841649663 / 1000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (36287944431081238129 / 500000000000000000000 : ℝ) ≤ Real.log ((268818601086243661 / 250000000000000000 : ℝ)) ∧ Real.log ((268818601086243661 / 250000000000000000 : ℝ)) ≤ (72575888862162476259 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(18818601086243661 / 518818601086243661 : ℝ)| < 1) 8
  have heq : (1 + (18818601086243661 / 518818601086243661 : ℝ)) / (1 - (18818601086243661 / 518818601086243661 : ℝ)) = ((268818601086243661 / 250000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (36287944431081238129 / 500000000000000000000 : ℝ) ≤ Real.log (((268818601086243661 / 250000000000000000 : ℝ))) ∧ Real.log (((268818601086243661 / 250000000000000000 : ℝ))) ≤ (72575888862162476259 / 1000000000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (4535993053885156103 / 62500000000000000000 : ℝ) ≤ Real.log ((1075274404344974667 / 1000000000000000000 : ℝ)) ∧ Real.log ((1075274404344974667 / 1000000000000000000 : ℝ)) ≤ (72575888862162497649 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274404344974667 / 2075274404344974667 : ℝ)| < 1) 8
  have heq : (1 + (75274404344974667 / 2075274404344974667 : ℝ)) / (1 - (75274404344974667 / 2075274404344974667 : ℝ)) = ((1075274404344974667 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (4535993053885156103 / 62500000000000000000 : ℝ) ≤ Real.log (((1075274404344974667 / 1000000000000000000 : ℝ))) ∧ Real.log (((1075274404344974667 / 1000000000000000000 : ℝ))) ≤ (72575888862162497649 / 1000000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (36287944431081238129 / 500000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (72575888862162497649 / 1000000000000000000000 : ℝ) := by
  have hp : (268818601086243661 / 250000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (1075274404344974667 / 1000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (268818601086243661 / 250000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (268818601086243661 / 250000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (19387290151310444209 / 250000000000000000000 : ℝ) ≤ Real.log ((54031767792044957 / 50000000000000000 : ℝ)) ∧ Real.log ((54031767792044957 / 50000000000000000 : ℝ)) ≤ (77549160605241776837 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(4031767792044957 / 104031767792044957 : ℝ)| < 1) 9
  have heq : (1 + (4031767792044957 / 104031767792044957 : ℝ)) / (1 - (4031767792044957 / 104031767792044957 : ℝ)) = ((54031767792044957 / 50000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (19387290151310444209 / 250000000000000000000 : ℝ) ≤ Real.log (((54031767792044957 / 50000000000000000 : ℝ))) ∧ Real.log (((54031767792044957 / 50000000000000000 : ℝ))) ≤ (77549160605241776837 / 1000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (1938729015131044953 / 25000000000000000000 : ℝ) ≤ Real.log ((1080635355840899163 / 1000000000000000000 : ℝ)) ∧ Real.log ((1080635355840899163 / 1000000000000000000 : ℝ)) ≤ (77549160605241798121 / 1000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(80635355840899163 / 2080635355840899163 : ℝ)| < 1) 9
  have heq : (1 + (80635355840899163 / 2080635355840899163 : ℝ)) / (1 - (80635355840899163 / 2080635355840899163 : ℝ)) = ((1080635355840899163 / 1000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (1938729015131044953 / 25000000000000000000 : ℝ) ≤ Real.log (((1080635355840899163 / 1000000000000000000 : ℝ))) ∧ Real.log (((1080635355840899163 / 1000000000000000000 : ℝ))) ≤ (77549160605241798121 / 1000000000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (19387290151310444209 / 250000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (77549160605241798121 / 1000000000000000000000 : ℝ) := by
  have hp : (54031767792044957 / 50000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (1080635355840899163 / 1000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (54031767792044957 / 50000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (54031767792044957 / 50000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (564559134405297071 / 1000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (35284945900331067 / 62500000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (354426992183776663 / 1000000000000000000 : ℝ) ≤ An ∧ An ≤ (44303374022972083 / 125000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (8884386380698197 / 62500000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (142150182091171153 / 1000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (135513910062636877 / 250000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (542055640250547531 / 1000000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (12142899222708979 / 250000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (48571596890835921 / 1000000000000000000 : ℝ) := by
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
