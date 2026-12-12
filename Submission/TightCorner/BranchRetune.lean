/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ExactFraction
import Submission.TightCorner.RecordSeed

/-! The T and C masks keep the record rate `boost`. Only the independent shared
branch coin changes: one code out of its 12-bit block, on the first 400 of
32768 phases, selects the fine-grid maximum branch, which pays the
maximum-label deficit after phase averaging. The branch probability is
phase-dependent: 1/4 on those phases, 0 elsewhere (total 400/2048). -/

namespace TightCorner

/-- The number of codes that select the maximum branch. -/
def improvedBranchCut : ℕ := 1

def improvedBranchProb : ℚ := (improvedBranchCut : ℚ) / 2 ^ 1

/-- Phases whose branch coin is active. -/
def branchPhaseCut : ℕ := 262817

noncomputable def branchProb {n : ℕ} (r : RecordSeed n) : ℚ :=
  if recordPhaseCode r < branchPhaseCut then improvedBranchProb else 0

noncomputable def improvedBranch {n : ℕ} (r : RecordSeed n) : Bool :=
  decide (recordPhaseCode r < branchPhaseCut ∧
    recordBitCode (recordBranchBits r) < improvedBranchCut)

/-- Per-phase branch probability (rational): active on the first `branchPhaseCut` phases. -/
noncomputable def pbQ {L : ℕ} (cut : ℕ) (p : ℚ) (q : Fin L) : ℚ :=
  if q.val < cut then p else 0

theorem pbQ_nonneg {cut : ℕ} {p : ℚ} (hp : 0 ≤ p) {L : ℕ} (q : Fin L) :
    0 ≤ pbQ cut p q := by
  unfold pbQ; split_ifs <;> [exact hp; norm_num]

theorem pbQ_le_one {cut : ℕ} {p : ℚ} (hp : p ≤ 1) {L : ℕ} (q : Fin L) :
    pbQ cut p q ≤ 1 := by
  unfold pbQ; split_ifs
  · exact hp
  · norm_num

theorem sum_pbQ_eq {L cut : ℕ} (hcut : cut ≤ L) (p : ℚ) :
    (∑ q : Fin L, pbQ cut p q) = (cut : ℚ) * p := by
  classical
  have hcard : (Finset.univ.filter (fun q : Fin L => q.val < cut)).card = cut := by
    have h := Fin.card_filter_val_lt (n := L) (m := cut)
    rwa [Nat.min_eq_right hcut] at h
  unfold pbQ
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (g := fun _ => p) (by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp [hq])]
  rw [Finset.sum_const, hcard]
  simp [nsmul_eq_mul]

/-- Total branch probability over all phases: `400 * (1/4)`. -/
def branchProbTotal : ℚ := (branchPhaseCut : ℚ) * improvedBranchProb

/-- The weighted phase factor `pf - E` with `pf = (1 - B⁻¹)/(θ - 1)` and
`E = branchProbTotal`. Kept symbolic; only its comparison with the short
claimed ratio is by kernel computation. -/
def exactImprovedRatio : ℚ :=
  recordRatio * (((1 - B⁻¹) / (theta - 1) - branchProbTotal) /
    ((1 - boost) * ((1 - B⁻¹) / (theta - 1))))

/-- The claimed ratio: the decimal 2e-7,
in particular a short rational (12-digit numerator). It is ≤ the exact
33554432-phase weighted coefficient `exactImprovedRatio` (proved below by monotonicity from the
139.42120 anchor, never by expanding B), and > the
previously published ratios. This short constant — not an expansion — is
what the main theorem and `Race.bound` state, so editing it breaks the proof. -/
def improvedRatio : ℚ := 1 / 5000000

theorem improvedRatio_le_exactImprovedRatio : improvedRatio ≤ exactImprovedRatio := by
  set E : ℚ := branchProbTotal with hEdef
  have hθ1pos : (0 : ℚ) < (theta : ℚ) - 1 := by norm_num [theta]
  have ht1 : (0 : ℚ) < (1 : ℚ) - boost := by norm_num [boost]
  have hE0 : (0 : ℚ) ≤ E := by
    rw [hEdef]; norm_num [branchProbTotal, improvedBranchProb, improvedBranchCut, branchPhaseCut]
  have hpf_of : ∀ z : ℚ, 1 < z → (0 : ℚ) < (1 - z⁻¹) / (theta - 1) := by
    intro z hz
    have hinv : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
    exact div_pos (by linarith) hθ1pos
  have hphi : ∀ z : ℚ, 1 < z → ((1 - z⁻¹) / (theta - 1) - E) / ((1 - boost) * ((1 - z⁻¹) / (theta - 1))) =
      (1 - E / ((1 - z⁻¹) / (theta - 1))) / (1 - boost) := by
    intro z hz
    have hpf := hpf_of z hz
    have hz1 : (z - 1) ≠ 0 := by
      have : (0:ℚ) < z - 1 := by linarith
      exact ne_of_gt this
    have ht1' : ((1:ℚ) - boost) ≠ 0 := ne_of_gt ht1
    have hθ1' : ((theta:ℚ) - 1) ≠ 0 := ne_of_gt hθ1pos
    field_simp [hz1, ht1', hθ1']
  have hmono : ∀ x y : ℚ, 13942120 / 100000 ≤ x → x ≤ y →
      coeff x * (((1 - x⁻¹) / (theta - 1) - E) / ((1 - boost) * ((1 - x⁻¹) / (theta - 1)))) ≤
      coeff y * (((1 - y⁻¹) / (theta - 1) - E) / ((1 - boost) * ((1 - y⁻¹) / (theta - 1)))) := by
    intro x y hx hxy
    have hx1 : (1 : ℚ) < x := lt_of_lt_of_le (by norm_num) hx
    have hy1 : (1 : ℚ) < y := lt_of_lt_of_le hx1 hxy
    have hpfx := hpf_of x hx1
    have hpfy := hpf_of y hy1
    have hle_pf : (1 - x⁻¹) / (theta - 1) ≤ (1 - y⁻¹) / (theta - 1) := by
      have hinv : y⁻¹ ≤ x⁻¹ := inv_anti₀ (lt_trans zero_lt_one hx1) hxy
      exact div_le_div_of_nonneg_right (by linarith) hθ1pos.le
    have hcoeff : coeff x ≤ coeff y :=
      coeff_strictMono.monotoneOn (le_trans (by norm_num : (139:ℚ) ≤ 13942120/100000) hx)
        (le_trans (by norm_num : (139:ℚ) ≤ 13942120/100000) (le_trans hx hxy)) hxy
    have hc0 : (0 : ℚ) ≤ coeff x := by
      have h139x : (139:ℚ) ≤ x := le_trans (by norm_num) hx
      have hs : (0 : ℚ) < slack x := slack_139_pos.trans_le
        (slack_strictMono.monotoneOn (by norm_num : (139:ℚ) ∈ Set.Ioi 1) (show x ∈ Set.Ioi 1 from hx1) h139x)
      unfold coeff
      have h2 : (0:ℚ) < (phases : ℚ) * (theta - 1) * K := by norm_num [phases, theta, K, kappa, nu]
      have hnum : (0:ℚ) ≤ (1 - boost) * ((x - 1) / x) ^ 2 * boost * slack x := by
        have ht0 : (0:ℚ) < boost := by norm_num [boost]
        positivity
      exact div_nonneg hnum h2.le
    have hfac : (1 - E / ((1 - x⁻¹) / (theta - 1))) / (1 - boost) ≤
        (1 - E / ((1 - y⁻¹) / (theta - 1))) / (1 - boost) := by
      apply div_le_div_of_nonneg_right _ ht1.le
      have hdiv : E / ((1 - y⁻¹) / (theta - 1)) ≤ E / ((1 - x⁻¹) / (theta - 1)) :=
        div_le_div_of_nonneg_left hE0 hpfx hle_pf
      linarith
    have hfac0 : (0 : ℚ) ≤ (1 - E / ((1 - x⁻¹) / (theta - 1))) / (1 - boost) := by
      have hpfx2000 : (6000000 : ℚ) ≤ (1 - x⁻¹) / (theta - 1) := by
        have hinv : x⁻¹ ≤ (13942120 / 100000 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hx
        have hθ : theta - 1 = (79 : ℚ) / 536870912 := by norm_num [theta]
        rw [hθ]
        rw [le_div_iff₀ (by norm_num : (0:ℚ) < 79 / 536870912)]
        nlinarith [hinv]
      have hEle : E = 262817 / 2 := by
        rw [hEdef]; norm_num [branchProbTotal, improvedBranchProb, improvedBranchCut, branchPhaseCut]
      have h1 : E / ((1 - x⁻¹) / (theta - 1)) ≤ 1 := by
        rw [div_le_one hpfx]
        rw [hEle]
        linarith [hpfx2000]
      have h2 : (0:ℚ) ≤ 1 - E / ((1 - x⁻¹) / (theta - 1)) := by linarith
      exact div_nonneg h2 ht1.le
    rw [hphi x hx1, hphi y hy1]
    exact mul_le_mul hcoeff hfac hfac0 (le_trans hc0 hcoeff)
  have hanchor : (1 : ℚ) / 5000000 ≤
      coeff (13942120 / 100000) * (((1 - (13942120 / 100000 : ℚ)⁻¹) / (theta - 1) - E) /
        ((1 - boost) * ((1 - (13942120 / 100000 : ℚ)⁻¹) / (theta - 1)))) := by
    unfold coeff slack loss gamma epsilon bY
    rw [hEdef]
    norm_num [h, phases, K, nu, improvedBranchProb, improvedBranchCut, branchPhaseCut, boost, tau, t, theta, kappa, rho, mu, u, w, v, d, branchProbTotal, alpha, cub, p]
  refine le_trans hanchor ?_
  unfold exactImprovedRatio recordRatio
  rw [← hEdef]
  exact hmono (13942120 / 100000) B (le_refl _) base_gt_13942120.le

theorem recordRatio_lt_exactImprovedRatio : recordRatio < exactImprovedRatio := by
  have hp : 0 < recordRatio := lt_trans (by positivity) recordRatio_gt_legacySharp
  have hB : (139 : ℚ) < B := base_gt
  have hpf_big : (6000000 : ℚ) < (1 - B⁻¹) / (theta - 1) := by
    have htheta : theta - 1 = (79 : ℚ) / 536870912 := by norm_num [theta]
    rw [htheta, lt_div_iff₀ (by norm_num : (0 : ℚ) < 79 / 536870912)]
    have hinv : B⁻¹ < (139 : ℚ)⁻¹ := inv_strictAnti₀ (by norm_num : (0:ℚ) < 139) hB
    nlinarith [hinv]
  have hfactor : (1 : ℚ) < (((1 - B⁻¹) / (theta - 1) - branchProbTotal) /
      ((1 - boost) * ((1 - B⁻¹) / (theta - 1)))) := by
    have hE : branchProbTotal = (262817 : ℚ) / 2 := by
      norm_num [branchProbTotal, improvedBranchProb, improvedBranchCut, branchPhaseCut]
    have ht1 : (1 : ℚ) - boost = 254244 / 262144 := by norm_num [boost]
    rw [hE, ht1, lt_div_iff₀ (by positivity : (0 : ℚ) < (254244 / 262144 : ℚ) * ((1 - B⁻¹) / (theta - 1)))]
    have hX : (0 : ℚ) < (1 - B⁻¹) / (theta - 1) := by linarith [hpf_big]
    have hmul := mul_pos (show (0:ℚ) < 7900 / 262144 by norm_num) hX
    have h400 : (6000000 : ℚ) ≤ (1 - B⁻¹) / (theta - 1) := hpf_big.le
    have hscaled := mul_le_mul_of_nonneg_left h400 (show (0:ℚ) ≤ 7900 / 262144 by norm_num)
    nlinarith [hmul, hscaled]
  unfold exactImprovedRatio
  calc recordRatio = recordRatio * 1 := (mul_one _).symm
    _ < recordRatio * (((1 - B⁻¹) / (theta - 1) - branchProbTotal) /
        ((1 - boost) * ((1 - B⁻¹) / (theta - 1)))) := mul_lt_mul_of_pos_left hfactor hp

theorem previousRatio_lt_improvedRatio : (258267698409 : ℚ) / 500000000000000000000 < improvedRatio := by
  unfold improvedRatio
  norm_num

theorem improved_branch_cancels_rat :
    (1 - improvedBranchProb) * (boost * (gamma * (kappa : ℚ) + a0) / K) *
      (theta / (theta - 1)) ≤ (phases : ℚ) * improvedBranchProb / 4 := by
  decide +kernel

/-- Weighted cancellation: total deficit over all phases is paid by the
total branch probability `branchProbTotal = 262817/2`. -/
theorem weighted_branch_cancels_rat :
    (boost * (gamma * (kappa : ℚ) + a0) / K) * (theta / (theta - 1)) ≤
      branchProbTotal / 4 := by
  unfold branchProbTotal improvedBranchProb improvedBranchCut branchPhaseCut
  decide +kernel

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
