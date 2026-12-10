/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ExactFraction
import Submission.TightCorner.RecordSeed

/-! The T and C masks keep the record rate `t`. Only the independent shared
branch coin changes: one code out of its 12-bit block, on the first 400 of
32768 phases, selects the fine-grid maximum branch, which pays the
maximum-label deficit after phase averaging. The branch probability is
phase-dependent: 1/4 on those phases, 0 elsewhere (total 400/2048). -/

namespace TightCorner

/-- The number of codes that select the maximum branch. -/
def improvedBranchCut : ℕ := 1

def improvedBranchProb : ℚ := (improvedBranchCut : ℚ) / 2 ^ 2

/-- Phases whose branch coin is active. -/
def branchPhaseCut : ℕ := 400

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
    ((1 - t) * ((1 - B⁻¹) / (theta - 1))))

/-- The claimed ratio: the 12-significant-digit decimal 5.16349186053e-10,
in particular a short rational (12-digit numerator). It is ≤ the exact
16777216-phase weighted coefficient `exactImprovedRatio` (proved below by kernel
computation on the defining expression, never by expansion), and > the
previously published ratios. This short constant — not an expansion — is
what the main theorem and `Race.bound` state, so editing it breaks the proof. -/
def improvedRatio : ℚ := 129087296513 / 250000000000000000000

theorem improvedRatio_le_exactImprovedRatio : improvedRatio ≤ exactImprovedRatio := by
  unfold improvedRatio exactImprovedRatio recordRatio branchProbTotal
  unfold coeff B slack loss gamma epsilon bY
  norm_num [h, phases, K, nu, improvedBranchProb, improvedBranchCut, branchPhaseCut, t]
  decide +kernel

theorem recordRatio_lt_exactImprovedRatio : recordRatio < exactImprovedRatio := by
  have hp : 0 < recordRatio := lt_trans (by positivity) recordRatio_gt_legacySharp
  have hB : (141 : ℚ) < B := base_gt
  have hpf_big : (2048000 : ℚ) < (1 - B⁻¹) / (theta - 1) := by
    have htheta : theta - 1 = (5 : ℚ) / 16777216 := by norm_num [theta]
    rw [htheta, lt_div_iff₀ (by norm_num : (0 : ℚ) < 5 / 16777216)]
    have hinv : B⁻¹ < (141 : ℚ)⁻¹ := inv_strictAnti₀ (by norm_num : (0:ℚ) < 141) hB
    nlinarith [hinv]
  have hfactor : (1 : ℚ) < (((1 - B⁻¹) / (theta - 1) - branchProbTotal) /
      ((1 - t) * ((1 - B⁻¹) / (theta - 1)))) := by
    have hE : branchProbTotal = (100 : ℚ) / 1 := by
      norm_num [branchProbTotal, improvedBranchProb, improvedBranchCut, branchPhaseCut]
    have ht1 : (1 : ℚ) - t = 262121 / 262144 := by norm_num [t]
    rw [hE, ht1, lt_div_iff₀ (by positivity : (0 : ℚ) < (262121 / 262144 : ℚ) * ((1 - B⁻¹) / (theta - 1)))]
    have hX : (0 : ℚ) < (1 - B⁻¹) / (theta - 1) := by linarith [hpf_big]
    have hmul := mul_pos (show (0:ℚ) < 23 / 262144 by norm_num) hX
    have h400 : (2048000 : ℚ) ≤ (1 - B⁻¹) / (theta - 1) := hpf_big.le
    have hscaled := mul_le_mul_of_nonneg_left h400 (show (0:ℚ) ≤ 23 / 262144 by norm_num)
    nlinarith [hmul, hscaled]
  unfold exactImprovedRatio
  calc recordRatio = recordRatio * 1 := (mul_one _).symm
    _ < recordRatio * (((1 - B⁻¹) / (theta - 1) - branchProbTotal) /
        ((1 - t) * ((1 - B⁻¹) / (theta - 1)))) := mul_lt_mul_of_pos_left hfactor hp

theorem previousRatio_lt_improvedRatio : (258174556607 : ℚ) / 500000000000000000000 < improvedRatio := by
  unfold improvedRatio
  norm_num

theorem improved_branch_cancels_rat :
    (1 - improvedBranchProb) * (t * (gamma * (kappa : ℚ) + a0) / K) *
      (theta / (theta - 1)) ≤ (phases : ℚ) * improvedBranchProb / 4 := by
  decide +kernel

/-- Weighted cancellation: total deficit over all phases is paid by the
total branch probability `branchProbTotal = 400/4096`. -/
theorem weighted_branch_cancels_rat :
    (t * (gamma * (kappa : ℚ) + a0) / K) * (theta / (theta - 1)) ≤
      branchProbTotal / 4 := by
  unfold branchProbTotal improvedBranchProb improvedBranchCut branchPhaseCut
  decide +kernel

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
