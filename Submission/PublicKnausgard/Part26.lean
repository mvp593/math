/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part25
section Src_BHB_MobiusAux2
open Complex Filter Topology
noncomputable section
namespace BHB
theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · intro h0
    have hre : s.re = 1 / 2 := by
      refine hRH s h0 ?_ ?_
      · rintro ⟨n, hn⟩
        have h2 := congrArg Complex.re hn
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp at h2
        linarith
      · rintro rfl
        simp at h1
    linarith
theorem LSeries_moebius_eq_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  exact eq_inv_of_mul_eq_one_right h
theorem LSeriesSummable_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s :=
  ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
theorem exists_norm_inv_riemannZeta_le {c : ℝ} (hc : 1 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s : ℂ, c ≤ s.re → ‖(riemannZeta s)⁻¹‖ ≤ L := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) with hf
  have hsum : LSeriesSummable f (c : ℂ) := LSeriesSummable_moebius (by simpa using hc)
  refine ⟨1 + ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖, ?_, ?_⟩
  · have : 0 ≤ ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖ := tsum_nonneg fun n => norm_nonneg _
    linarith
  · intro s hs
    have hs1 : 1 < s.re := lt_of_lt_of_le hc hs
    rw [← LSeries_moebius_eq_inv hs1]
    have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ ‖LSeries.term f (c : ℂ) n‖ := fun n =>
      LSeries.norm_term_le_of_re_le_re f (by simpa using hs) n
    have hsum' : Summable fun n : ℕ => ‖LSeries.term f s n‖ :=
      (LSeriesSummable_moebius hs1).norm
    calc ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖ := hsum'.tsum_le_tsum hterm hsum.norm
      _ ≤ _ := by linarith
theorem norm_inv_riemannZeta_le_of_RH_disc (hRH : RiemannHypothesis) {c R r : ℝ} (hc : 1 < c)
    (hR1 : R ≤ 1) (hcR : 1 / 2 < c - R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re - c| ≤ r → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (2 * r / (R - r)) := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_inv_riemannZeta_le hc
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  refine ⟨L * (7 * L) ^ (2 * r / (R - r)), by positivity, fun s hs ht => ?_⟩
  have ht0 : 0 < |s.im| := by linarith
  set z₀ : ℂ := (c : ℂ) + s.im * I with hz₀
  set Bf : ℂ → ℂ := fun w => riemannZeta (z₀ + w) with hBf
  have hgeom : ∀ w : ℂ, ‖w‖ ≤ R →
      c - R ≤ (z₀ + w).re ∧ 1 ≤ |(z₀ + w).im| ∧ |(z₀ + w).im| ≤ 3 / 2 * |s.im| := by
    intro w hw
    have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
    have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw
    have e1 : (z₀ + w).re = c + w.re := by simp [hz₀]
    have e2 : (z₀ + w).im = s.im + w.im := by simp [hz₀]
    rw [e1, e2]
    have h3 := abs_le.mp him
    refine ⟨by linarith [(abs_le.mp hre).1], ?_, ?_⟩
    · rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (s.im + w.im) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
    · rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (s.im + w.im) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have hne1 : ∀ w : ℂ, ‖w‖ ≤ R → z₀ + w ≠ 1 := by
    intro w hw h
    have h2 := (hgeom w hw).2.1
    rw [h] at h2
    norm_num at h2
  have hBan : AnalyticOnNhd ℂ Bf (Metric.closedBall 0 R) := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have h1 : AnalyticAt ℂ riemannZeta (z₀ + w) :=
      Zeta23.RvM.analyticOnNhd_riemannZeta (S := {1}ᶜ) (by simp) (z₀ + w) (hne1 w hw')
    exact h1.comp (analyticAt_const.add analyticAt_id)
  have hBne : ∀ w ∈ Metric.closedBall (0 : ℂ) R, Bf w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    exact riemannZeta_ne_zero_of_RH hRH (by linarith [(hgeom w hw').1])
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := r) (R := R) hr hrR hBan hBne
  set M : ℝ := Real.log (7 * L * |s.im|) with hM
  have hMpos : 0 < M := Real.log_pos (by nlinarith)
  have hB0 : ‖(Bf 0)⁻¹‖ ≤ L := by
    apply hL
    simp [hz₀]
  have hB0pos : 0 < ‖Bf 0‖ := norm_pos_iff.mpr (hBne 0 (by simpa using hR0.le))
  have hlogB0 : -Real.log ‖Bf 0‖ ≤ Real.log L := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hB0pos)
    rwa [norm_inv] at hB0
  have hJle : ∀ w ∈ Metric.ball (0 : ℂ) R, (J w).re ≤ M := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by
      have := Metric.mem_ball.mp hw
      rw [dist_zero_right] at this
      exact this.le
    obtain ⟨g1, g2, g3⟩ := hgeom w hw'
    have hup : ‖Bf w‖ ≤ 7 * |s.im| := by
      have := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 2) (by norm_num) (s := z₀ + w)
        (by linarith) g2
      calc ‖Bf w‖ ≤ (5 / 2 + (1 / 2 : ℝ)⁻¹) * |(z₀ + w).im| := this
        _ ≤ (5 / 2 + (1 / 2 : ℝ)⁻¹) * (3 / 2 * |s.im|) := by gcongr
        _ ≤ 7 * |s.im| := by norm_num; linarith
    have hpos : 0 < ‖Bf w‖ := norm_pos_iff.mpr (hBne w (Metric.ball_subset_closedBall hw))
    rw [← hJre w hw]
    have h1 : Real.log ‖Bf w‖ ≤ Real.log (7 * |s.im|) := Real.log_le_log hpos hup
    have h2 : Real.log (7 * L * |s.im|) = Real.log (7 * |s.im|) + Real.log L := by
      rw [show 7 * L * |s.im| = 7 * |s.im| * L by ring, Real.log_mul (by positivity) hL0.ne']
    rw [hM, h2]
    linarith
  set w₀ : ℂ := s - z₀ with hw₀
  have hw₀re : w₀ = ((s.re - c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hw₀, hz₀]
  have hw₀n : ‖w₀‖ ≤ r := by
    rw [hw₀re, Complex.norm_real, Real.norm_eq_abs]
    exact hs
  have hbc := borelCaratheodory' (M := M) (r := r) (R := R) (f := J) (z := w₀) hMpos
    hR0 hrR hJan.analyticOn hJ0 hJle (by simpa using hw₀n)
  have hbc' : ‖J w₀‖ ≤ 2 * r / (R - r) * M := by
    calc ‖J w₀‖ ≤ 2 * M * r / (R - r) := hbc
      _ = 2 * r / (R - r) * M := by ring
  have hw₀ball : w₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hre := hJre w₀ hw₀ball
  have hBw₀ : Bf w₀ = riemannZeta s := by simp [hBf, hw₀]
  rw [hBw₀] at hre
  have hspos : 0 < ‖riemannZeta s‖ := by
    rw [← hBw₀]
    exact norm_pos_iff.mpr (hBne w₀ (Metric.ball_subset_closedBall hw₀ball))
  have hlow : -(2 * r / (R - r) * M) ≤ (J w₀).re := by
    have := Complex.abs_re_le_norm (J w₀)
    linarith [neg_abs_le (J w₀).re]
  have hlog : Real.log (‖riemannZeta s‖⁻¹) ≤ 2 * r / (R - r) * M + Real.log L := by
    rw [Real.log_inv]
    linarith
  have hfinal : ‖riemannZeta s‖⁻¹ ≤ Real.exp (2 * r / (R - r) * M + Real.log L) := by
    rw [← Real.exp_log (inv_pos.mpr hspos)]
    exact Real.exp_le_exp.mpr hlog
  have hexp : Real.exp (2 * r / (R - r) * M + Real.log L)
      = L * (7 * L) ^ (2 * r / (R - r)) * |s.im| ^ (2 * r / (R - r)) := by
    rw [Real.exp_add, Real.exp_log hL0, mul_comm (2 * r / (R - r)) M, Real.exp_mul, hM,
      Real.exp_log (by positivity), Real.mul_rpow (by positivity) (abs_nonneg _)]
    ring
  rw [norm_inv, ← hexp]
  exact hfinal
theorem norm_inv_riemannZeta_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 15 / 16 ≤ s.re → s.re ≤ 17 / 16 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := norm_inv_riemannZeta_le_of_RH_disc hRH (c := 17 / 16) (R := 1 / 2)
    (r := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun s hs1 hs2 ht => ?_⟩
  have := h s (by rw [abs_le]; constructor <;> linarith) ht
  have e : (2 * (1 / 8) / (1 / 2 - 1 / 8) : ℝ) = 2 / 3 := by norm_num
  rwa [e] at this
theorem norm_inv_riemannZeta_le_of_RH_halfplane (hRH : RiemannHypothesis) {σ₁ : ℝ}
    (hσ₁ : 1 / 2 < σ₁) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ s : ℂ, σ₁ ≤ s.re → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ A := by
  set σ : ℝ := min σ₁ 1 with hσ
  have hσ_lo : 1 / 2 < σ := lt_min hσ₁ (by norm_num)
  have hσ_hi : σ ≤ 1 := min_le_right _ _
  set ε : ℝ := (σ - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 4 := by rw [hε]; linarith
  obtain ⟨C₁, hC₁, h1⟩ := norm_inv_riemannZeta_le_of_RH_disc hRH (c := 3 / 2) (R := 1 - ε)
    (r := 1 - 2 * ε) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL1, hL⟩ := exists_norm_inv_riemannZeta_le (c := 2) (by norm_num)
  have hA : 0 ≤ 2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε)) := by
    apply div_nonneg <;> linarith
  refine ⟨2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε)), C₁ + L, hA, by positivity,
    fun s hs ht => ?_⟩
  have hpow : 1 ≤ |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) :=
    Real.one_le_rpow (by linarith) hA
  have hpow0 : 0 ≤ |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by linarith
  by_cases h2 : 2 ≤ s.re
  · calc ‖(riemannZeta s)⁻¹‖ ≤ L := hL s h2
      _ ≤ L * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) :=
          le_mul_of_one_le_right (by linarith) hpow
      _ ≤ (C₁ + L) * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith
  · rw [not_le] at h2
    have hσs : σ ≤ s.re := (min_le_left _ _).trans hs
    have habs : |s.re - 3 / 2| ≤ 1 - 2 * ε := by
      rw [abs_le]
      constructor
      · rw [hε]; linarith
      · linarith
    calc ‖(riemannZeta s)⁻¹‖
        ≤ C₁ * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := h1 s habs ht
      _ ≤ (C₁ + L) * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith
def zetaInvReg : ℂ → ℂ := Function.update (fun w : ℂ => ((w - 1) * riemannZeta w)⁻¹) 1 1
theorem zetaInvReg_one : zetaInvReg 1 = 1 := by simp [zetaInvReg]
theorem zetaInvReg_of_ne {w : ℂ} (hw : w ≠ 1) :
    zetaInvReg w = ((w - 1) * riemannZeta w)⁻¹ := by
  simp [zetaInvReg, Function.update_of_ne hw]
theorem sub_one_mul_zetaInvReg {w : ℂ} (hw : w ≠ 1) :
    (w - 1) * zetaInvReg w = (riemannZeta w)⁻¹ := by
  rw [zetaInvReg_of_ne hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
theorem continuousAt_zetaInvReg_one : ContinuousAt zetaInvReg 1 := by
  unfold zetaInvReg
  rw [continuousAt_update_same]
  have := riemannZeta_residue_one.inv₀ one_ne_zero
  simpa using this
theorem differentiableAt_zetaInvReg (hRH : RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re)
    (hw1 : w ≠ 1) : DifferentiableAt ℂ zetaInvReg w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => ((w - 1) * riemannZeta w)⁻¹) w := by
    apply DifferentiableAt.inv
    · exact (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw1)
    · exact mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_RH hRH hw)
  apply h1.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show w ∈ ({1}ᶜ : Set ℂ) from hw1)] with v hv
  exact zetaInvReg_of_ne hv
theorem continuousOn_zetaInvReg (hRH : RiemannHypothesis) :
    ContinuousOn zetaInvReg {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  by_cases hw1 : w = 1
  · rw [hw1]
    exact continuousAt_zetaInvReg_one.continuousWithinAt
  · exact (differentiableAt_zetaInvReg hRH hw hw1).continuousAt.continuousWithinAt
theorem norm_zetaInvReg_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 17 / 16 →
      ‖zetaInvReg w‖ ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_inv_riemannZeta_le_of_RH hRH
  have hK : IsCompact (Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn zetaInvReg (Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2) := by
    apply (continuousOn_zetaInvReg hRH).mono
    intro w hw
    have := (Complex.mem_reProdIm.mp hw).1.1
    show (1 / 2 : ℝ) < w.re
    linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcontK
  have hC₀' : 0 ≤ C₀ := by
    refine (norm_nonneg _).trans (hC₀ ((15 / 16 : ℝ) : ℂ) ?_)
    rw [Complex.mem_reProdIm]
    constructor
    · simp only [Complex.ofReal_re, Set.mem_Icc]
      norm_num
    · simp only [Complex.ofReal_im, Set.mem_Icc]
      norm_num
  refine ⟨3 * C₀ + 2 * C₁ + 1, by positivity, fun w hw1 hw2 => ?_⟩
  have hbase : (0 : ℝ) < 1 + |w.im| := by positivity
  have hrp : 0 < (1 + |w.im|) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hbase _
  by_cases ht : 2 ≤ |w.im|
  · have hw_ne : w ≠ 1 := by
      rintro rfl
      norm_num at ht
    rw [zetaInvReg_of_ne hw_ne, mul_inv, norm_mul, norm_inv (w - 1)]
    have hz := h1 w hw1 hw2 ht
    have hsub : |w.im| ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      simpa using this
    have h2 : ‖w - 1‖⁻¹ ≤ 2 * (1 + |w.im|)⁻¹ := by
      have h2a : (1 + |w.im|) / 2 ≤ ‖w - 1‖ := by linarith
      have h2b := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |w.im|) / 2) h2a
      rwa [inv_div, div_eq_mul_inv] at h2b
    have h3 : |w.im| ^ (2 / 3 : ℝ) ≤ (1 + |w.im|) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
    have h4 : (1 + |w.im|)⁻¹ * (1 + |w.im|) ^ (2 / 3 : ℝ) = (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
      norm_num
    have h5 : ‖(riemannZeta w)⁻¹‖ ≤ C₁ * (1 + |w.im|) ^ (2 / 3 : ℝ) :=
      hz.trans (mul_le_mul_of_nonneg_left h3 hC₁.le)
    calc ‖w - 1‖⁻¹ * ‖(riemannZeta w)⁻¹‖
        ≤ (2 * (1 + |w.im|)⁻¹) * (C₁ * (1 + |w.im|) ^ (2 / 3 : ℝ)) :=
          mul_le_mul h2 h5 (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * ((1 + |w.im|)⁻¹ * (1 + |w.im|) ^ (2 / 3 : ℝ)) := by ring
      _ = 2 * C₁ * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by rw [h4]
      _ ≤ (3 * C₀ + 2 * C₁ + 1) * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hrp.le
          linarith
  · rw [not_le] at ht
    have hmem : w ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      have := abs_le.mp ht.le
      exact ⟨⟨hw1, hw2⟩, ⟨this.1, this.2⟩⟩
    have hb := hC₀ w hmem
    have h7 : 0 < (1 + |w.im|) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hbase _
    have h6 : (1 + |w.im|) ^ (1 / 3 : ℝ) ≤ 3 := by
      calc (1 + |w.im|) ^ (1 / 3 : ℝ) ≤ (1 + |w.im|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by norm_num)
        _ = 1 + |w.im| := Real.rpow_one _
        _ ≤ 3 := by linarith
    have h5 : 1 ≤ 3 * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
      rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv, le_div_iff₀ h7]
      linarith
    calc ‖zetaInvReg w‖ ≤ C₀ := hb
      _ ≤ C₀ * (3 * (1 + |w.im|) ^ (-(1 / 3) : ℝ)) := le_mul_of_one_le_right hC₀' h5
      _ = 3 * C₀ * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by ring
      _ ≤ (3 * C₀ + 2 * C₁ + 1) * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hrp.le
          linarith
end BHB
end
end Src_BHB_MobiusAux2
section Src_BHB_MobiusAux3
open Complex Filter Topology
noncomputable section
namespace BHB
theorem norm_zetaInvReg_mul_inv_le {C : ℝ}
    (hG : ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 17 / 16 →
      ‖zetaInvReg w‖ ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ))
    {w : ℂ} (h1 : 15 / 16 ≤ w.re) (h2 : w.re ≤ 17 / 16) :
    ‖zetaInvReg w‖ * ‖w‖⁻¹ ≤ 3 * C * (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by
  have hbase : (0 : ℝ) < 1 + |w.im| := by positivity
  have hg := hG w h1 h2
  have hg0 : 0 ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := (norm_nonneg _).trans hg
  have hw := one_add_abs_im_le (s := w) (σ := 15 / 16) (by norm_num) h1
  have hw' : (1 + |w.im|) / 3 ≤ ‖w‖ := by
    have : (1 + (15 / 16 : ℝ)⁻¹) * ‖w‖ ≤ 3 * ‖w‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_num
    linarith
  have hinv : ‖w‖⁻¹ ≤ 3 * (1 + |w.im|)⁻¹ := by
    have := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |w.im|) / 3) hw'
    rwa [inv_div, div_eq_mul_inv] at this
  have hpow : (1 + |w.im|) ^ (-(1 / 3) : ℝ) * (1 + |w.im|)⁻¹ = (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
    norm_num
  calc ‖zetaInvReg w‖ * ‖w‖⁻¹
      ≤ (C * (1 + |w.im|) ^ (-(1 / 3) : ℝ)) * (3 * (1 + |w.im|)⁻¹) :=
        mul_le_mul hg hinv (inv_nonneg.mpr (norm_nonneg _)) hg0
    _ = 3 * C * ((1 + |w.im|) ^ (-(1 / 3) : ℝ) * (1 + |w.im|)⁻¹) := by ring
    _ = 3 * C * (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by rw [hpow]
theorem riesz_moebius_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * (1 - (n : ℂ) / x)‖
        ≤ K * x ^ (15 / 16 : ℝ) := by
  obtain ⟨C, hC, hG⟩ := norm_zetaInvReg_le_of_RH hRH
  refine ⟨rieszConst * (3 * C) + 1, by have := rieszConst_nonneg; positivity, fun x hx => ?_⟩
  set Ψ : ℂ → ℂ := fun s => (s - 1) * zetaInvReg s / (s * (s + 1)) with hΨ
  have hstrip : ∀ s : ℂ, (15 / 16 : ℝ) ≤ s.re → 0 < s.re := fun s h => by linarith
  have key := riesz_sum_bound (a := fun n => (ArithmeticFunction.moebius n : ℂ))
    (σ₀ := 15 / 16) (c := 17 / 16) (Ψ := Ψ) (S := {1}) (B := 3 * C) (by norm_num) (by norm_num)
    (LSeriesSummable_moebius (by simp; norm_num)) (Set.countable_singleton 1) ?_ ?_ ?_ ?_ hx
  · refine key.trans ?_
    have : 0 ≤ x ^ (15 / 16 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  ·
    intro s hs
    have hs' : (15 / 16 : ℝ) ≤ s.re := hs.1
    have h1 : ContinuousWithinAt zetaInvReg {s : ℂ | (15 / 16 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 16} s :=
      ((continuousOn_zetaInvReg hRH) s (by show (1 / 2 : ℝ) < s.re; linarith)).mono
        (fun z hz => by show (1 / 2 : ℝ) < z.re; linarith [hz.1])
    exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul h1).div
      (continuousWithinAt_id.mul (continuousWithinAt_id.add continuousWithinAt_const))
      (riesz_denom_ne_zero (hstrip s hs'))
  ·
    intro s h1 h2 h3
    have hs1 : s ≠ 1 := h3
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_zetaInvReg hRH (by linarith) hs1)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (riesz_denom_ne_zero (by linarith)))
  ·
    intro t
    have hre : (((17 / 16 : ℝ) : ℂ) + t * I).re = 17 / 16 := by simp
    have hs1 : ((17 / 16 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
    rw [hΨ]
    simp only
    rw [sub_one_mul_zetaInvReg hs1, LSeries_moebius_eq_inv (by rw [hre]; norm_num)]
  ·
    intro s h1 h2
    have h0 : (0 : ℝ) ≤ s.re := by linarith
    have hb := norm_zetaInvReg_mul_inv_le hG h1 h2
    have hs0 : 0 < ‖s‖ := by
      rw [norm_pos_iff]
      rintro rfl
      simp at h1
      linarith
    have hs1 : 0 < ‖s + 1‖ := lt_of_lt_of_le hs0 (norm_le_norm_add_one h0)
    have hratio : ‖s - 1‖ / ‖s + 1‖ ≤ 1 := (div_le_one hs1).mpr (norm_sub_one_le_norm_add_one h0)
    have heq : ‖Ψ s‖ = (‖s - 1‖ / ‖s + 1‖) * (‖zetaInvReg s‖ * ‖s‖⁻¹) := by
      rw [hΨ]
      simp only [norm_div, norm_mul]
      field_simp
    rw [heq]
    calc (‖s - 1‖ / ‖s + 1‖) * (‖zetaInvReg s‖ * ‖s‖⁻¹)
        ≤ 1 * (‖zetaInvReg s‖ * ‖s‖⁻¹) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ‖zetaInvReg s‖ * ‖s‖⁻¹ := one_mul _
      _ ≤ _ := hb
theorem term_moebius_div (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ) / n) s n
      = LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_one, div_div, mul_comm]
theorem riesz_moebius_div_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℂ) / n) * (1 - (n : ℂ) / x)‖
        ≤ K * x ^ (-(1 / 16) : ℝ) := by
  obtain ⟨C, hC, hG⟩ := norm_zetaInvReg_le_of_RH hRH
  refine ⟨rieszConst * (3 * C) + 1, by have := rieszConst_nonneg; positivity, fun x hx => ?_⟩
  set Ψ : ℂ → ℂ := fun s => zetaInvReg (s + 1) / (s + 1) with hΨ
  have hL : ∀ s : ℂ, LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) / n) s
      = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) := by
    intro s
    unfold LSeries
    exact tsum_congr (term_moebius_div s)
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ) / n)
      (((1 / 16 : ℝ) : ℂ)) := by
    have h := LSeriesSummable_moebius (s := ((1 / 16 : ℝ) : ℂ) + 1) (by norm_num)
    unfold LSeriesSummable at h ⊢
    have e : LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ) / n) ((1 / 16 : ℝ) : ℂ)
        = LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (((1 / 16 : ℝ) : ℂ) + 1) :=
      funext (term_moebius_div _)
    rw [e]
    exact h
  have hne : ∀ s : ℂ, (-(1 / 16) : ℝ) ≤ s.re → s + 1 ≠ 0 := by
    intro s h h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have key := riesz_sum_bound (a := fun n => (ArithmeticFunction.moebius n : ℂ) / n)
    (σ₀ := -(1 / 16)) (c := 1 / 16) (Ψ := Ψ) (S := {0}) (B := 3 * C) (by norm_num) (by norm_num)
    hsumm (Set.countable_singleton 0) ?_ ?_ ?_ ?_ hx
  · refine key.trans ?_
    have : 0 ≤ x ^ (-(1 / 16) : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  ·
    intro s hs
    have hs' : (-(1 / 16) : ℝ) ≤ s.re := hs.1
    have hmaps : Set.MapsTo (fun z : ℂ => z + 1) {s : ℂ | (-(1 / 16) : ℝ) ≤ s.re ∧ s.re ≤ 1 / 16}
        {w : ℂ | 1 / 2 < w.re} := by
      intro z hz
      show (1 / 2 : ℝ) < (z + 1).re
      have := hz.1
      simp only [add_re, one_re]
      linarith
    have h1 : ContinuousWithinAt (fun z : ℂ => zetaInvReg (z + 1))
        {s : ℂ | (-(1 / 16) : ℝ) ≤ s.re ∧ s.re ≤ 1 / 16} s :=
      ((continuousOn_zetaInvReg hRH).comp
        (continuous_id.add continuous_const).continuousOn hmaps) s hs
    exact h1.div (continuousWithinAt_id.add continuousWithinAt_const) (hne s hs')
  ·
    intro s h1 h2 h3
    have hs0 : s ≠ 0 := h3
    have hs1 : s + 1 ≠ 1 := by
      intro h
      exact hs0 (by linear_combination h)
    have hd : DifferentiableAt ℂ zetaInvReg (s + 1) :=
      differentiableAt_zetaInvReg hRH (by simp only [add_re, one_re]; linarith) hs1
    have hd' : DifferentiableAt ℂ (fun z : ℂ => zetaInvReg (z + 1)) s :=
      hd.comp s (differentiableAt_id.add_const 1)
    exact hd'.div (differentiableAt_id.add_const 1) (hne s h1.le)
  ·
    intro t
    set s : ℂ := ((1 / 16 : ℝ) : ℂ) + t * I with hs
    have hre : s.re = 1 / 16 := by simp [hs]
    have hs0 : s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
    have hs1 : s + 1 ≠ 1 := by
      intro h
      exact hs0 (by linear_combination h)
    have hs10 : s + 1 ≠ 0 := hne s (by rw [hre]; norm_num)
    rw [hΨ]
    simp only
    rw [hL, LSeries_moebius_eq_inv (by simp only [add_re, one_re]; rw [hre]; norm_num),
      zetaInvReg_of_ne hs1]
    have : s + 1 - 1 = s := by ring
    rw [this, mul_inv]
    field_simp
  ·
    intro s h1 h2
    have hb := norm_zetaInvReg_mul_inv_le hG (w := s + 1)
      (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
    have him : (s + 1).im = s.im := by simp
    rw [him] at hb
    have heq : ‖Ψ s‖ = ‖zetaInvReg (s + 1)‖ * ‖s + 1‖⁻¹ := by
      rw [hΨ]
      simp only [norm_div]
      rw [div_eq_mul_inv]
    rw [heq]
    exact hb
theorem riesz_difference {a : ℕ → ℝ} {x h b : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hb0 : 0 ≤ b)
    (hb : ∀ n : ℕ, x < n → (n : ℝ) ≤ x + h → |a n| ≤ b) :
    |h * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
        - ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n))
            - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n))| ≤ b * h * (h + 1) := by
  have hxh : 0 ≤ x + h := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hIcc : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := fun N => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x + h - n)
        + ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n) := by
    rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have hfirst : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x + h - n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) + h * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hE : h * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
        - ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n))
            - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n))
      = -∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n) := by
    rw [hsplit, hfirst]
    ring
  rw [hE, abs_neg]
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, |a n * (x + h - n)| ≤ b * h := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : x < n := Nat.lt_of_floor_lt hn.1
    have h2 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff hxh).mp hn.2
    rw [abs_mul]
    have h3 : |x + h - n| ≤ h := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul (hb n h1 h2) h3 (abs_nonneg _) hb0
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le hxh
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  calc |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n)|
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, |a n * (x + h - n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b * h := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card * (b * h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (b * h) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = b * h * (h + 1) := by ring
theorem sum_bound_of_riesz_bound {a : ℕ → ℝ} {K θ : ℝ} (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hR : ∀ y : ℝ, 1 ≤ y → |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * (y - n)| ≤ K * y ^ θ)
    {x b : ℝ} (hx : 1 ≤ x) (hb0 : 0 ≤ b) (hb : ∀ n : ℕ, x < n → |a n| ≤ b) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n|
      ≤ 5 * K * x ^ (θ - 31 / 32) + 2 * b * x ^ (31 / 32 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set h : ℝ := x ^ (31 / 32 : ℝ) with hh
  have hh1 : 1 ≤ h := Real.one_le_rpow hx (by norm_num)
  have hhx : h ≤ x := by
    calc h ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hh0 : 0 < h := by linarith
  have hD := riesz_difference (a := a) (x := x) (h := h) (b := b) hx0.le hh0.le hb0
    (fun n hn _ => hb n hn)
  have h1 := hR (x + h) (by linarith)
  have h2 := hR x hx
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  have h3 : (x + h) ^ θ ≤ 4 * x ^ θ := by
    calc (x + h) ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow (by linarith) (by linarith) hθ0
      _ = 2 ^ θ * x ^ θ := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 ^ (2 : ℝ) * x ^ θ := by
          apply mul_le_mul_of_nonneg_right _ hxθ
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ2
      _ = 4 * x ^ θ := by norm_num
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n with hS
  set A : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n) with hA
  set B : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) with hB
  have h4 : |h * S| ≤ |A| + |B| + b * h * (h + 1) := by
    have e : h * S = (h * S - (A - B)) + A - B := by ring
    rw [e]
    calc |h * S - (A - B) + A - B| ≤ |h * S - (A - B) + A| + |B| := abs_sub _ _
      _ ≤ |h * S - (A - B)| + |A| + |B| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ b * h * (h + 1) + |A| + |B| := by gcongr
      _ = |A| + |B| + b * h * (h + 1) := by ring
  have h5 : |S| * h ≤ 5 * K * x ^ θ + 2 * b * h * h := by
    have e : |h * S| = |S| * h := by rw [abs_mul, abs_of_pos hh0, mul_comm]
    rw [← e]
    have h6 : |A| ≤ 4 * K * x ^ θ := by
      calc |A| ≤ K * (x + h) ^ θ := h1
        _ ≤ K * (4 * x ^ θ) := mul_le_mul_of_nonneg_left h3 hK
        _ = 4 * K * x ^ θ := by ring
    have h7 : b * h * (h + 1) ≤ 2 * b * h * h := by
      have : b * h * (h + 1) ≤ b * h * (2 * h) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h8 : x ^ (θ - 31 / 32) * h = x ^ θ := by
    rw [hh, ← Real.rpow_add hx0]
    congr 1
    ring
  have h9 : |S| * h ≤ (5 * K * x ^ (θ - 31 / 32) + 2 * b * h) * h := by
    calc |S| * h ≤ 5 * K * x ^ θ + 2 * b * h * h := h5
      _ = (5 * K * x ^ (θ - 31 / 32) + 2 * b * h) * h := by rw [← h8]; ring
  exact le_of_mul_le_mul_right h9 hh0
theorem moebius_sum_base (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ C * x ^ (31 / 32 : ℝ) := by
  obtain ⟨K, hK, hR⟩ := riesz_moebius_of_RH hRH
  refine ⟨5 * K + 2, by positivity, fun x hx => ?_⟩
  have hriesz : ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (y - n)|
        ≤ K * y ^ (31 / 16 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := hR y hy
    have e : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℂ) * (1 - (n : ℂ) / y))
        = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have e2 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (y - n)
        = y * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [e2, abs_mul, abs_of_pos hy0]
    have e3 : y ^ (31 / 16 : ℝ) = y * y ^ (15 / 16 : ℝ) := by
      rw [← Real.rpow_one_add' hy0.le (by norm_num)]
      norm_num
    rw [e3]
    calc y * |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y)|
        ≤ y * (K * y ^ (15 / 16 : ℝ)) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = K * (y * y ^ (15 / 16 : ℝ)) := by ring
  have hb : ∀ n : ℕ, x < n → |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    intro n _
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast this
  have key := sum_bound_of_riesz_bound (a := fun n => (ArithmeticFunction.moebius n : ℝ))
    (K := K) (θ := 31 / 16) hK.le (by norm_num) (by norm_num) hriesz hx zero_le_one hb
  have e : (31 / 16 - 31 / 32 : ℝ) = 31 / 32 := by norm_num
  rw [e] at key
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
      ≤ 5 * K * x ^ (31 / 32 : ℝ) + 2 * 1 * x ^ (31 / 32 : ℝ) := key
    _ = (5 * K + 2) * x ^ (31 / 32 : ℝ) := by ring
theorem moebius_div_sum_base (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n|
        ≤ C * x ^ (-(1 / 32) : ℝ) := by
  obtain ⟨K, hK, hR⟩ := riesz_moebius_div_of_RH hRH
  refine ⟨5 * K + 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hriesz : ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℝ) / n) * (y - n)|
        ≤ K * y ^ (15 / 16 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := hR y hy
    have e : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ((ArithmeticFunction.moebius n : ℂ) / n) * (1 - (n : ℂ) / y))
        = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have e2 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℝ) / n) * (y - n)
        = y * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [e2, abs_mul, abs_of_pos hy0]
    have e3 : y ^ (15 / 16 : ℝ) = y * y ^ (-(1 / 16) : ℝ) := by
      rw [← Real.rpow_one_add' hy0.le (by norm_num)]
      norm_num
    rw [e3]
    calc y * |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y)|
        ≤ y * (K * y ^ (-(1 / 16) : ℝ)) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = K * (y * y ^ (-(1 / 16) : ℝ)) := by ring
  have hb : ∀ n : ℕ, x < n → |(ArithmeticFunction.moebius n : ℝ) / n| ≤ 1 / x := by
    intro n hn
    have hn0 : (0 : ℝ) < n := lt_trans hx0 hn
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
    rw [abs_div, abs_of_pos hn0]
    calc |(ArithmeticFunction.moebius n : ℝ)| / n ≤ 1 / n := by gcongr
      _ ≤ 1 / x := one_div_le_one_div_of_le hx0 hn.le
  have key := sum_bound_of_riesz_bound (a := fun n => (ArithmeticFunction.moebius n : ℝ) / n)
    (K := K) (θ := 15 / 16) hK.le (by norm_num) (by norm_num) hriesz hx (by positivity) hb
  have e : (15 / 16 - 31 / 32 : ℝ) = -(1 / 32) := by norm_num
  rw [e] at key
  have e4 : 1 / x * x ^ (31 / 32 : ℝ) = x ^ (-(1 / 32) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
    norm_num
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n|
      ≤ 5 * K * x ^ (-(1 / 32) : ℝ) + 2 * (1 / x) * x ^ (31 / 32 : ℝ) := key
    _ = 5 * K * x ^ (-(1 / 32) : ℝ) + 2 * (1 / x * x ^ (31 / 32 : ℝ)) := by ring
    _ = (5 * K + 2) * x ^ (-(1 / 32) : ℝ) := by rw [e4]; ring
end BHB
end
end Src_BHB_MobiusAux3
section Src_BHB_MobiusAux4
noncomputable section
namespace BHB
def coprimeSum (κ : ℕ) (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n),
    (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ κ
theorem coprimeSum_zero (κ : ℕ) (S : Finset ℕ) : coprimeSum κ S 0 = 0 := by
  simp [coprimeSum]
theorem moebius_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ArithmeticFunction.moebius (p * m)
      = if p ∣ m then 0 else -ArithmeticFunction.moebius m := by
  split_ifs with h
  · apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    obtain ⟨k, rfl⟩ := h
    have hu : IsUnit p := hsq p ⟨k, by ring⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
  · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
theorem coprimeSum_insert (κ : ℕ) {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) (N : ℕ) :
    coprimeSum κ (insert p S) N
      = coprimeSum κ S N + ((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) (N / p) := by
  set f : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ κ with hf
  set A : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ S, ¬ q ∣ n) with hA
  set B : Finset ℕ := (Finset.Icc 1 (N / p)).filter (fun n => ∀ q ∈ S, ¬ q ∣ n) with hB
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : A.filter (fun n => ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => ∀ q ∈ insert p S, ¬ q ∣ n) := by
    rw [hA, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.forall_mem_insert]
    exact and_comm
  have h1' : B.filter (fun n => ¬ p ∣ n)
      = (Finset.Icc 1 (N / p)).filter (fun n => ∀ q ∈ insert p S, ¬ q ∣ n) := by
    rw [hB, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.forall_mem_insert]
    exact and_comm
  have h2 : A.filter (fun n => p ∣ n) = B.image (fun m => p * m) := by
    ext n
    simp only [hA, hB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hn1, hnN⟩, hgood⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hn1
        · exact hm
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]
        exact hnN
      · intro q hq hqm
        exact hgood q hq (Dvd.dvd.mul_left hqm p)
    · rintro ⟨m, ⟨⟨hm1, hmN⟩, hgood⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Dvd.intro m rfl⟩
      · exact Nat.mul_pos hp.pos hm1
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hmN
        exact hmN
      · intro q hq hqpm
        rcases (hS q hq).dvd_mul.mp hqpm with h | h
        · have : q = p := (Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp h
          exact hpS (this ▸ hq)
        · exact hgood q hq h
  have hinj : Set.InjOn (fun m => p * m) (B : Set ℕ) := fun a _ b _ hab =>
    Nat.eq_of_mul_eq_mul_left hp.pos hab
  have h3 : ∑ n ∈ A.filter (fun n => p ∣ n), f n
      = -(((p : ℝ) ^ κ)⁻¹ * ∑ m ∈ B.filter (fun m => ¬ p ∣ m), f m) := by
    have h3a : ∑ m ∈ B.filter (fun m => ¬ p ∣ m), f m
        = ∑ m ∈ B, if ¬ p ∣ m then f m else 0 := Finset.sum_filter _ _
    rw [h2, Finset.sum_image hinj, h3a, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hf]
    rw [moebius_prime_mul hp m]
    by_cases h : p ∣ m
    · rw [if_pos h, if_neg (not_not.mpr h)]
      simp
    · rw [if_neg h, if_pos h]
      push_cast
      rw [mul_pow]
      field_simp
  have h4 := Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n) f
  unfold coprimeSum
  rw [← h1, ← h1']
  rw [h3] at h4
  linarith
theorem coprimeSum_bound (κ : ℕ) {θ C : ℝ}
    (hbase : ∀ x : ℝ, 1 ≤ x → |coprimeSum κ ∅ ⌊x⌋₊| ≤ C * x ^ θ)
    (hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ < 1) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ x : ℝ, 1 ≤ x →
      |coprimeSum κ S ⌊x⌋₊|
        ≤ C * (∏ p ∈ S, (1 - (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ)⁻¹) * x ^ θ := by
  have hC : 0 ≤ C := by
    have := hbase 1 le_rfl
    rw [Real.one_rpow, mul_one] at this
    exact (abs_nonneg _).trans this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ x hx
    simpa using hbase x hx
  | insert p S hpS ih =>
    intro hprime x hx
    have hp : p.Prime := hprime p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have ihS := ih hS
    set q : ℝ := (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ with hq_def
    have hq1 : q < 1 := hq p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq0 : 0 < q := div_pos (Real.rpow_pos_of_pos hp0 _) (pow_pos hp0 _)
    have h1q : 0 < 1 - q := by linarith
    set P : ℝ := ∏ r ∈ S, (1 - (r : ℝ) ^ (-θ) / (r : ℝ) ^ κ)⁻¹ with hP
    have hPpos : 0 < P := by
      apply Finset.prod_pos
      intro r hr
      have := hq r (hS r hr)
      exact inv_pos.mpr (by linarith)
    set Bd : ℝ := C * P with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hinv1 : 1 ≤ (1 - q)⁻¹ := by
      rw [one_le_inv₀ h1q]
      linarith
    have claim : ∀ k : ℕ, ∀ y : ℝ, 1 ≤ y → y < 2 ^ k →
        |coprimeSum κ (insert p S) ⌊y⌋₊| ≤ Bd * (1 - q)⁻¹ * y ^ θ := by
      intro k
      induction k with
      | zero =>
        intro y hy1 hy2
        norm_num at hy2
        linarith
      | succ k ihk =>
        intro y hy1 hy2
        have hy0 : 0 < y := by linarith
        have hyθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
        have hrec := coprimeSum_insert κ hS hp hpS ⌊y⌋₊
        have hfloor : ⌊y⌋₊ / p = ⌊y / (p : ℝ)⌋₊ := (Nat.floor_div_natCast y p).symm
        rw [hfloor] at hrec
        have hS_y := ihS y hy1
        by_cases hyp : y / (p : ℝ) < 1
        ·
          have h0 : ⌊y / (p : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hyp
          rw [h0, coprimeSum_zero, mul_zero, add_zero] at hrec
          rw [hrec]
          calc |coprimeSum κ S ⌊y⌋₊| ≤ Bd * y ^ θ := hS_y
            _ = Bd * 1 * y ^ θ := by ring
            _ ≤ Bd * (1 - q)⁻¹ * y ^ θ := by gcongr
        · rw [not_lt] at hyp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hylt : y / (p : ℝ) < 2 ^ k := by
            rw [div_lt_iff₀ hp0]
            calc y < 2 ^ (k + 1) := hy2
              _ = 2 ^ k * 2 := by ring
              _ ≤ 2 ^ k * p := by gcongr
          have hih := ihk (y / p) hyp hylt
          have hdiv : (y / (p : ℝ)) ^ θ = y ^ θ * (p : ℝ) ^ (-θ) := by
            rw [Real.div_rpow hy0.le hp0.le, Real.rpow_neg hp0.le, div_eq_mul_inv]
          rw [hrec]
          have hpk : 0 < ((p : ℝ) ^ κ)⁻¹ := inv_pos.mpr (pow_pos hp0 _)
          calc |coprimeSum κ S ⌊y⌋₊
                + ((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊|
              ≤ |coprimeSum κ S ⌊y⌋₊|
                + |((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊| := abs_add_le _ _
            _ = |coprimeSum κ S ⌊y⌋₊|
                + ((p : ℝ) ^ κ)⁻¹ * |coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊| := by
                rw [abs_mul, abs_of_pos hpk]
            _ ≤ Bd * y ^ θ + ((p : ℝ) ^ κ)⁻¹ * (Bd * (1 - q)⁻¹ * (y / (p : ℝ)) ^ θ) := by
                gcongr
            _ = Bd * y ^ θ * (1 + q * (1 - q)⁻¹) := by
                rw [hdiv, hq_def]
                ring
            _ = Bd * (1 - q)⁻¹ * y ^ θ := by
                have : 1 + q * (1 - q)⁻¹ = (1 - q)⁻¹ := by
                  field_simp
                  ring
                rw [this]
                ring
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
    have hfin := claim k x hx hk
    rw [Finset.prod_insert hpS]
    calc |coprimeSum κ (insert p S) ⌊x⌋₊| ≤ Bd * (1 - q)⁻¹ * x ^ θ := hfin
      _ = C * ((1 - q)⁻¹ * P) * x ^ θ := by rw [hBd]; ring
theorem coprime_iff_forall_primeFactors {n d : ℕ} (hd : d ≠ 0) :
    Nat.Coprime n d ↔ ∀ p ∈ d.primeFactors, ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hp' := Nat.mem_primeFactors.mp hp
    have := Nat.eq_one_of_dvd_coprimes h hpn hp'.2.1
    exact hp'.1.one_lt.ne' this
  · intro h
    by_contra hcon
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcon
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) hpn
end BHB
end
end Src_BHB_MobiusAux4
section Src_BHB_Mobius
noncomputable section
namespace BHB
def mobiusF (δ : ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (δ - 1))⁻¹
@[simp] theorem mobiusF_one (δ : ℝ) : mobiusF δ 1 = 1 := by simp [mobiusF]
theorem prime_rpow_sub_one_lt_one {δ : ℝ} (hδ : δ < 1) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (δ - 1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
theorem one_le_mobiusF {δ : ℝ} (hδ : δ < 1) (d : ℕ) : 1 ≤ mobiusF δ d := by
  unfold mobiusF
  calc (1 : ℝ) = ∏ _p ∈ d.primeFactors, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (δ - 1))⁻¹ := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro p hp
        have hp' := (Nat.mem_primeFactors.mp hp).1
        have h1 := prime_rpow_sub_one_lt_one hδ hp'
        have h2 : (0 : ℝ) < (p : ℝ) ^ (δ - 1) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hp'.pos) _
        rw [one_le_inv₀ (by linarith)]
        linarith
theorem mobiusF_pos {δ : ℝ} (hδ : δ < 1) (d : ℕ) : 0 < mobiusF δ d :=
  lt_of_lt_of_le zero_lt_one (one_le_mobiusF hδ d)
theorem rpow_le_of_inv_cube_le {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (h : (a ^ 3)⁻¹ ≤ c ^ 4) :
    a ^ ((1 / 32 : ℝ) - 1) ≤ c := by
  have ha0 : 0 < a := by linarith
  have h1 : a ^ ((1 / 32 : ℝ) - 1) ≤ a ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hu : 0 ≤ a ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ha0.le _
  have h2 : (a ^ (-(3 / 4) : ℝ)) ^ 4 = (a ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (a ^ (-(3 / 4) : ℝ)) 4, ← Real.rpow_mul ha0.le,
      ← Real.rpow_natCast a 3, ← Real.rpow_neg ha0.le]
    norm_num
  have h3 : (a ^ (-(3 / 4) : ℝ)) ^ 4 ≤ c ^ 4 := by rw [h2]; exact h
  exact h1.trans ((pow_le_pow_iff_left₀ hu hc (by norm_num)).mp h3)
theorem coprimeSum_zero_eq {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    coprimeSum 0 d.primeFactors N
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) := by
  unfold coprimeSum
  have : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ d.primeFactors, ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d) :=
    Finset.filter_congr fun n _ => (coprime_iff_forall_primeFactors hd).symm
  rw [this]
  exact Finset.sum_congr rfl fun n _ => by simp
theorem coprimeSum_one_eq {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    coprimeSum 1 d.primeFactors N
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) / n := by
  unfold coprimeSum
  have : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ d.primeFactors, ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d) :=
    Finset.filter_congr fun n _ => (coprime_iff_forall_primeFactors hd).symm
  rw [this]
  exact Finset.sum_congr rfl fun n _ => by simp
theorem coprime_moebius_sum_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ)|
        ≤ C * mobiusF (1 / 32) d * x ^ (31 / 32 : ℝ) := by
  obtain ⟨C, hC, hbase⟩ := moebius_sum_base hRH
  refine ⟨C, hC, fun d hd x hx => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hbase' : ∀ y : ℝ, 1 ≤ y → |coprimeSum 0 ∅ ⌊y⌋₊| ≤ C * y ^ (31 / 32 : ℝ) := by
    intro y hy
    have := hbase y hy
    simpa [coprimeSum] using this
  have hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(31 / 32) : ℝ) / (p : ℝ) ^ 0 < 1 := by
    intro p hp
    rw [pow_zero, div_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have key := coprimeSum_bound 0 hbase' hq d.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) x hx
  rw [coprimeSum_zero_eq hd0] at key
  have hprod : ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-(31 / 32) : ℝ) / (p : ℝ) ^ 0)⁻¹
      = mobiusF (1 / 32) d := by
    unfold mobiusF
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [pow_zero, div_one]
    norm_num
  rw [hprod] at key
  exact key
theorem coprime_moebius_div_sum_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) / n|
        ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C, hC, hbase⟩ := moebius_div_sum_base hRH
  refine ⟨C, hC, fun d hd x hx => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hbase' : ∀ y : ℝ, 1 ≤ y → |coprimeSum 1 ∅ ⌊y⌋₊| ≤ C * y ^ (-(1 / 32) : ℝ) := by
    intro y hy
    have := hbase y hy
    simpa [coprimeSum] using this
  have hpow : ∀ p : ℕ, p.Prime →
      (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1 = (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [neg_neg, pow_one, Real.rpow_sub_one hp0]
  have hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1 < 1 := by
    intro p hp
    rw [hpow p hp]
    exact prime_rpow_sub_one_lt_one (by norm_num) hp
  have key := coprimeSum_bound 1 hbase' hq d.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) x hx
  rw [coprimeSum_one_eq hd0] at key
  have hprod : ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1)⁻¹
      = mobiusF (1 / 32) d := by
    unfold mobiusF
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hpow p (Nat.mem_primeFactors.mp hp).1]
  rw [hprod] at key
  exact key
theorem mobius_bounds_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
          ≤ C * x ^ (1 - 1 / 32 : ℝ)) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
            (ArithmeticFunction.moebius n : ℝ)|
          ≤ C * mobiusF (1 / 32) d * x ^ (1 - 1 / 32 : ℝ)) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
            (ArithmeticFunction.moebius n : ℝ) / n|
          ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := coprime_moebius_sum_le hRH
  obtain ⟨C₁, hC₁, h1⟩ := coprime_moebius_div_sum_le hRH
  have e : (1 - 1 / 32 : ℝ) = 31 / 32 := by norm_num
  have hF : ∀ d : ℕ, 0 < mobiusF (1 / 32) d := fun d => mobiusF_pos (by norm_num) d
  refine ⟨C₀ + C₁, by positivity, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 ≤ x ^ (31 / 32 : ℝ) := Real.rpow_nonneg (by linarith) _
    have := h0 1 le_rfl x hx
    simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, mobiusF_one, mul_one] at this
    rw [e]
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
        ≤ C₀ * x ^ (31 / 32 : ℝ) := this
      _ ≤ (C₀ + C₁) * x ^ (31 / 32 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hx0
          linarith
  · intro d hd x hx
    have hx0 : 0 ≤ x ^ (31 / 32 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [e]
    refine (h0 d hd x hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ hx0
    apply mul_le_mul_of_nonneg_right _ (hF d).le
    linarith
  · intro d hd x hx
    have hx0 : 0 ≤ x ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg (by linarith) _
    refine (h1 d hd x hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ hx0
    apply mul_le_mul_of_nonneg_right _ (hF d).le
    linarith
end BHB
end
end Src_BHB_Mobius
section Src_BHB_MainT1_CommonDefs
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
structure TameBy (F : ℝ → ℝ) (C : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 F
  zero : F 0 = 0
  bound : ∀ x : ℝ, 0 ≤ x → |F x| + |deriv F x| + |deriv (deriv F) x| ≤ C / (1 + x) ^ 4
def kapF (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x
def mom1 (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x * Real.log x
def Hsym (h : ℝ → ℝ) (x : ℝ) : ℝ := h x + h (-x)
def Mcop (d : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n
def MobiusHyp (C : ℝ) : Prop :=
  0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
    |Mcop d x| ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ)
theorem mobiusHyp_of_RH (hRH : RiemannHypothesis) : ∃ C : ℝ, MobiusHyp C := by
  obtain ⟨C, hC, -, -, h3⟩ := mobius_bounds_of_RH hRH
  exact ⟨C, hC, h3⟩
def LLsum (Q : ℝ → ℝ) (y kk : ℝ) (d j : ℕ) : ℝ :=
  ∑ l ∈ (Finset.Icc 1 ⌊y / kk⌋₊).filter (fun l => Nat.Coprime l d),
    (μ l : ℝ) / l * Q (Real.log (y / (kk * l)) / Real.log y) * Real.log l ^ j
def pprod (g : ℕ → ℝ) (k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, (1 + g p)
def TameWt (a : ℝ) (g : ℕ → ℝ) : Prop := ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ a / Real.sqrt p
end BHB.MT
end
end Src_BHB_MainT1_CommonDefs
section Src_BHB_MainT1_Basic
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
def Xk (T : ℝ) (k : ℕ) : ℝ := k * T / (2 * π)
def L0 (T : ℝ) : ℝ := Real.log (T / (2 * π))
def xk (θ T : ℝ) (k : ℕ) : ℝ := 1 - Real.log k / Real.log (ymol θ T)
def dPpoly (x : ℝ) : ℝ := (3 - 2 * x) / 2
def PPpoly (x : ℝ) : ℝ := 3 * x ^ 2 / 4 - x ^ 3 / 6
def vp (p : ℕ) : ℝ := (p : ℝ) * Real.log p ^ 2 / ((p : ℝ) - 1) ^ 2
def Hk (w : Weight) (T : ℝ) (k m : ℕ) : ℝ := Hsym w.h (2 * π * ((m : ℝ) / k) / T)
def kap2 (m : ℕ) : ℝ := ∑ n ∈ m.divisors, Λ n * Real.log n
def S0 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m else 0
def S1 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * Real.log m else 0
def S2 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * kap2 m else 0
def Sp (w : Weight) (T : ℝ) (k p : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * (padicValNat p m : ℝ) else 0
def Uk (w : Weight) (T : ℝ) (k l : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * acoef (k * l) (l * m) else 0
def Ik (w : Weight) (θ T : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun l => Nat.Coprime l k),
    (μ l : ℝ) / l * Ppoly (Real.log (ymol θ T / ((k : ℝ) * l)) / Real.log (ymol θ T))
      * Uk w T k l
def T4 (w : Weight) (θ T : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
    Real.log p ^ 2 * (S0 w T k + Sp w T k p)
      * (-(1 / (p : ℝ)) * LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0)
def Wmain (L₀ ly v : ℝ) : ℝ :=
  ((L₀ + v) ^ 2 / 2 - v * (L₀ + v)) * dPpoly (1 - v / ly) / ly
    + (L₀ + 2 * v) * Ppoly (1 - v / ly) - ly * PPpoly (1 - v / ly)
def Wprim (L₀ ly v : ℝ) : ℝ :=
  -((L₀ ^ 2 - v ^ 2) / 2) * Ppoly (1 - v / ly) - ly * (L₀ + v) * PPpoly (1 - v / ly)
def s1 (k : ℕ) : ℝ := ∑ e ∈ k.divisors, (1 + Real.log e) / e
def rho (θ T : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / φ k * mobiusF (1 / 32) k
    * (s1 k + Real.log T * ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ))
theorem log_ymol {T : ℝ} (hT : 0 < T) (θ : ℝ) : Real.log (ymol θ T) = θ * Real.log T := by
  unfold ymol
  exact Real.log_rpow hT θ
theorem ymol_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < ymol θ T := Real.rpow_pos_of_pos hT θ
theorem exp_log_ymol {T : ℝ} (hT : 0 < T) (θ : ℝ) : Real.exp (Real.log (ymol θ T)) = ymol θ T :=
  Real.exp_log (ymol_pos hT θ)
theorem L0_eq {T : ℝ} (hT : 0 < T) : L0 T = Real.log T - Real.log (2 * π) := by
  unfold L0
  rw [Real.log_div hT.ne' (by positivity)]
theorem Xk_pos {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) : 0 < Xk T k := by
  unfold Xk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  positivity
theorem log_Xk {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Xk T k) = L0 T + Real.log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Xk L0
  rw [mul_div_assoc, Real.log_mul hk0.ne' (by positivity)]
  ring
theorem mem_Krange {θ T : ℝ} {k : ℕ} : k ∈ Krange θ T ↔ 1 ≤ k ∧ k ≤ ⌊ymol θ T⌋₊ := by
  unfold Krange
  exact Finset.mem_Icc
theorem Ppoly_zero : Ppoly 0 = 0 := by unfold Ppoly; norm_num
theorem Ppoly_one : Ppoly 1 = 1 := by unfold Ppoly; norm_num
theorem PPpoly_zero : PPpoly 0 = 0 := by unfold PPpoly; norm_num
theorem PPpoly_one : PPpoly 1 = 7 / 12 := by unfold PPpoly; norm_num
theorem hasDerivAt_Ppoly (x : ℝ) : HasDerivAt Ppoly (dPpoly x) x := by
  have h : HasDerivAt (fun x : ℝ => (3 * x - x ^ 2) / 2)
      ((3 * 1 - (2 : ℕ) * x ^ (2 - 1) * 1) / 2) x :=
    (((hasDerivAt_id' x).const_mul 3).sub ((hasDerivAt_id' x).pow 2)).div_const 2
  have e : Ppoly = fun x : ℝ => (3 * x - x ^ 2) / 2 := rfl
  rw [e]
  convert h using 1
  unfold dPpoly
  norm_num
theorem hasDerivAt_dPpoly (x : ℝ) : HasDerivAt dPpoly (-1) x := by
  have h : HasDerivAt (fun x : ℝ => (3 - 2 * x) / 2) ((0 - 2 * 1) / 2) x :=
    ((hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).div_const 2
  have e : dPpoly = fun x : ℝ => (3 - 2 * x) / 2 := rfl
  rw [e]
  convert h using 1
  norm_num
theorem hasDerivAt_PPpoly (x : ℝ) : HasDerivAt PPpoly (Ppoly x) x := by
  have h : HasDerivAt (fun x : ℝ => 3 * x ^ 2 / 4 - x ^ 3 / 6)
      (3 * ((2 : ℕ) * x ^ (2 - 1) * 1) / 4 - (3 : ℕ) * x ^ (3 - 1) * 1 / 6) x :=
    ((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 4).sub
      (((hasDerivAt_id' x).pow 3).div_const 6)
  have e : PPpoly = fun x : ℝ => 3 * x ^ 2 / 4 - x ^ 3 / 6 := rfl
  rw [e]
  convert h using 1
  unfold Ppoly
  norm_num
  ring
theorem deriv_Ppoly : deriv Ppoly = dPpoly := funext fun x => (hasDerivAt_Ppoly x).deriv
theorem deriv_dPpoly : deriv dPpoly = fun _ => (-1 : ℝ) :=
  funext fun x => (hasDerivAt_dPpoly x).deriv
theorem contDiff_Ppoly : ContDiff ℝ 2 Ppoly := by
  unfold Ppoly
  fun_prop
theorem Ppoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 := by
  unfold Ppoly
  constructor <;> nlinarith
theorem dPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ dPpoly x ∧ dPpoly x ≤ 3 / 2 := by
  unfold dPpoly
  constructor <;> linarith
theorem PPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ PPpoly x ∧ PPpoly x ≤ 1 := by
  unfold PPpoly
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem one_le_div_totient {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (k : ℝ) / φ k := by
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk
  rw [one_le_div hφ]
  exact_mod_cast Nat.totient_le k
theorem one_le_s1 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ s1 k := by
  unfold s1
  have h1 : (1 : ℕ) ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
  have hnn : ∀ e ∈ k.divisors, 0 ≤ (1 + Real.log e) / (e : ℝ) := by
    intro e _
    have := Real.log_natCast_nonneg e
    positivity
  have h := Finset.single_le_sum hnn h1
  simpa using h
theorem one_le_rho {θ T : ℝ} (hT : 1 ≤ T) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ rho θ T k := by
  unfold rho
  have h1 := one_le_div_totient hk
  have h2 : 1 ≤ mobiusF (1 / 32) k := one_le_mobiusF (by norm_num) k
  have h3 := one_le_s1 hk
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have h4 : 0 ≤ Real.log T * ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ) :=
    mul_nonneg (Real.log_nonneg hT) (Real.rpow_nonneg (by positivity) _)
  have h5 : 1 ≤ (k : ℝ) / φ k * mobiusF (1 / 32) k := one_le_mul_of_one_le_of_one_le h1 h2
  exact one_le_mul_of_one_le_of_one_le h5 (by linarith)
end BHB.MT
end
end Src_BHB_MainT1_Basic
section Src_BHB_MainT1_CommonMobiusC0
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem Mcop_of_lt_one (d : ℕ) {x : ℝ} (hx : x < 1) : Mcop d x = 0 := by
  unfold Mcop
  have h : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [h]
  simp
theorem Mcop_eq_coprimeSum {d : ℕ} (hd : d ≠ 0) (x : ℝ) :
    Mcop d x = coprimeSum 1 d.primeFactors ⌊x⌋₊ :=
  (coprimeSum_one_eq hd ⌊x⌋₊).symm
theorem measurable_Mcop (d : ℕ) : Measurable (Mcop d) := by
  have h : Mcop d = (fun N : ℕ => ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n) ∘ (Nat.floor : ℝ → ℕ) := by
    funext x
    rfl
  rw [h]
  exact measurable_from_nat.comp Nat.measurable_floor
theorem Mcop_mul_prime {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hpd : ¬ p ∣ d) (x : ℝ) :
    Mcop (d * p) x = Mcop d x + 1 / (p : ℝ) * Mcop (d * p) (x / p) := by
  have hd0 : d ≠ 0 := by omega
  have hdp0 : d * p ≠ 0 := Nat.mul_ne_zero hd0 hp.ne_zero
  have hpf : (d * p).primeFactors = insert p d.primeFactors := by
    rw [Nat.primeFactors_mul hd0 hp.ne_zero, hp.primeFactors, Finset.union_comm,
      Finset.insert_eq]
  rw [Mcop_eq_coprimeSum hdp0, Mcop_eq_coprimeSum hdp0, Mcop_eq_coprimeSum hd0, hpf,
    coprimeSum_insert 1 (fun q hq => (Nat.mem_primeFactors.mp hq).1) hp
      (fun h => hpd (Nat.mem_primeFactors.mp h).2.1), Nat.floor_div_natCast]
  simp
namespace MC
theorem abs_Mcop_div_le {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    |Mcop d x / x| ≤ C₀ * mobiusF (1 / 32) d * x ^ (-(1 / 32) - 1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [abs_div, abs_of_pos hx0, Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hM.2 d hd x hx) hx0.le
theorem integrableOn_bound (c : ℝ) :
    IntegrableOn (fun x : ℝ => c * x ^ (-(1 / 32) - 1 : ℝ)) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
end MC
theorem integrableOn_Mcop_div {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi 1) := by
  refine Integrable.mono' (MC.integrableOn_bound (C₀ * mobiusF (1 / 32) d))
    ((measurable_Mcop d).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact MC.abs_Mcop_div_le hM hd (le_of_lt hx)
namespace MC
theorem partial_sums_isBigO {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ r := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k) =O[Filter.atTop]
      fun n : ℕ => 1 + Real.log (n : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(μ k : ℂ) / k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          have hmu : ‖((μ k : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          calc ‖((μ k : ℤ) : ℂ)‖ * ((k : ℝ))⁻¹ ≤ 1 * ((k : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hmu (by positivity)
            _ = ((k : ℝ))⁻¹ := one_mul _
      _ = ((harmonic n : ℚ) : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have h2 : (fun x : ℝ => 1 + Real.log x) =O[Filter.atTop] fun x : ℝ => x ^ r := by
    apply Asymptotics.IsBigO.add
    · apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, norm_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.one_le_rpow hx hr.le
    · exact (isLittleO_log_rpow_atTop hr).isBigO
  exact h1.trans (h2.comp_tendsto tendsto_natCast_atTop_atTop)
end MC
theorem mul_integral_Mcop_one {s : ℝ} (hs : 0 < s) :
    (s : ℂ) * ∫ x in Set.Ioi (1 : ℝ), ((Mcop 1 x : ℝ) : ℂ) * (x : ℂ) ^ (-((s : ℂ) + 1))
      = (riemannZeta (1 + s))⁻¹ := by
  set f : ℕ → ℂ := fun n => (μ n : ℂ) / n with hf
  have hre : 1 < ((s : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hsum : LSeriesSummable f (s : ℂ) := by
    have h1 : LSeriesSummable (fun n => (μ n : ℂ)) ((s : ℂ) + 1) := LSeriesSummable_moebius hre
    unfold LSeriesSummable at h1 ⊢
    exact h1.congr (fun n => (term_moebius_div (s : ℂ) n).symm)
  have hL : LSeries f (s : ℂ) = (riemannZeta (1 + s))⁻¹ := by
    have h1 : LSeries f (s : ℂ) = LSeries (fun n => (μ n : ℂ)) ((s : ℂ) + 1) := by
      unfold LSeries
      exact tsum_congr (term_moebius_div (s : ℂ))
    rw [h1, LSeries_moebius_eq_inv hre, add_comm]
  have key := LSeries_eq_mul_integral f (r := s / 2) (by positivity) (s := (s : ℂ))
    (by simp only [Complex.ofReal_re]; linarith) hsum (MC.partial_sums_isBigO (by positivity))
  rw [← hL, key]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hM1 : ((Mcop 1 x : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k := by
    unfold Mcop
    simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, hf]
    push_cast
    rfl
  simp only [hM1]
theorem integral_Mcop_one {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x = 1 := by
  set I : ℝ → ℝ := fun s => ∫ x in Set.Ioi (1 : ℝ), Mcop 1 x * x ^ (-(s + 1)) with hI
  have h1 : ∀ s : ℝ, 0 < s → ((I s : ℝ) : ℂ) = zetaInvReg (1 + (s : ℂ)) := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hne : (1 : ℂ) + s ≠ 1 := by
      intro h
      apply hs0
      linear_combination h
    have hcast : ((I s : ℝ) : ℂ)
        = ∫ x in Set.Ioi (1 : ℝ), ((Mcop 1 x : ℝ) : ℂ) * (x : ℂ) ^ (-((s : ℂ) + 1)) := by
      rw [hI]
      simp only
      rw [← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx)
      simp only
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
      push_cast
      rfl
    rw [zetaInvReg_of_ne hne, hcast, mul_inv, ← mul_integral_Mcop_one hs, add_sub_cancel_left,
      ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have h2 : Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => C₀ * mobiusF (1 / 32) 1 * x ^ (-(1 / 32) - 1 : ℝ))
    · exact Filter.Eventually.of_forall fun s =>
        ((measurable_Mcop 1).mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hs' : (0 : ℝ) < s := hs
      have hpow : x ^ (-(s + 1)) ≤ x⁻¹ := by
        rw [← Real.rpow_neg_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hpow0 : 0 ≤ x ^ (-(s + 1)) := Real.rpow_nonneg hx0.le _
      calc ‖Mcop 1 x * x ^ (-(s + 1))‖ = |Mcop 1 x| * x ^ (-(s + 1)) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow0]
        _ ≤ |Mcop 1 x| * x⁻¹ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |Mcop 1 x / x| := by rw [abs_div, abs_of_pos hx0, div_eq_mul_inv]
        _ ≤ _ := MC.abs_Mcop_div_le hM le_rfl hx1
    · exact MC.integrableOn_bound _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
      have hc : ContinuousAt (fun s : ℝ => Mcop 1 x * x ^ (-(s + 1))) 0 :=
        continuousAt_const.mul
          (continuousAt_const.rpow (by fun_prop) (Or.inl hx0.ne'))
      have ht := hc.tendsto
      simp only [zero_add, Real.rpow_neg_one] at ht
      rw [div_eq_mul_inv]
      exact ht.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun s : ℝ => zetaInvReg (1 + (s : ℂ))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    have hc : ContinuousAt (fun s : ℝ => zetaInvReg (1 + (s : ℂ))) 0 := by
      apply ContinuousAt.comp (g := zetaInvReg) (f := fun s : ℝ => (1 : ℂ) + (s : ℂ))
      · simpa using continuousAt_zetaInvReg_one
      · fun_prop
    have ht := hc.tendsto
    simp only [Complex.ofReal_zero, add_zero, zetaInvReg_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h4 : Filter.Tendsto (fun s : ℝ => ((I s : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp h2
  have h5 : Filter.Tendsto (fun s : ℝ => ((I s : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h1 s hs).symm
  have h6 := tendsto_nhds_unique h4 h5
  exact_mod_cast h6
namespace MC
theorem div_totient_eq_prod {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) / φ d = ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := Nat.totient_eq_mul_prod_factors d
  have h' : ((φ d : ℕ) : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa using h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [h', Finset.prod_inv_distrib, div_mul_eq_div_div, div_self hd', one_div]
theorem integral_Mcop_mul_prime {C₀ : ℝ} (hM : MobiusHyp C₀) {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (∫ x in Set.Ioi (1 : ℝ), Mcop (d * p) x / x) * (1 - (p : ℝ)⁻¹)
      = ∫ x in Set.Ioi (1 : ℝ), Mcop d x / x := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hdp : 1 ≤ d * p := Nat.mul_pos hd hp.pos
  have hi1 := integrableOn_Mcop_div hM hd
  have hi2 := integrableOn_Mcop_div hM hdp
  set g : ℝ → ℝ := fun t => Mcop (d * p) t / t with hg
  have hshift : ∫ x in Set.Ioi (1 : ℝ), g ((p : ℝ)⁻¹ * x)
      = (p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x := by
    rw [integral_comp_mul_left_Ioi g 1 (inv_pos.mpr hp0), mul_one, inv_inv, smul_eq_mul]
    congr 1
    have hIci : ∫ x in Set.Ioi (1 : ℝ), g x = ∫ x in Set.Ici (1 : ℝ), g x :=
      integral_Ici_eq_integral_Ioi.symm
    rw [hIci]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx
      exact lt_of_lt_of_le (inv_lt_one_of_one_lt₀ hp1) hx
    · intro x hx
      have hx1 : x < 1 := not_le.mp hx.2
      simp only [hg, Mcop_of_lt_one _ hx1, zero_div]
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      g x = Mcop d x / x + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    simp only [hg]
    rw [Mcop_mul_prime hd hp hpd x]
    rw [show x / (p : ℝ) = (p : ℝ)⁻¹ * x by ring]
    field_simp
  have hi3 : IntegrableOn (fun x : ℝ => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)))
      (Set.Ioi 1) := by
    refine (hi2.sub hi1).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hpt x hx]
    ring
  have hmain : ∫ x in Set.Ioi (1 : ℝ), g x
      = (∫ x in Set.Ioi (1 : ℝ), Mcop d x / x)
        + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x)) := by
    calc ∫ x in Set.Ioi (1 : ℝ), g x
        = ∫ x in Set.Ioi (1 : ℝ),
            (Mcop d x / x + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x))) :=
          setIntegral_congr_fun measurableSet_Ioi hpt
      _ = (∫ x in Set.Ioi (1 : ℝ), Mcop d x / x)
            + ∫ x in Set.Ioi (1 : ℝ), (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)) :=
          integral_add hi1 hi3
      _ = _ := by rw [integral_const_mul, integral_const_mul, hshift]
  have hp' : (p : ℝ) ≠ 0 := hp0.ne'
  have e : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x))
      = (p : ℝ)⁻¹ * ∫ x in Set.Ioi (1 : ℝ), g x := by
    field_simp
  rw [e] at hmain
  linear_combination hmain
theorem integral_Mcop_prod {C₀ : ℝ} (hM : MobiusHyp C₀) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop (∏ p ∈ S, p) x / x = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simpa using integral_Mcop_one hM
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hd : 1 ≤ ∏ q ∈ S, q :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).ne_zero)
    have hpd : ¬ p ∣ ∏ q ∈ S, q := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS' q hq)).mp hpq
      exact hpS (hpq' ▸ hq)
    have key := integral_Mcop_mul_prime hM hd hp hpd
    rw [ih hS'] at key
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hne : (1 - (p : ℝ)⁻¹) ≠ 0 := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, mul_comm p, ← key,
      mul_comm _ (1 - (p : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end MC
theorem integral_Mcop_div {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop d x / x = (d : ℝ) / φ d := by
  have hd0 : d ≠ 0 := by omega
  have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrad : (∏ p ∈ d.primeFactors, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
  have hM' : ∀ x : ℝ, Mcop d x = Mcop (∏ p ∈ d.primeFactors, p) x := by
    intro x
    rw [Mcop_eq_coprimeSum hd0, Mcop_eq_coprimeSum hrad, Nat.primeFactors_prod hpr]
  simp_rw [hM']
  rw [MC.integral_Mcop_prod hM _ hpr, MC.div_totient_eq_prod hd0]
end BHB.MT
end
end Src_BHB_MainT1_CommonMobiusC0
section Src_BHB_MainT1_CommonMobius
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem sum_moebius_div_eq_integral (d : ℕ) {z : ℝ} (hz : 1 ≤ z) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) :
    ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n * G (Real.log n)
      = G (Real.log z) * Mcop d z - ∫ x in (1 : ℝ)..z, Mcop d x * deriv G (Real.log x) / x := by
  set c : ℕ → ℝ := fun n => if Nat.Coprime n d then (μ n : ℝ) / n else 0 with hc
  set f : ℝ → ℝ := fun t => G (Real.log t) with hf
  have hc0 : c 0 = 0 := by simp [hc]
  have hIcc : ∀ N : ℕ, Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    intro N
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hA : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Mcop d t := by
    intro t
    unfold Mcop
    rw [Finset.sum_filter, hIcc, Finset.sum_insert (by simp), hc0, zero_add]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (deriv G (Real.log t) * t⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt G (deriv G (Real.log t)) (Real.log t) :=
      (hG.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact h1.comp t (Real.hasDerivAt_log ht.ne')
  have hf_diff : ∀ t ∈ Set.Icc 1 z, DifferentiableAt ℝ f t := fun t ht =>
    (hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 z) := by
    have hne : ∀ t ∈ Set.Icc 1 z, t ≠ 0 := fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hcont : ContinuousOn (fun t : ℝ => deriv G (Real.log t) * t⁻¹) (Set.Icc 1 z) := by
      apply ContinuousOn.mul
      · exact (hG.continuous_deriv le_rfl).comp_continuousOn
          (Real.continuousOn_log.mono fun t ht => hne t ht)
      · exact continuousOn_inv₀.mono fun t ht => hne t ht
    exact hcont.integrableOn_Icc.congr_fun
      (fun t ht => ((hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).deriv).symm) measurableSet_Icc
  have key := sum_mul_eq_sub_integral_mul₀ c hc0 z hf_diff hf_int
  rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add, ← hIcc, hA] at key
  have hL : ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n * G (Real.log n) = ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, f k * c k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc, hf]
    split_ifs
    · ring
    · ring
  rw [hL, key, intervalIntegral.integral_of_le hz]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [hA, (hderiv t (lt_trans zero_lt_one ht.1)).deriv]
  ring
theorem integral_rpow_tail {z : ℝ} (hz : 1 ≤ z) :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 32) - 1 : ℝ)) (Set.Ioi z) ∧
    ∫ x in Set.Ioi z, x ^ (-(1 / 32) - 1 : ℝ) = 32 * z ^ (-(1 / 32) : ℝ) := by
  have hz0 : 0 < z := by linarith
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) hz0, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) hz0]
  have e : (-(1 / 32) - 1 + 1 : ℝ) = -(1 / 32) := by norm_num
  rw [e]
  ring
namespace MO
theorem hasDerivAt_prim {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
      (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 32 * Real.log x + 1024) (32 * x⁻¹) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul 32).add_const 1024
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 32) : ℝ))
      (-(1 / 32) * x ^ (-(1 / 32) - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h3 := (h1.fun_mul h2).fun_neg
  refine h3.congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring
theorem tendsto_prim :
    Filter.Tendsto (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 32 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 32) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Filter.Tendsto
      (fun x : ℝ => -(32 * (Real.log x / x ^ (1 / 32 : ℝ)) + 1024 * x ^ (-(1 / 32) : ℝ)))
      Filter.atTop (nhds (-(32 * 0 + 1024 * 0))) :=
    ((h1.const_mul 32).add (h2.const_mul 1024)).neg
  have e : (-(32 * 0 + 1024 * 0) : ℝ) = 0 := by norm_num
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le]
  ring
end MO
theorem integral_rpow_log :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 / 32) - 1 : ℝ) * Real.log x = 1024 := by
  have hcont : ContinuousWithinAt
      (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ))) (Set.Ici 1) 1 :=
    (MO.hasDerivAt_prim zero_lt_one).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
        (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) x :=
    fun x hx => MO.hasDerivAt_prim (lt_trans zero_lt_one hx)
  have hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) * Real.log x :=
    fun x hx => mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _)
      (Real.log_nonneg (le_of_lt hx))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos MO.tendsto_prim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos MO.tendsto_prim]
  simp
namespace MO
theorem abs_deriv_sub_le {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) {B L : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 L, |deriv (deriv G) v| ≤ B) {v : ℝ} (hv : v ∈ Set.Icc 0 L) :
    |deriv G v - deriv G 0| ≤ B * v := by
  have hd : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hv.1.trans hv.2⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv G) (s := Set.Icc 0 L)
    (fun x _ => hd x) (fun x hx => by rw [Real.norm_eq_abs]; exact hB x hx) (convex_Icc 0 L) h0 hv
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hv.1] at h
theorem mobius_moment_explicit {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) {z : ℝ}
    (hz : 1 ≤ z) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) {B : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 (Real.log z), |deriv (deriv G) v| ≤ B) :
    |∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n * G (Real.log n)
        - (-(deriv G 0) * ((d : ℝ) / φ d) + G (Real.log z) * Mcop d z)|
      ≤ 1024 * C₀ * mobiusF (1 / 32) d * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hz0 : 0 < z := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hlogz⟩)
  set K : ℝ := C₀ * mobiusF (1 / 32) d with hK
  have hK0 : 0 < K := mul_pos hC₀ hF
  have hint : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi 1) := integrableOn_Mcop_div hM hd
  have hint_z : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi z) :=
    hint.mono_set (Set.Ioi_subset_Ioi hz)
  have hint_c : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioc 1 z) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hsplit : (d : ℝ) / φ d
      = (∫ x in Set.Ioc 1 z, Mcop d x / x) + ∫ x in Set.Ioi z, Mcop d x / x := by
    rw [← integral_Mcop_div hM hd, ← Set.Ioc_union_Ioi_eq_Ioi hz]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_c hint_z
  set R : ℝ → ℝ := fun x => deriv G (Real.log x) - deriv G 0 with hR
  have hRle : ∀ x ∈ Set.Ioc 1 z, |R x| ≤ B * Real.log x := by
    intro x hx
    exact abs_deriv_sub_le hG hB
      ⟨Real.log_nonneg hx.1.le, Real.log_le_log (lt_trans zero_lt_one hx.1) hx.2⟩
  have hR_int : IntegrableOn (fun x : ℝ => Mcop d x / x * R x) (Set.Ioc 1 z) := by
    have hRc : ContinuousOn R (Set.Icc 1 z) := by
      apply ContinuousOn.sub _ continuousOn_const
      exact (hG.continuous_deriv (by norm_num)).comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have h1 : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Icc 1 z) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr hint_c
    exact (h1.mul_continuousOn hRc isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hI : ∫ x in (1 : ℝ)..z, Mcop d x * deriv G (Real.log x) / x
      = deriv G 0 * (∫ x in Set.Ioc 1 z, Mcop d x / x)
        + ∫ x in Set.Ioc 1 z, Mcop d x / x * R x := by
    rw [intervalIntegral.integral_of_le hz, ← integral_const_mul,
      ← integral_add (hint_c.const_mul _) hR_int]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp only [hR]
    ring
  rw [sum_moebius_div_eq_integral d hz (hG.of_le (by norm_num)), hI, hsplit]
  have e : G (Real.log z) * Mcop d z
        - (deriv G 0 * (∫ x in Set.Ioc 1 z, Mcop d x / x)
          + ∫ x in Set.Ioc 1 z, Mcop d x / x * R x)
        - (-(deriv G 0) * ((∫ x in Set.Ioc 1 z, Mcop d x / x)
          + ∫ x in Set.Ioi z, Mcop d x / x) + G (Real.log z) * Mcop d z)
      = deriv G 0 * (∫ x in Set.Ioi z, Mcop d x / x)
        - ∫ x in Set.Ioc 1 z, Mcop d x / x * R x := by ring
  rw [e]
  have hb1 : |∫ x in Set.Ioi z, Mcop d x / x| ≤ K * (32 * z ^ (-(1 / 32) : ℝ)) := by
    obtain ⟨hi, hv⟩ := integral_rpow_tail hz
    rw [← hv, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact MC.abs_Mcop_div_le hM hd (hz.trans (le_of_lt hx))
  have hb2 : |∫ x in Set.Ioc 1 z, Mcop d x / x * R x| ≤ K * B * 1024 := by
    obtain ⟨hi, hv⟩ := integral_rpow_log
    have hi' : IntegrableOn
        (fun x : ℝ => K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x)) (Set.Ioi 1) :=
      hi.const_mul _
    calc |∫ x in Set.Ioc 1 z, Mcop d x / x * R x|
        ≤ ∫ x in Set.Ioc 1 z, K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by
          rw [← Real.norm_eq_abs]
          apply norm_integral_le_of_norm_le (hi'.mono_set Set.Ioc_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := MC.abs_Mcop_div_le hM hd (le_of_lt hx.1)
          have h2 := hRle x hx
          have hx0 : 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) :=
            Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _
          calc |Mcop d x / x| * |R x| ≤ (K * x ^ (-(1 / 32) - 1 : ℝ)) * (B * Real.log x) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK0.le hx0)
            _ = K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by ring
      _ ≤ ∫ x in Set.Ioi 1, K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by
          apply setIntegral_mono_set hi' _ Set.Ioc_subset_Ioi_self.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) :=
            Real.rpow_nonneg (lt_trans zero_lt_one hx).le _
          exact mul_nonneg (mul_nonneg hK0.le hB0)
            (mul_nonneg hx0 (Real.log_nonneg (le_of_lt hx)))
      _ = K * B * 1024 := by rw [integral_const_mul, hv]
  have hzp : 0 ≤ z ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg hz0.le _
  calc |deriv G 0 * (∫ x in Set.Ioi z, Mcop d x / x) - ∫ x in Set.Ioc 1 z, Mcop d x / x * R x|
      ≤ |deriv G 0| * |∫ x in Set.Ioi z, Mcop d x / x|
        + |∫ x in Set.Ioc 1 z, Mcop d x / x * R x| := by
        rw [← abs_mul]
        exact abs_sub _ _
    _ ≤ |deriv G 0| * (K * (32 * z ^ (-(1 / 32) : ℝ))) + K * B * 1024 :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)) hb2
    _ ≤ 1024 * K * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
        have h : 0 ≤ K * (|deriv G 0| * z ^ (-(1 / 32) : ℝ)) :=
          mul_nonneg hK0.le (mul_nonneg (abs_nonneg _) hzp)
        nlinarith
    _ = 1024 * C₀ * mobiusF (1 / 32) d * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
        rw [hK]
        ring
end MO
namespace MO
theorem deriv_mul_pow_zero {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 0) = q1 ∧ deriv (deriv (fun v => q v * v ^ 0)) = q2 := by
  have e : (fun v => q v * v ^ 0) = q := by
    funext v
    rw [pow_zero, mul_one]
  have e1 : deriv q = q1 := funext fun v => (h1 v).deriv
  rw [e, e1]
  exact ⟨rfl, funext fun v => (h2 v).deriv⟩
theorem deriv_mul_pow_one {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 1) = (fun v => q1 v * v + q v) ∧
    deriv (deriv (fun v => q v * v ^ 1)) = fun v => q2 v * v + 2 * q1 v := by
  have e : (fun v => q v * v ^ 1) = fun v => q v * v := by
    funext v
    rw [pow_one]
  have e1 : deriv (fun v => q v * v) = fun v => q1 v * v + q v := by
    funext v
    have h := (h1 v).fun_mul (hasDerivAt_id' v)
    exact h.deriv.trans (by ring)
  rw [e, e1]
  refine ⟨rfl, ?_⟩
  funext v
  have h := ((h2 v).fun_mul (hasDerivAt_id' v)).fun_add (h1 v)
  exact h.deriv.trans (by ring)
theorem deriv_mul_pow_two {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 2) = (fun v => q1 v * v ^ 2 + 2 * q v * v) ∧
    deriv (deriv (fun v => q v * v ^ 2))
      = fun v => q2 v * v ^ 2 + 4 * q1 v * v + 2 * q v := by
  have hp : ∀ v : ℝ, HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by
    intro v
    have h := hasDerivAt_pow 2 v
    simpa using h
  have e1 : deriv (fun v => q v * v ^ 2) = fun v => q1 v * v ^ 2 + 2 * q v * v := by
    funext v
    have h := (h1 v).fun_mul (hp v)
    exact h.deriv.trans (by ring)
  rw [e1]
  refine ⟨rfl, ?_⟩
  funext v
  have h := ((h2 v).fun_mul (hp v)).fun_add
    (((h1 v).const_mul 2).fun_mul (hasDerivAt_id' v))
  exact h.deriv.trans (by ring)
theorem LLsum_eq_sum (Q : ℝ → ℝ) {y kk : ℝ} (hy : 0 < y) (hkk : 0 < kk) (d j : ℕ) :
    LLsum Q y kk d j = ∑ n ∈ (Finset.Icc 1 ⌊y / kk⌋₊).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n * (Q (Real.log (y / kk) / Real.log y - Real.log n / Real.log y)
        * Real.log n ^ j) := by
  unfold LLsum
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
  have hl0 : (l : ℝ) ≠ 0 := by
    have : (0 : ℝ) < l := by exact_mod_cast hl1
    exact this.ne'
  have e : Real.log (y / (kk * l)) / Real.log y
      = Real.log (y / kk) / Real.log y - Real.log l / Real.log y := by
    rw [← div_div, Real.log_div (div_pos hy hkk).ne' hl0, sub_div]
  rw [e]
  ring
theorem final_le {C₀ F B S E : ℝ} (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hE : E ≤ 7 * (B * S)) :
    1024 * C₀ * F * E ≤ 7168 * C₀ * B * F * S := by
  calc 1024 * C₀ * F * E ≤ 1024 * C₀ * F * (7 * (B * S)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 7168 * C₀ * B * F * S := by ring
end MO
theorem LLsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, ∀ (Q : ℝ → ℝ) (B : ℝ),
    ContDiff ℝ 2 Q → Q 0 = 0 →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |Q x| + |deriv Q x| + |deriv (deriv Q) x| ≤ B) →
    ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ, 1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Q y kk d 0
          - (d : ℝ) / φ d * deriv Q (Real.log (y / kk) / Real.log y) / Real.log y|
        ≤ A * B * mobiusF (1 / 32) d
            * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) ∧
      |LLsum Q y kk d 1 + (d : ℝ) / φ d * Q (Real.log (y / kk) / Real.log y)|
        ≤ A * B * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) + 1 / Real.log y) ∧
      |LLsum Q y kk d 2| ≤ A * B * mobiusF (1 / 32) d := by
  refine ⟨7168 * C₀, ?_⟩
  intro Q B hQ hQ0 hQB y hy kk hkk hkky d hd
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hy0 : 0 < y := by linarith
  have hkk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set ly := Real.log y with hly_def
  set z := y / kk with hz_def
  have hz : 1 ≤ z := (one_le_div hkk0).mpr hkky
  have hz0 : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hzy : Real.log z ≤ ly := Real.log_le_log hz0 (div_le_self hy0.le hkk)
  set x := Real.log z / ly with hx_def
  have hx0 : 0 ≤ x := div_nonneg hlogz hly.le
  have hx1 : x ≤ 1 := (div_le_one hly).mpr hzy
  have hQb : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |Q u| ≤ B ∧ |deriv Q u| ≤ B ∧ |deriv (deriv Q) u| ≤ B := by
    intro u hu
    have h := hQB u hu
    have a1 := abs_nonneg (Q u)
    have a2 := abs_nonneg (deriv Q u)
    have a3 := abs_nonneg (deriv (deriv Q) u)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hQb 0 ⟨le_rfl, zero_le_one⟩).1
  have hzpow : z ^ (-(1 / 32) : ℝ) = (kk / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg hz0.le, ← Real.inv_rpow hz0.le, hz_def, inv_div]
  have ht0 : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hkk0.le hy0.le) _
  set q : ℝ → ℝ := fun v => Q (x - v / ly) with hq
  set q1 : ℝ → ℝ := fun v => -(deriv Q (x - v / ly) / ly) with hq1
  set q2 : ℝ → ℝ := fun v => deriv (deriv Q) (x - v / ly) / ly ^ 2 with hq2
  have hin : ∀ v : ℝ, HasDerivAt (fun v : ℝ => x - v / ly) (-(1 / ly)) v := fun v =>
    ((hasDerivAt_id' v).div_const ly).const_sub x
  have h1 : ∀ v, HasDerivAt q (q1 v) v := by
    intro v
    have hQ' : HasDerivAt Q (deriv Q (x - v / ly)) (x - v / ly) :=
      (hQ.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact (hQ'.comp v (hin v)).congr_deriv (by simp only [hq1]; ring)
  have h2 : ∀ v, HasDerivAt q1 (q2 v) v := by
    intro v
    have hQ'' : HasDerivAt (deriv Q) (deriv (deriv Q) (x - v / ly)) (x - v / ly) :=
      hQ.differentiable_deriv_two.differentiableAt.hasDerivAt
    have h := ((hQ''.comp v (hin v)).div_const ly).fun_neg
    have e : -(deriv (deriv Q) (x - v / ly) * -(1 / ly) / ly) = q2 v := by
      simp only [hq2]
      ring
    exact h.congr_deriv e
  have hmem : ∀ v ∈ Set.Icc 0 (Real.log z),
      x - v / ly ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ v / ly ∧ v / ly ≤ 1 := by
    intro v hv
    have hv1 : 0 ≤ v / ly := div_nonneg hv.1 hly.le
    have hv2 : v / ly ≤ x := div_le_div_of_nonneg_right hv.2 hly.le
    exact ⟨⟨by linarith, by linarith⟩, hv1, by linarith⟩
  have hGc : ∀ j : ℕ, ContDiff ℝ 2 (fun v : ℝ => q v * v ^ j) := by
    intro j
    exact (hQ.comp (contDiff_const.sub (contDiff_id.div_const ly))).mul (contDiff_id.pow j)
  have hGz : ∀ j : ℕ, q (Real.log z) * Real.log z ^ j = 0 := by
    intro j
    simp only [hq, hx_def, sub_self, hQ0, zero_mul]
  have hLL : ∀ j : ℕ, LLsum Q y kk d j
      = ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
          (μ n : ℝ) / n * (q (Real.log n) * Real.log n ^ j) :=
    fun j => MO.LLsum_eq_sum Q hy0 hkk0 d j
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_zero h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 0)) v| ≤ B / ly ^ 2 := by
      intro v hv
      rw [e2]
      simp only [hq2]
      rw [abs_div, abs_of_pos (pow_pos hly 2)]
      exact div_le_div_of_nonneg_right (hQb _ (hmem v hv).1).2.2 (pow_pos hly 2).le
    have e0 : deriv (fun v : ℝ => q v * v ^ 0) 0 = -(deriv Q x / ly) := by
      rw [e1]
      simp only [hq1, zero_div, sub_zero]
    have key := MO.mobius_moment_explicit hM hd hz (hGc 0) hB'
    rw [← hLL 0, hGz 0, e0] at key
    have e : LLsum Q y kk d 0 - (-(-(deriv Q x / ly)) * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 0 - (d : ℝ) / φ d * deriv Q x / ly := by ring
    rw [e, abs_neg, abs_div, abs_of_pos hly, hzpow] at key
    refine key.trans (MO.final_le hC₀.le hF.le ?_)
    have hQx := (hQb x ⟨hx0, hx1⟩).2.1
    have h3 : |deriv Q x| / ly * (kk / y) ^ (1 / 32 : ℝ)
        ≤ B * ((kk / y) ^ (1 / 32 : ℝ) / ly) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hQx (div_nonneg ht0 hly.le)
    have h4 : B / ly ^ 2 = B * (1 / ly ^ 2) := by ring
    have h5 : 0 ≤ B * ((kk / y) ^ (1 / 32 : ℝ) / ly + 1 / ly ^ 2) :=
      mul_nonneg hB0 (add_nonneg (div_nonneg ht0 hly.le) (by positivity))
    rw [h4]
    linarith
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_one h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 1)) v| ≤ 3 * B / ly := by
      intro v hv
      obtain ⟨hu, hv0, hv1⟩ := hmem v hv
      obtain ⟨-, hb1, hb2⟩ := hQb _ hu
      rw [e2]
      simp only [hq2, hq1]
      have e : deriv (deriv Q) (x - v / ly) / ly ^ 2 * v + 2 * -(deriv Q (x - v / ly) / ly)
          = (deriv (deriv Q) (x - v / ly) * (v / ly) - 2 * deriv Q (x - v / ly)) / ly := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hly]
      apply div_le_div_of_nonneg_right _ hly.le
      calc |deriv (deriv Q) (x - v / ly) * (v / ly) - 2 * deriv Q (x - v / ly)|
          ≤ |deriv (deriv Q) (x - v / ly) * (v / ly)| + |2 * deriv Q (x - v / ly)| :=
            abs_sub _ _
        _ = |deriv (deriv Q) (x - v / ly)| * (v / ly) + 2 * |deriv Q (x - v / ly)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_two]
        _ ≤ B * 1 + 2 * B :=
            add_le_add (mul_le_mul hb2 hv1 hv0 hB0)
              (mul_le_mul_of_nonneg_left hb1 (by norm_num))
        _ = 3 * B := by ring
    have e0 : deriv (fun v : ℝ => q v * v ^ 1) 0 = Q x := by
      rw [e1]
      simp only [hq, zero_div, sub_zero, mul_zero, zero_add]
    have key := MO.mobius_moment_explicit hM hd hz (hGc 1) hB'
    rw [← hLL 1, hGz 1, e0] at key
    have e : LLsum Q y kk d 1 - (-(Q x) * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 1 + (d : ℝ) / φ d * Q x := by ring
    rw [e, hzpow] at key
    refine key.trans (MO.final_le hC₀.le hF.le ?_)
    have hQx := (hQb x ⟨hx0, hx1⟩).1
    have h3 : |Q x| * (kk / y) ^ (1 / 32 : ℝ) ≤ B * (kk / y) ^ (1 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_right hQx ht0
    have h4 : 3 * B / ly = 3 * (B * (1 / ly)) := by ring
    have h5 : 0 ≤ B * (kk / y) ^ (1 / 32 : ℝ) := mul_nonneg hB0 ht0
    have h6 : 0 ≤ B * (1 / ly) := mul_nonneg hB0 (by positivity)
    rw [h4, mul_add]
    linarith
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_two h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 2)) v| ≤ 7 * B := by
      intro v hv
      obtain ⟨hu, hv0, hv1⟩ := hmem v hv
      obtain ⟨hb0, hb1, hb2⟩ := hQb _ hu
      rw [e2]
      simp only [hq2, hq1, hq]
      have e : deriv (deriv Q) (x - v / ly) / ly ^ 2 * v ^ 2
            + 4 * -(deriv Q (x - v / ly) / ly) * v + 2 * Q (x - v / ly)
          = deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
            - 4 * deriv Q (x - v / ly) * (v / ly) + 2 * Q (x - v / ly) := by
        field_simp
        ring
      rw [e]
      have hw2 : 0 ≤ (v / ly) ^ 2 := sq_nonneg _
      have hw2' : (v / ly) ^ 2 ≤ 1 := pow_le_one₀ hv0 hv1
      have t1 : |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2| ≤ B := by
        rw [abs_mul, abs_of_nonneg hw2]
        calc |deriv (deriv Q) (x - v / ly)| * (v / ly) ^ 2 ≤ B * 1 :=
              mul_le_mul hb2 hw2' hw2 hB0
          _ = B := mul_one B
      have t2 : |4 * deriv Q (x - v / ly) * (v / ly)| ≤ 4 * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        calc 4 * |deriv Q (x - v / ly)| * (v / ly) ≤ 4 * B * 1 :=
              mul_le_mul (by linarith) hv1 hv0 (by linarith)
          _ = 4 * B := mul_one _
      have t3 : |2 * Q (x - v / ly)| ≤ 2 * B := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
              - 4 * deriv Q (x - v / ly) * (v / ly) + 2 * Q (x - v / ly)|
          ≤ |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
              - 4 * deriv Q (x - v / ly) * (v / ly)| + |2 * Q (x - v / ly)| := abs_add_le _ _
        _ ≤ |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2|
              + |4 * deriv Q (x - v / ly) * (v / ly)| + |2 * Q (x - v / ly)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ 7 * B := by linarith
    have e0 : deriv (fun v : ℝ => q v * v ^ 2) 0 = 0 := by
      rw [e1]
      simp
    have key := MO.mobius_moment_explicit hM hd hz (hGc 2) hB'
    rw [← hLL 2, hGz 2, e0] at key
    have e : LLsum Q y kk d 2 - (-0 * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 2 := by ring
    rw [e, abs_zero, zero_mul, zero_add] at key
    calc |LLsum Q y kk d 2| ≤ 1024 * C₀ * mobiusF (1 / 32) d * (7 * B) := key
      _ = 7168 * C₀ * B * mobiusF (1 / 32) d := by ring
end BHB.MT
end
end Src_BHB_MainT1_CommonMobius
section Src_BHB_MainT1_CommonPrime
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem sum_Ioc_zero_eq_sum_Icc_one (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega
theorem mertens_Icc {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| ≤ Real.log 4 + 4 := by
  rw [← sum_Ioc_zero_eq_sum_Icc_one]
  exact Zeta23.Cheb.mertensFirst hx
theorem chebyshev_Icc {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x := by
  rw [← sum_Ioc_zero_eq_sum_Icc_one]
  exact Zeta23.Cheb.sum_vonMangoldt_le hx
namespace PR
theorem sum_Icc_zero_eq_sum_Icc_one (g : ℕ → ℝ) (h0 : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Icc] at hn hn'
    have h : n = 0 := by omega
    subst h
    exact h0
theorem one_le_K : (1 : ℝ) ≤ Real.log 4 + 4 := by
  have h : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith
theorem sum_vonMangoldt_div_C1_aux (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) (V : ℝ) (hV : 0 ≤ V) :
    |∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, Λ n / n * G (Real.log n) - ∫ s in (0 : ℝ)..V, G s|
      ≤ (Real.log 4 + 4) * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|) := by
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hK0 : (0 : ℝ) ≤ Real.log 4 + 4 := by linarith [one_le_K]
  set b := Real.exp V with hb
  have hb1 : (1 : ℝ) ≤ b := Real.one_le_exp hV
  have hbpos : 0 < b := Real.exp_pos V
  set c : ℕ → ℝ := fun n => Λ n / n with hc
  have hc0 : c 0 = 0 := by simp [hc]
  set f : ℝ → ℝ := fun t => G (Real.log t) with hf
  set f' : ℝ → ℝ := fun t => deriv G (Real.log t) * t⁻¹ with hf'
  have hfd : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    exact (hGd (Real.log t)).hasDerivAt.comp t (Real.hasDerivAt_log ht.ne')
  have hderiv : ∀ t : ℝ, 0 < t → deriv f t = f' t := fun t ht => (hfd t ht).deriv
  have hlogc : ContinuousOn Real.log (Set.Icc 1 b) :=
    Real.continuousOn_log.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hinvc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 b) :=
    continuousOn_inv₀.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hf'cont : ContinuousOn f' (Set.Icc 1 b) :=
    (hG'c.comp_continuousOn hlogc).mul hinvc
  have hf_diff : ∀ t ∈ Set.Icc 1 b, DifferentiableAt ℝ f t :=
    fun t ht => (hfd t (by linarith [ht.1])).differentiableAt
  have hderiv_Icc : ∀ t ∈ Set.Icc 1 b, deriv f t = f' t :=
    fun t ht => hderiv t (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 b) :=
    hf'cont.integrableOn_Icc.congr_fun (fun t ht => (hderiv_Icc t ht).symm) measurableSet_Icc
  have abel := sum_mul_eq_sub_integral_mul₀ c hc0 b hf_diff hf_int
  have hfb : f b = G V := by simp only [hf, hb, Real.log_exp]
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k with hS
  have hSE : ∀ t : ℝ, 1 ≤ t → |S t - Real.log t| ≤ Real.log 4 + 4 := by
    intro t ht
    simp only [hS]
    rw [sum_Icc_zero_eq_sum_Icc_one c hc0]
    exact mertens_Icc ht
  have hsumeq : ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, Λ n / n * G (Real.log n)
      = ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k * c k := by
    rw [sum_Icc_zero_eq_sum_Icc_one (fun k : ℕ => f k * c k) (by simp [hc0])]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hf, hc]
    ring
  have h_int_S : IntegrableOn (fun t => deriv f t * S t) (Set.Ioc 1 b) :=
    (integrableOn_mul_sum_Icc c zero_le_one hf_int).mono_set Set.Ioc_subset_Icc_self
  have h_int_main : IntegrableOn (fun t => deriv f t * Real.log t) (Set.Ioc 1 b) := by
    have hcc : ContinuousOn (fun t => f' t * Real.log t) (Set.Icc 1 b) := hf'cont.mul hlogc
    refine (hcc.integrableOn_Icc.congr_fun (fun t ht => ?_) measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self
    show f' t * Real.log t = deriv f t * Real.log t
    rw [hderiv_Icc t ht]
  have hsplit : ∫ t in Set.Ioc 1 b, deriv f t * S t
      = (∫ t in Set.Ioc 1 b, deriv f t * Real.log t)
        + ∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t) := by
    have h := integral_sub h_int_S h_int_main
    have h2 : ∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t)
        = ∫ t in Set.Ioc 1 b, (deriv f t * S t - deriv f t * Real.log t) := by
      congr 1
      ext t
      ring
    rw [h2, h]
    ring
  have hcv : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t in (1 : ℝ)..b, (g ∘ Real.log) t * t⁻¹ = ∫ s in (0 : ℝ)..V, g s := by
    intro g hg
    have h := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := b)
      (f := Real.log) (f' := fun t => t⁻¹) (g := g)
      (fun t ht => by
        rw [Set.uIcc_of_le hb1] at ht
        exact Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
      (by
        rw [Set.uIcc_of_le hb1]
        exact hinvc)
      hg
    rw [h]
    simp only [Real.log_one, hb, Real.log_exp]
  have hmain : ∫ t in Set.Ioc 1 b, deriv f t * Real.log t
      = ∫ s in (0 : ℝ)..V, s * deriv G s := by
    rw [← hcv (fun s => s * deriv G s) (continuous_id.mul hG'c),
      ← intervalIntegral.integral_of_le hb1]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hb1] at ht
    simp only [Function.comp]
    rw [hderiv_Icc t ht]
    simp only [hf']
    ring
  have hparts : ∫ s in (0 : ℝ)..V, s * deriv G s = V * G V - ∫ s in (0 : ℝ)..V, G s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := V)
      (u := fun s : ℝ => s) (v := G) (u' := fun _ : ℝ => 1) (v' := deriv G)
      (fun x _ => hasDerivAt_id x)
      (fun x _ => (hGd x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _)
      (hG'c.intervalIntegrable _ _)
    rw [h]
    simp
  have herr : |∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t)|
      ≤ (Real.log 4 + 4) * ∫ s in (0 : ℝ)..V, |deriv G s| := by
    have hbc : ContinuousOn (fun t : ℝ => (Real.log 4 + 4) * (|deriv G (Real.log t)| * t⁻¹))
        (Set.Icc 1 b) :=
      continuousOn_const.mul (((hG'c.comp_continuousOn hlogc).abs).mul hinvc)
    have hbound_int : IntegrableOn
        (fun t : ℝ => (Real.log 4 + 4) * (|deriv G (Real.log t)| * t⁻¹)) (Set.Ioc 1 b) :=
      hbc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 b)),
        ‖deriv f t * (S t - Real.log t)‖ ≤ (Real.log 4 + 4) * (|deriv G (Real.log t)| * t⁻¹) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.1.le
      have htpos : 0 < t := by linarith
      have hE := hSE t ht1
      rw [hderiv t htpos, Real.norm_eq_abs, abs_mul]
      simp only [hf']
      rw [abs_mul, abs_of_pos (inv_pos.mpr htpos)]
      calc |deriv G (Real.log t)| * t⁻¹ * |S t - Real.log t|
          ≤ |deriv G (Real.log t)| * t⁻¹ * (Real.log 4 + 4) :=
            mul_le_mul_of_nonneg_left hE (mul_nonneg (abs_nonneg _) (inv_pos.mpr htpos).le)
        _ = (Real.log 4 + 4) * (|deriv G (Real.log t)| * t⁻¹) := by ring
    calc |∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t)|
        ≤ ∫ t in Set.Ioc 1 b, (Real.log 4 + 4) * (|deriv G (Real.log t)| * t⁻¹) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hbound_int hae
      _ = (Real.log 4 + 4) * ∫ t in Set.Ioc 1 b, |deriv G (Real.log t)| * t⁻¹ :=
          MeasureTheory.integral_const_mul _ _
      _ = (Real.log 4 + 4) * ∫ s in (0 : ℝ)..V, |deriv G s| := by
          rw [← hcv (fun s => |deriv G s|) hG'c.abs, intervalIntegral.integral_of_le hb1]
          rfl
  have hEb := hSE b hb1
  have hlogb : Real.log b = V := by rw [hb, Real.log_exp]
  rw [hlogb] at hEb
  rw [hsumeq, abel, hfb, hsplit, hmain, hparts]
  have hid : G V * S b
        - (V * G V - (∫ s in (0 : ℝ)..V, G s) + ∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t))
        - ∫ s in (0 : ℝ)..V, G s
      = G V * (S b - V) - ∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t) := by ring
  rw [hid]
  calc |G V * (S b - V) - ∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t)|
      ≤ |G V * (S b - V)| + |∫ t in Set.Ioc 1 b, deriv f t * (S t - Real.log t)| := abs_sub _ _
    _ ≤ |G V| * (Real.log 4 + 4) + (Real.log 4 + 4) * ∫ s in (0 : ℝ)..V, |deriv G s| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hEb (abs_nonneg _)) herr
    _ = (Real.log 4 + 4) * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|) := by ring
theorem sum_le_sum_of_param {ι : Type*} {s : Finset ℕ} {J : Finset ι} (e : ι → ℕ) (f : ℕ → ℝ)
    (g : ι → ℝ) (hg : ∀ j ∈ J, 0 ≤ g j)
    (hf : ∀ b ∈ s, f b ≤ 0 ∨ ∃ j ∈ J, b = e j ∧ f b ≤ g j) :
    ∑ b ∈ s, f b ≤ ∑ j ∈ J, g j := by
  calc ∑ b ∈ s, f b ≤ ∑ b ∈ s, ∑ j ∈ J, (if e j = b then g j else 0) := by
        apply Finset.sum_le_sum
        intro b hb
        have hnn : ∀ j ∈ J, 0 ≤ (if e j = b then g j else 0) := by
          intro j hj
          split_ifs
          · exact hg j hj
          · exact le_rfl
        rcases hf b hb with h | ⟨j, hj, rfl, hfg⟩
        · exact h.trans (Finset.sum_nonneg hnn)
        · calc f (e j) ≤ g j := hfg
            _ = (if e j = e j then g j else 0) := by simp
            _ ≤ _ := Finset.single_le_sum hnn hj
    _ = ∑ j ∈ J, ∑ b ∈ s, (if e j = b then g j else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ J, g j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.sum_ite_eq s (e j) (fun _ => g j)]
        split_ifs
        · exact le_rfl
        · exact hg j hj
theorem sum_mul_geometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ) :
    ∑ a ∈ s, (a : ℝ) * r ^ a ≤ r / (1 - r) ^ 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  exact sum_le_hasSum s (fun a _ => by positivity) h
theorem term_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Λ (p ^ a) * Real.log ((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)
      = Real.log p ^ 2 * ((a : ℝ) * (1 / (p : ℝ)) ^ a) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow, one_div, inv_pow]
  have hpos : (0 : ℝ) < (p : ℝ) ^ a := by
    have := hp.pos
    positivity
  field_simp
theorem exists_prime_pow {n N : ℕ} (hn : n ≤ N) (hΛ : Λ n ≠ 0) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ a ≤ N ∧ p ≤ N ∧ n = p ^ a := by
  obtain ⟨p, a, hp, ha, rfl⟩ :=
    (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  refine ⟨p, a, hp, ha, ?_, ?_, rfl⟩
  · have h1 : a < p ^ a := Nat.lt_pow_self hp.one_lt
    omega
  · have h1 : p ≤ p ^ a := Nat.le_self_pow ha.ne' p
    omega
theorem vp_le {p : ℝ} (hp : 2 ≤ p) : Real.log p ^ 2 * (p / (p - 1) ^ 2) ≤ 2 * Real.log p := by
  have h0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have h1 : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hp1 : 0 < p - 1 := by linarith
  have hpos : 0 < (p - 1) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  have h2 : Real.log p * p ≤ 2 * (p - 1) ^ 2 := by
    calc Real.log p * p ≤ (p - 1) * p := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ 2 * (p - 1) ^ 2 := by nlinarith
  calc Real.log p ^ 2 * p = Real.log p * (Real.log p * p) := by ring
    _ ≤ Real.log p * (2 * (p - 1) ^ 2) := mul_le_mul_of_nonneg_left h2 h0
    _ = 2 * Real.log p * (p - 1) ^ 2 := by ring
theorem sum_log_primeFactors_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ k.primeFactors, Real.log p ≤ Real.log k := by
  have hne : ∀ p ∈ k.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  rw [← Real.log_prod hne]
  have h : ∏ p ∈ k.primeFactors, p ≤ k := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have h' : (∏ p ∈ k.primeFactors, (p : ℝ)) ≤ k := by
    rw [← Nat.cast_prod]
    exact_mod_cast h
  refine Real.log_le_log (Finset.prod_pos (fun p hp => ?_)) h'
  have := (Nat.prime_of_mem_primeFactors hp).pos
  positivity
theorem inner_all_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, Real.log p ^ 2 * ((a : ℝ) * (1 / (p : ℝ)) ^ a)
      ≤ Real.log p ^ 2 * ((p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := sum_mul_geometric_le (r := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith) (Finset.Icc 1 N)
  have e : 1 / (p : ℝ) / (1 - 1 / (p : ℝ)) ^ 2 = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    field_simp
  rw [e] at h
  exact h
theorem inner_two_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ a ∈ Finset.Icc 2 N, Real.log p ^ 2 * ((a : ℝ) * (1 / (p : ℝ)) ^ a)
      ≤ Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [← Finset.mul_sum, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := sum_mul_geometric_le (r := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith) (insert 1 (Finset.Icc 2 N))
  rw [Finset.sum_insert (by simp)] at h
  have e : 1 / (p : ℝ) / (1 - 1 / (p : ℝ)) ^ 2 - ((1 : ℕ) : ℝ) * (1 / (p : ℝ)) ^ 1
      = (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [← e]
  linarith
theorem sum_not_coprime_aux {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n k), Λ n * Real.log n / n
      ≤ 2 * Real.log k := by
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n k), Λ n * Real.log n / n
      ≤ ∑ j ∈ k.primeFactors ×ˢ Finset.Icc 1 N,
          Real.log (j.1 : ℝ) ^ 2 * ((j.2 : ℝ) * (1 / (j.1 : ℝ)) ^ j.2) := by
        apply sum_le_sum_of_param (fun j : ℕ × ℕ => j.1 ^ j.2)
        · intro j _
          positivity
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          by_cases hΛ : Λ n = 0
          · left
            simp [hΛ]
          right
          obtain ⟨p, a, hp, ha1, haN, hpN, rfl⟩ := exists_prime_pow hn.1.2 hΛ
          have hpk : p ∣ k := by
            by_contra hpk
            exact hn.2 (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk))
          refine ⟨(p, a), ?_, rfl, ?_⟩
          · rw [Finset.mem_product, Nat.mem_primeFactors, Finset.mem_Icc]
            exact ⟨⟨hp, hpk, by omega⟩, ha1, haN⟩
          · exact (term_prime_pow hp ha1).le
    _ = ∑ p ∈ k.primeFactors, ∑ a ∈ Finset.Icc 1 N,
          Real.log (p : ℝ) ^ 2 * ((a : ℝ) * (1 / (p : ℝ)) ^ a) := Finset.sum_product _ _ _
    _ ≤ ∑ p ∈ k.primeFactors, 2 * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        exact (inner_all_le hpp N).trans (vp_le (by exact_mod_cast hpp.two_le))
    _ = 2 * ∑ p ∈ k.primeFactors, Real.log p := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.log k := by
        have := sum_log_primeFactors_le hk
        linarith
theorem corr_term_le {p : ℕ} (hp : 2 ≤ p) :
    Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
      ≤ 128 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hppos : (0 : ℝ) < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have h1 : Real.log p ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div hppos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have h3 : (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith
  have h2 : Real.log p ^ 2 ≤ 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.log p ^ 2 ≤ (4 * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
      _ = 16 * ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul_natCast hppos.le]
          norm_num
  have h4 : (p : ℝ) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hppos, ← Real.rpow_two]
    norm_num
  have hpos1 : (0 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hppos _
  have hpos2 : (0 : ℝ) < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hppos _
  have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) ^ 2 := mul_pos hppos (pow_pos (by linarith) 2)
  have h5 : (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤ 8 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hden (by positivity)]
    have hA : (2 * (p : ℝ) - 1) * p ≤ 8 * ((p : ℝ) - 1) ^ 2 := by
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    calc (2 * (p : ℝ) - 1) * (p : ℝ) ^ 2 = (2 * (p : ℝ) - 1) * p * p := by ring
      _ ≤ 8 * ((p : ℝ) - 1) ^ 2 * p := mul_le_mul_of_nonneg_right hA hppos.le
      _ = 8 * ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by ring
  calc Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
      = Real.log p ^ 2 * ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
        rw [mul_div_assoc]
    _ ≤ 16 * (p : ℝ) ^ (1 / 2 : ℝ) * (8 / (p : ℝ) ^ 2) :=
        mul_le_mul h2 h5 (div_nonneg (by linarith) hden.le) (by positivity)
    _ = 128 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [h4]
        field_simp
        ring
def Ccorr : ℝ := 128 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)
theorem Ccorr_nonneg : 0 ≤ Ccorr := by
  unfold Ccorr
  have : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := tsum_nonneg (fun n => by positivity)
  linarith
theorem sum_prime_log_sq_corr_aux (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤ Ccorr := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 128 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
        Finset.sum_le_sum (fun p hp => corr_term_le (Finset.mem_filter.mp hp).2.two_le)
    _ = 128 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Ccorr := by
        have h := hsum.sum_le_tsum ((Finset.Icc 1 N).filter Nat.Prime) (fun n _ => by positivity)
        unfold Ccorr
        linarith
theorem sum_not_prime_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n * Real.log n / n ≤ Ccorr := by
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n * Real.log n / n
      ≤ ∑ j ∈ ((Finset.Icc 1 N).filter Nat.Prime) ×ˢ Finset.Icc 2 N,
          Real.log (j.1 : ℝ) ^ 2 * ((j.2 : ℝ) * (1 / (j.1 : ℝ)) ^ j.2) := by
        apply sum_le_sum_of_param (fun j : ℕ × ℕ => j.1 ^ j.2)
        · intro j _
          positivity
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          by_cases hΛ : Λ n = 0
          · left
            simp [hΛ]
          right
          obtain ⟨p, a, hp, ha1, haN, hpN, rfl⟩ := exists_prime_pow hn.1.2 hΛ
          have ha2 : 2 ≤ a := by
            by_contra h
            have h1 : a = 1 := by omega
            subst h1
            exact hn.2 (by simpa using hp)
          refine ⟨(p, a), ?_, rfl, ?_⟩
          · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
            exact ⟨⟨⟨hp.one_le, hpN⟩, hp⟩, ha2, haN⟩
          · exact (term_prime_pow hp ha1).le
    _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ a ∈ Finset.Icc 2 N,
          Real.log (p : ℝ) ^ 2 * ((a : ℝ) * (1 / (p : ℝ)) ^ a) := Finset.sum_product _ _ _
    _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) :=
        Finset.sum_le_sum (fun p hp => inner_two_le (Finset.mem_filter.mp hp).2 N)
    _ ≤ Ccorr := sum_prime_log_sq_corr_aux N
theorem vp_sub {p : ℝ} (hp : 2 ≤ p) :
    p * Real.log p ^ 2 / (p - 1) ^ 2 - Real.log p / p * Real.log p
      = Real.log p ^ 2 * (2 * p - 1) / (p * (p - 1) ^ 2) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring
theorem log_sq_div_le {p : ℝ} (hp : 2 ≤ p) : Real.log p / p * Real.log p ≤ 2 * Real.log p := by
  have h0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have h1 : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : Real.log p / p ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact mul_le_mul_of_nonneg_right h2 h0
theorem sum_prime_weight_aux {k : ℕ} (hk : 1 ≤ k) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    (V M M₁ : ℝ) (hV : 0 ≤ V) (hM : ∀ s ∈ Set.Icc 0 V, |G s| ≤ M)
    (hM₁ : ∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁) :
    |∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
        (p : ℝ) * Real.log p ^ 2 / ((p : ℝ) - 1) ^ 2 * G (Real.log p)
        - ∫ s in (0 : ℝ)..V, s * G s|
      ≤ (2 * (Real.log 4 + 4) + 2 * Ccorr + 2) * (M * (1 + V + Real.log k) + M₁ * V ^ 2) := by
  set N := ⌊Real.exp V⌋₊ with hN
  have hK1 := one_le_K
  have hCc := Ccorr_nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hV⟩)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, hV⟩)
  have hlogk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hlogmem : ∀ n ∈ Finset.Icc 1 N, Real.log n ∈ Set.Icc 0 V := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ Real.exp V := (Nat.le_floor_iff (Real.exp_pos V).le).mp hn.2
    exact ⟨Real.log_nonneg h1, (Real.log_le_iff_le_exp (by linarith)).mpr h2⟩
  have hGn : ∀ n ∈ Finset.Icc 1 N, |G (Real.log n)| ≤ M := fun n hn => hM _ (hlogmem n hn)
  set Gt : ℝ → ℝ := fun s => s * G s with hGt
  have hGtC : ContDiff ℝ 1 Gt := contDiff_id.mul hG
  have hGtd : ∀ s, deriv Gt s = G s + s * deriv G s := by
    intro s
    have h := (hasDerivAt_id s).mul (hGd s).hasDerivAt
    have h' : HasDerivAt Gt (G s + s * deriv G s) s := by
      refine h.congr_deriv ?_
      simp
    exact h'.deriv
  have hGtd' : deriv Gt = fun s => G s + s * deriv G s := funext hGtd
  have h1 := sum_vonMangoldt_div_C1_aux Gt hGtC V hV
  have hint : ∫ s in (0 : ℝ)..V, |deriv Gt s| ≤ M * V + M₁ * V ^ 2 := by
    have hc1 : Continuous (fun s => |deriv Gt s|) := by
      rw [hGtd']
      exact (hG.continuous.add (continuous_id.mul hG'c)).abs
    have hc2 : Continuous (fun s : ℝ => M + M₁ * s) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hval : ∫ s in (0 : ℝ)..V, (M + M₁ * s) = M * V + M₁ * V ^ 2 / 2 := by
      have hi1 : IntervalIntegrable (fun _ : ℝ => M) volume 0 V :=
        continuous_const.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s : ℝ => M₁ * s) volume 0 V :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [smul_eq_mul]
      ring
    calc ∫ s in (0 : ℝ)..V, |deriv Gt s| ≤ ∫ s in (0 : ℝ)..V, (M + M₁ * s) := by
          apply intervalIntegral.integral_mono_on hV (hc1.intervalIntegrable _ _)
            (hc2.intervalIntegrable _ _)
          intro s hs
          rw [hGtd]
          have ha := hM s hs
          have hb := hM₁ s hs
          calc |G s + s * deriv G s| ≤ |G s| + |s * deriv G s| := abs_add_le _ _
            _ = |G s| + s * |deriv G s| := by rw [abs_mul, abs_of_nonneg hs.1]
            _ ≤ M + M₁ * s := by
                have := mul_le_mul_of_nonneg_left hb hs.1
                linarith
      _ = M * V + M₁ * V ^ 2 / 2 := hval
      _ ≤ M * V + M₁ * V ^ 2 := by
          have : 0 ≤ M₁ * V ^ 2 := mul_nonneg hM₁0 (sq_nonneg V)
          linarith
  have hGtV : |Gt V| ≤ V * M := by
    simp only [hGt]
    rw [abs_mul, abs_of_nonneg hV]
    exact mul_le_mul_of_nonneg_left (hM V ⟨hV, le_rfl⟩) hV
  have hstep1 : |∑ n ∈ Finset.Icc 1 N, Λ n / n * Gt (Real.log n) - ∫ s in (0 : ℝ)..V, s * G s|
      ≤ (Real.log 4 + 4) * (2 * (M * V) + M₁ * V ^ 2) := by
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  set w : ℕ → ℝ := fun n => Λ n / n * Gt (Real.log n) with hw
  set P := (Finset.Icc 1 N).filter Nat.Prime with hP
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime w
  have hnp : |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), w n| ≤ M * Ccorr := by
    calc |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), w n|
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), |w n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
            M * (Λ n * Real.log n / n) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' := (Finset.mem_filter.mp hn).1
          have hlog0 : 0 ≤ Real.log n := (hlogmem n hn').1
          have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
          have hq : 0 ≤ Λ n / n * Real.log n :=
            mul_nonneg (div_nonneg hΛ (Nat.cast_nonneg n)) hlog0
          simp only [hw, hGt]
          rw [← mul_assoc, abs_mul, abs_of_nonneg hq]
          calc Λ n / n * Real.log n * |G (Real.log n)| ≤ Λ n / n * Real.log n * M :=
                mul_le_mul_of_nonneg_left (hGn n hn') hq
            _ = M * (Λ n * Real.log n / n) := by ring
      _ = M * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n * Real.log n / n := by
          rw [Finset.mul_sum]
      _ ≤ M * Ccorr := mul_le_mul_of_nonneg_left (sum_not_prime_le N) hM0
  set v : ℕ → ℝ := fun p => (p : ℝ) * Real.log p ^ 2 / ((p : ℝ) - 1) ^ 2 * G (Real.log p) with hv
  have hT : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ k), v p
      = ∑ p ∈ P, (if ¬ p ∣ k then v p else 0) := by
    rw [← Finset.sum_filter, hP, Finset.filter_filter]
  have hdiff : |∑ p ∈ P, ((if ¬ p ∣ k then v p else 0) - w p)|
      ≤ M * Ccorr + 2 * M * Real.log k := by
    calc |∑ p ∈ P, ((if ¬ p ∣ k then v p else 0) - w p)|
        ≤ ∑ p ∈ P, |(if ¬ p ∣ k then v p else 0) - w p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, M * (Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
            + (if p ∣ k then 2 * Real.log p else 0)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpp : p.Prime := hp'.2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          have hcorr0 : 0 ≤ Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) :=
            div_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
              (mul_nonneg (by linarith) (sq_nonneg _))
          have hGp := hGn p hp'.1
          have hwp : w p = Real.log p / p * Real.log p * G (Real.log p) := by
            simp only [hw, hGt]
            rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
            ring
          by_cases hpk : p ∣ k
          · rw [if_neg (not_not.mpr hpk), if_pos hpk, zero_sub, abs_neg, hwp, abs_mul,
              abs_of_nonneg (mul_nonneg (div_nonneg hlog0 (by linarith)) hlog0)]
            calc Real.log p / p * Real.log p * |G (Real.log p)|
                ≤ 2 * Real.log p * M :=
                  mul_le_mul (log_sq_div_le hp2) hGp (abs_nonneg _) (by linarith)
              _ ≤ M * (Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
                    + 2 * Real.log p) := by
                  have := mul_nonneg hM0 hcorr0
                  linarith
          · rw [if_pos hpk, if_neg hpk, add_zero, hwp]
            simp only [hv]
            rw [← sub_mul, vp_sub hp2, abs_mul, abs_of_nonneg hcorr0, mul_comm]
            exact mul_le_mul_of_nonneg_right hGp hcorr0
      _ = M * ∑ p ∈ P, Real.log p ^ 2 * (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
            + M * ∑ p ∈ P, (if p ∣ k then 2 * Real.log p else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ M * Ccorr + M * (2 * Real.log k) := by
          apply add_le_add (mul_le_mul_of_nonneg_left (sum_prime_log_sq_corr_aux N) hM0)
          apply mul_le_mul_of_nonneg_left _ hM0
          rw [← Finset.sum_filter]
          calc ∑ p ∈ P.filter (fun p => p ∣ k), 2 * Real.log p
              ≤ ∑ p ∈ k.primeFactors, 2 * Real.log p := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  rw [Finset.mem_filter, hP, Finset.mem_filter] at hp
                  rw [Nat.mem_primeFactors]
                  exact ⟨hp.1.2, hp.2, by omega⟩
                · intro p _ _
                  have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
                  linarith
            _ = 2 * ∑ p ∈ k.primeFactors, Real.log p := by rw [Finset.mul_sum]
            _ ≤ 2 * Real.log k := by
                have := sum_log_primeFactors_le hk
                linarith
      _ = M * Ccorr + 2 * M * Real.log k := by ring
  have hid : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ k), v p
        - ∫ s in (0 : ℝ)..V, s * G s
      = (∑ n ∈ Finset.Icc 1 N, w n - ∫ s in (0 : ℝ)..V, s * G s)
        - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), w n
        + ∑ p ∈ P, ((if ¬ p ∣ k then v p else 0) - w p) := by
    rw [hT, Finset.sum_sub_distrib, ← hsplit]
    ring
  rw [hid]
  have hb1 := abs_le.mp hstep1
  have hb2 := abs_le.mp hnp
  have hb3 := abs_le.mp hdiff
  have hMV : 0 ≤ M * V := mul_nonneg hM0 hV
  have hMk : 0 ≤ M * Real.log k := mul_nonneg hM0 hlogk
  have hMC : 0 ≤ M * Ccorr := mul_nonneg hM0 hCc
  have hM1V : 0 ≤ M₁ * V ^ 2 := mul_nonneg hM₁0 (sq_nonneg V)
  have hK0 : 0 ≤ Real.log 4 + 4 := by linarith
  have hexp : (2 * (Real.log 4 + 4) + 2 * Ccorr + 2) * (M * (1 + V + Real.log k) + M₁ * V ^ 2)
      = (Real.log 4 + 4) * (2 * (M * V) + M₁ * V ^ 2) + 2 * (M * Ccorr) + 2 * (M * Real.log k)
        + ((Real.log 4 + 4) * (2 * M + 2 * (M * Real.log k) + M₁ * V ^ 2)
          + Ccorr * (2 * (M * V) + 2 * (M * Real.log k) + 2 * (M₁ * V ^ 2))
          + 2 * (M + M * V + M₁ * V ^ 2)) := by ring
  have hrest : 0 ≤ (Real.log 4 + 4) * (2 * M + 2 * (M * Real.log k) + M₁ * V ^ 2)
          + Ccorr * (2 * (M * V) + 2 * (M * Real.log k) + 2 * (M₁ * V ^ 2))
          + 2 * (M + M * V + M₁ * V ^ 2) := by positivity
  rw [abs_le, hexp]
  constructor
  · linarith [hb1.1, hb2.2, hb3.1]
  · linarith [hb1.2, hb2.1, hb3.2]
theorem filter_le_floor {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc 1 b).filter (fun n => n ≤ a) = Finset.Icc 1 a := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega
theorem filter_not_le_floor (a b : ℕ) :
    (Finset.Icc 1 b).filter (fun n => ¬ n ≤ a) = Finset.Ioc a b := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega
theorem sum_min_aux {Y X : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n)
      ≤ 3 * (Real.log 4 + 4) * Y * Real.log (2 * X) * (1 + Real.log (X / Y)) := by
  have hK1 := one_le_K
  have hX : 1 ≤ X := hY.trans hYX
  have hYpos : 0 < Y := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlog2X : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hXpos (by linarith)
  have hlogXY : 0 ≤ Real.log (X / Y) := Real.log_nonneg ((one_le_div hYpos).mpr hYX)
  have hlogdiv : Real.log (X / Y) = Real.log X - Real.log Y :=
    Real.log_div hXpos.ne' hYpos.ne'
  have hfl : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor hYX
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n)
      ≤ Real.log X * (if n ≤ ⌊Y⌋₊ then Λ n else Y * (Λ n / n)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnpos : (0 : ℝ) < n := by linarith
    have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp hn.2
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hlogn : Real.log n ≤ Real.log X := Real.log_le_log hnpos hnX
    have hmin0 : 0 ≤ min ((n : ℝ) / Y) (Y / n) := le_min (by positivity) (by positivity)
    have hΛl : Λ n * Real.log n ≤ Λ n * Real.log X := mul_le_mul_of_nonneg_left hlogn hΛ
    split_ifs with h
    · have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff hYpos.le).mp h
      have hmin : min ((n : ℝ) / Y) (Y / n) ≤ 1 :=
        (min_le_left _ _).trans ((div_le_one hYpos).mpr hnY)
      calc Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n) ≤ Λ n * Real.log X * 1 :=
            mul_le_mul hΛl hmin hmin0 (mul_nonneg hΛ hlogX)
        _ = Real.log X * Λ n := by ring
    · have hmin : min ((n : ℝ) / Y) (Y / n) ≤ Y / n := min_le_right _ _
      calc Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n) ≤ Λ n * Real.log X * (Y / n) :=
            mul_le_mul hΛl hmin hmin0 (mul_nonneg hΛ hlogX)
        _ = Real.log X * (Y * (Λ n / n)) := by ring
  have hsum1 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if n ≤ ⌊Y⌋₊ then Λ n else Y * (Λ n / n))
      = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n + Y * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, Λ n / n := by
    rw [Finset.sum_ite, filter_le_floor hfl, filter_not_le_floor, Finset.mul_sum]
  have hsum2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n / n
      = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n / n + ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, Λ n / n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊X⌋₊) (fun n => n ≤ ⌊Y⌋₊),
      filter_le_floor hfl, filter_not_le_floor]
  have hmX := abs_le.mp (mertens_Icc hX)
  have hmY := abs_le.mp (mertens_Icc hY)
  have hcheb := chebyshev_Icc hYpos.le
  have hmid : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, Λ n / n
      ≤ Real.log (X / Y) + 2 * (Real.log 4 + 4) := by
    rw [hlogdiv]
    linarith [hmX.2, hmY.1]
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Real.log X * (if n ≤ ⌊Y⌋₊ then Λ n else Y * (Λ n / n)) :=
        Finset.sum_le_sum hterm
    _ = Real.log X * (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n
          + Y * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, Λ n / n) := by
        rw [← Finset.mul_sum, hsum1]
    _ ≤ Real.log X * ((Real.log 4 + 4) * Y + Y * (Real.log (X / Y) + 2 * (Real.log 4 + 4))) := by
        apply mul_le_mul_of_nonneg_left _ hlogX
        exact add_le_add hcheb (mul_le_mul_of_nonneg_left hmid hYpos.le)
    _ = Y * Real.log X * (3 * (Real.log 4 + 4) + Real.log (X / Y)) := by ring
    _ ≤ Y * Real.log (2 * X) * (3 * (Real.log 4 + 4) * (1 + Real.log (X / Y))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog2X hYpos.le) _ (by linarith)
          (mul_nonneg hYpos.le (hlogX.trans hlog2X))
        have : Real.log (X / Y) ≤ 3 * (Real.log 4 + 4) * Real.log (X / Y) :=
          le_mul_of_one_le_left hlogXY (by linarith)
        linarith
    _ = 3 * (Real.log 4 + 4) * Y * Real.log (2 * X) * (1 + Real.log (X / Y)) := by ring
theorem tail_block {Z : ℝ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2
      ≤ 2 * (Real.log 4 + 4) * Real.log (2 * Z) / Z := by
  have hZpos : 0 < Z := by linarith
  have hlog : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
  calc ∑ n ∈ Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊, Λ n * (Real.log (2 * Z) / Z ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Ioc] at hn
        have hnZ : Z < n := (Nat.floor_lt hZpos.le).mp hn.1
        have hn2Z : (n : ℝ) ≤ 2 * Z := (Nat.le_floor_iff (by linarith)).mp hn.2
        have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have hnpos : (0 : ℝ) < n := by linarith
        have hlogn : Real.log n ≤ Real.log (2 * Z) := Real.log_le_log hnpos hn2Z
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hΛ
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Z ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hZpos.le hnZ.le 2
        calc Real.log n * Z ^ 2 ≤ Real.log (2 * Z) * Z ^ 2 :=
              mul_le_mul_of_nonneg_right hlogn (by positivity)
          _ ≤ Real.log (2 * Z) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hlog
    _ = (∑ n ∈ Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊, Λ n) * (Real.log (2 * Z) / Z ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ ((Real.log 4 + 4) * (2 * Z)) * (Real.log (2 * Z) / Z ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc ∑ n ∈ Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊, Λ n ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * Z⌋₊, Λ n := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro n hn
                rw [Finset.mem_Ioc] at hn
                rw [Finset.mem_Icc]
                omega
              · intro n _ _
                exact ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ (Real.log 4 + 4) * (2 * Z) := chebyshev_Icc (by linarith)
    _ = 2 * (Real.log 4 + 4) * Real.log (2 * Z) / Z := by
        field_simp
theorem tail_blocks {X : ℝ} (hX : 1 ≤ X) (J : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 ^ J * X⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2
      ≤ ∑ i ∈ Finset.range J,
          2 * (Real.log 4 + 4) * Real.log (2 * (2 ^ i * X)) / (2 ^ i * X) := by
  induction J with
  | zero => simp only [pow_zero, one_mul, Finset.Ioc_self, Finset.sum_empty, Finset.sum_range_zero, le_refl]
  | succ J ih =>
    have hpow : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ 2 ^ J * X := by nlinarith
    have hle1 : X ≤ 2 ^ J * X := by nlinarith
    have e : 2 * (2 ^ J * X) = 2 ^ (J + 1) * X := by ring
    have hle2 : 2 ^ J * X ≤ 2 ^ (J + 1) * X := by
      rw [← e]
      linarith
    have hfl1 : ⌊X⌋₊ ≤ ⌊2 ^ J * X⌋₊ := Nat.floor_le_floor hle1
    have hfl2 : ⌊2 ^ J * X⌋₊ ≤ ⌊2 ^ (J + 1) * X⌋₊ := Nat.floor_le_floor hle2
    have hb := tail_block h1
    rw [show ⌊2 * (2 ^ J * X)⌋₊ = ⌊2 ^ (J + 1) * X⌋₊ by rw [e]] at hb
    rw [← Finset.sum_Ioc_consecutive _ hfl1 hfl2, Finset.sum_range_succ]
    exact add_le_add ih hb
theorem log_dyadic_le {X : ℝ} (hX : 1 ≤ X) (i : ℕ) :
    Real.log (2 * (2 ^ i * X)) ≤ ((i : ℝ) + 1) * Real.log (2 * X) := by
  have hXpos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have e : 2 * (2 ^ i * X) = 2 ^ (i + 1) * X := by ring
  rw [e, Real.log_mul (by positivity) hXpos.ne', Real.log_pow,
    Real.log_mul (by norm_num) hXpos.ne']
  push_cast
  have := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hlogX
  linarith
theorem sum_succ_mul_half_pow_le (J : ℕ) :
    ∑ i ∈ Finset.range J, ((i : ℝ) + 1) * (1 / 2 : ℝ) ^ i ≤ 4 := by
  have h : ∀ J : ℕ, ∑ i ∈ Finset.range J, ((i : ℝ) + 1) * (1 / 2 : ℝ) ^ i
      = 4 - (2 * (J : ℝ) + 4) * (1 / 2 : ℝ) ^ J := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [h]
  have : 0 ≤ (2 * (J : ℝ) + 4) * (1 / 2 : ℝ) ^ J := by positivity
  linarith
theorem tail_finite {X : ℝ} (hX : 1 ≤ X) (J : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 ^ J * X⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2
      ≤ 8 * (Real.log 4 + 4) * Real.log (2 * X) / X := by
  have hXpos : 0 < X := by linarith
  have hK : 0 ≤ Real.log 4 + 4 := by linarith [one_le_K]
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 ^ J * X⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2
      ≤ ∑ i ∈ Finset.range J,
          2 * (Real.log 4 + 4) * Real.log (2 * (2 ^ i * X)) / (2 ^ i * X) := tail_blocks hX J
    _ ≤ ∑ i ∈ Finset.range J, 2 * (Real.log 4 + 4) * Real.log (2 * X) / X
          * (((i : ℝ) + 1) * (1 / 2 : ℝ) ^ i) := by
        apply Finset.sum_le_sum
        intro i _
        have h := log_dyadic_le hX i
        have h2 : (0 : ℝ) < 2 ^ i := by positivity
        have e : 2 * (Real.log 4 + 4) * Real.log (2 * X) / X * (((i : ℝ) + 1) * (1 / 2 : ℝ) ^ i)
            = 2 * (Real.log 4 + 4) * (((i : ℝ) + 1) * Real.log (2 * X)) / (2 ^ i * X) := by
          rw [one_div, inv_pow]
          field_simp
        rw [e]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h (by linarith)
    _ = 2 * (Real.log 4 + 4) * Real.log (2 * X) / X
          * ∑ i ∈ Finset.range J, ((i : ℝ) + 1) * (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (Real.log 4 + 4) * Real.log (2 * X) / X * 4 :=
        mul_le_mul_of_nonneg_left (sum_succ_mul_half_pow_le J) (by positivity)
    _ = 8 * (Real.log 4 + 4) * Real.log (2 * X) / X := by ring
theorem tail_aux {X : ℝ} (hX : 1 ≤ X) :
    Summable (fun n : ℕ => if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0) ∧
    ∑' n : ℕ, (if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
      ≤ 8 * (Real.log 4 + 4) * Real.log (2 * X) / X := by
  have hXpos : 0 < X := by linarith
  have hg0 : ∀ n : ℕ, 0 ≤ Λ n * Real.log n / (n : ℝ) ^ 2 := fun n =>
    div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n))
      (by positivity)
  have hf0 : ∀ n : ℕ, 0 ≤ (if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0) := by
    intro n
    split_ifs
    · exact hg0 n
    · exact le_rfl
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      (if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
        ≤ 8 * (Real.log 4 + 4) * Real.log (2 * X) / X := by
    intro M
    calc ∑ n ∈ Finset.range M, (if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
        = ∑ n ∈ (Finset.range M).filter (fun n : ℕ => X < (n : ℝ)),
            Λ n * Real.log n / (n : ℝ) ^ 2 := by
          rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 ^ M * X⌋₊, Λ n * Real.log n / (n : ℝ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [Finset.mem_filter, Finset.mem_range] at hn
            rw [Finset.mem_Ioc]
            refine ⟨(Nat.floor_lt hXpos.le).mpr hn.2, ?_⟩
            apply Nat.le_floor
            have h1 : (n : ℝ) ≤ 2 ^ M := by
              have h : n < 2 ^ M := hn.1.trans Nat.lt_two_pow_self
              exact_mod_cast h.le
            have h2 : (0 : ℝ) ≤ 2 ^ M := by positivity
            nlinarith
          · intro n _ _
            exact hg0 n
      _ ≤ 8 * (Real.log 4 + 4) * Real.log (2 * X) / X := tail_finite hX M
  exact ⟨summable_of_sum_range_le hf0 hpart, Real.tsum_le_of_sum_range_le hf0 hpart⟩
theorem rpow_aux {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n * (n : ℝ) ^ (δ - 1)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ * (1 + Real.log z) := by
  have hzpos : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hK1 := one_le_K
  set G : ℝ → ℝ := fun s => Real.exp (δ * s) with hG
  have hGC : ContDiff ℝ 1 G := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hGd : ∀ s, HasDerivAt G (δ * G s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => δ * s) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    exact h1.exp.congr_deriv (by simp only [hG]; ring)
  have hderivG : deriv G = fun s => δ * G s := funext (fun s => (hGd s).deriv)
  have hGpos : ∀ s, 0 < G s := fun s => Real.exp_pos _
  have hGV : G (Real.log z) = z ^ δ := by
    simp only [hG]
    rw [Real.rpow_def_of_pos hzpos, mul_comm]
  have hG0 : G 0 = 1 := by simp [hG]
  have hzδ : 1 ≤ z ^ δ := Real.one_le_rpow hz hδ.le
  have hint2 : ∫ s in (0 : ℝ)..Real.log z, |deriv G s| = z ^ δ - 1 := by
    have habs : ∀ s, |deriv G s| = δ * G s := by
      intro s
      rw [hderivG]
      exact abs_of_pos (mul_pos hδ (hGpos s))
    simp_rw [habs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGd s)
      ((continuous_const.mul hGC.continuous).intervalIntegrable _ _), hGV, hG0]
  have hint1 : ∫ s in (0 : ℝ)..Real.log z, G s = (z ^ δ - 1) / δ := by
    have hF : ∀ s ∈ Set.uIcc 0 (Real.log z), HasDerivAt (fun s => G s / δ) (G s) s := by
      intro s _
      exact ((hGd s).div_const δ).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hGC.continuous.intervalIntegrable _ _), hGV, hG0]
    ring
  have h := sum_vonMangoldt_div_C1_aux G hGC (Real.log z) hlogz
  rw [Real.exp_log hzpos, hint1, hint2, hGV,
    abs_of_pos (show (0 : ℝ) < z ^ δ by linarith)] at h
  have hS : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n / n * G (Real.log n)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := by
    have h' := (abs_le.mp h).2
    have h3 : (z ^ δ - 1) / δ ≤ 1 / δ * z ^ δ := by
      rw [div_le_iff₀ hδ]
      have : 1 / δ * z ^ δ * δ = z ^ δ := by field_simp
      linarith
    nlinarith
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n / n * G (Real.log n) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)) (hGpos _).le)
  have hC0 : 0 ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := hS0.trans hS
  calc ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n * (n : ℝ) ^ (δ - 1)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Real.log z * (Λ n / n * G (Real.log n)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        have hnpos : (0 : ℝ) < n := by linarith
        have hnz : (n : ℝ) ≤ z := (Nat.le_floor_iff hzpos.le).mp hn.2
        have hlogn : Real.log n ≤ Real.log z := Real.log_le_log hnpos hnz
        have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have e : (n : ℝ) ^ (δ - 1) = G (Real.log n) / n := by
          simp only [hG]
          rw [Real.rpow_sub_one hnpos.ne', Real.rpow_def_of_pos hnpos, mul_comm]
        rw [e]
        have hq : 0 ≤ Λ n / n * G (Real.log n) :=
          mul_nonneg (div_nonneg hΛ hnpos.le) (hGpos _).le
        calc Λ n * Real.log n * (G (Real.log n) / n)
            = Real.log n * (Λ n / n * G (Real.log n)) := by ring
          _ ≤ Real.log z * (Λ n / n * G (Real.log n)) := mul_le_mul_of_nonneg_right hlogn hq
    _ = Real.log z * ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n / n * G (Real.log n) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log z * ((1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ) :=
        mul_le_mul_of_nonneg_left hS hlogz
    _ ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ * (1 + Real.log z) := by
        nlinarith
end PR
theorem sum_vonMangoldt_div_C1 : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
    |∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, Λ n / n * G (Real.log n) - ∫ s in (0 : ℝ)..V, G s|
      ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|) :=
  ⟨Real.log 4 + 4, by linarith [PR.one_le_K],
    fun G hG V hV => PR.sum_vonMangoldt_div_C1_aux G hG V hV⟩
theorem sum_vonMangoldt_log_div : ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * Real.log n / n - Real.log x ^ 2 / 2|
      ≤ A * (1 + Real.log x) := by
  refine ⟨2 * (Real.log 4 + 4), fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := PR.sum_vonMangoldt_div_C1_aux (fun s => s) contDiff_id (Real.log x) hlog
  rw [Real.exp_log hxpos] at h
  have hd : deriv (fun s : ℝ => s) = fun _ => 1 := deriv_id'
  have h1 : ∫ s in (0 : ℝ)..Real.log x, |deriv (fun s : ℝ => s) s| = Real.log x := by
    rw [hd]
    simp
  have h2 : ∫ s in (0 : ℝ)..Real.log x, s = Real.log x ^ 2 / 2 := by
    rw [integral_id]
    ring
  have h3 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n * Real.log n
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * Real.log n / n :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [h1, h2, h3, abs_of_nonneg hlog] at h
  have hK := PR.one_le_K
  nlinarith
theorem sum_vonMangoldt_log_div_coprime : ∃ A : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
        - Real.log x ^ 2 / 2| ≤ A * (1 + Real.log x + Real.log k) := by
  obtain ⟨A, hA⟩ := sum_vonMangoldt_log_div
  refine ⟨|A| + 2, fun k hk x hx => ?_⟩
  have h1 := hA x hx
  have h2 := PR.sum_not_coprime_aux hk ⌊x⌋₊
  have h3 : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n k),
      Λ n * Real.log n / n :=
    Finset.sum_nonneg (fun n _ => div_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n))
      (Nat.cast_nonneg n))
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊)
    (fun n => Nat.Coprime n k) (fun n => Λ n * Real.log n / n)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hA' : A * (1 + Real.log x) ≤ |A| * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hAk : 0 ≤ |A| * Real.log k := mul_nonneg (abs_nonneg A) hlogk
  have hexp : (|A| + 2) * (1 + Real.log x + Real.log k)
      = |A| * (1 + Real.log x) + |A| * Real.log k + 2 * (1 + Real.log x) + 2 * Real.log k := by
    ring
  rw [abs_le] at h1 ⊢
  constructor
  · linarith [h1.1]
  · linarith [h1.2]
theorem sum_prime_weight : ∃ A : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ G : ℝ → ℝ, ContDiff ℝ 1 G →
    ∀ V M M₁ : ℝ, 0 ≤ V → (∀ s ∈ Set.Icc 0 V, |G s| ≤ M) → (∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁) →
      |∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
          (p : ℝ) * Real.log p ^ 2 / ((p : ℝ) - 1) ^ 2 * G (Real.log p)
          - ∫ s in (0 : ℝ)..V, s * G s|
        ≤ A * (M * (1 + V + Real.log k) + M₁ * V ^ 2) :=
  ⟨2 * (Real.log 4 + 4) + 2 * PR.Ccorr + 2, fun _ hk G hG V M M₁ hV hM hM₁ =>
    PR.sum_prime_weight_aux hk G hG V M M₁ hV hM hM₁⟩
theorem sum_vonMangoldt_log_min_le : ∃ A : ℝ, ∀ Y X : ℝ, 1 ≤ Y → Y ≤ X →
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * Real.log n * min ((n : ℝ) / Y) (Y / n)
      ≤ A * Y * Real.log (2 * X) * (1 + Real.log (X / Y)) :=
  ⟨3 * (Real.log 4 + 4), fun _ _ hY hYX => PR.sum_min_aux hY hYX⟩
theorem sum_vonMangoldt_log_tail_le : ∃ A : ℝ, ∀ X : ℝ, 1 ≤ X →
    Summable (fun n : ℕ => if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0) ∧
    ∑' n : ℕ, (if X < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
      ≤ A * Real.log (2 * X) / X :=
  ⟨8 * (Real.log 4 + 4), fun _ hX => PR.tail_aux hX⟩
theorem sum_vonMangoldt_log_rpow_le : ∃ A : ℝ, ∀ z : ℝ, 1 ≤ z →
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)
      ≤ A * z ^ (1 / 32 : ℝ) * (1 + Real.log z) :=
  ⟨1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4), fun _ hz => PR.rpow_aux (by norm_num) hz⟩
end BHB.MT
end
end Src_BHB_MainT1_CommonPrime
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
