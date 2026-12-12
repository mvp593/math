/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49c
section Src_Distinct67_WPD_Short_Gamma
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace ShortRed
variable (D : NData)
theorem kappa_lt_gap (hD : D.h < 1 / 2) (κ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, κ * (T ^ D.h + 1) < T := by
  refine ⟨4 * κ ^ 2 + 4, by nlinarith [sq_nonneg κ], fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by nlinarith [sq_nonneg κ]
  have hT0 : 0 ≤ T := by linarith
  set s := Real.sqrt T with hs
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hT1
  have hκs : 2 * |κ| < s := by
    rw [hs]
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    rw [mul_pow, sq_abs]; linarith
  have hrp : T ^ D.h ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hD.le
  have hrp0 : 0 ≤ T ^ D.h := Real.rpow_nonneg hT0 _
  calc κ * (T ^ D.h + 1) ≤ |κ| * (T ^ D.h + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    _ ≤ |κ| * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
    _ = (2 * |κ|) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right hκs (by linarith)
    _ = T := by rw [← hs2]; ring
theorem fwd_hasSum (w : Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))
      (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
        * ((T : ℂ) * w.k 0) else 0) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hpt : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)
      = if ℓ * (m * k) = n then ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0 := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      have hN : 0 < ℓ * (m * k) := Nat.mul_pos hℓ hmk
      have hNR : (0:ℝ) < ((ℓ * (m * k) : ℕ) : ℝ) := by exact_mod_cast hN
      have hlog : Real.log ℓ + Real.log ((m:ℝ) * k / n)
          = Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n := by
        rw [← Real.log_mul hℓR.ne' hx.ne', ← Real.log_div hNR.ne' hnR.ne']
        congr 1
        push_cast
        ring
      unfold Fpk
      rw [hlog]
      split_ifs with h
      · rw [h, sub_self, mul_zero]
      · have hκ : w.kappa < |T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)| := by
          have hg := FejerPrimeMoments.integer_gap hn hN (fun e => h e.symm)
          rw [abs_mul, abs_of_pos hT, abs_sub_comm]
          calc w.kappa < T * (1 / ((n:ℝ) + 1)) := by
                rw [mul_one_div, lt_div_iff₀ (by positivity)]; exact hgap
            _ ≤ T * |Real.log n - Real.log ((ℓ * (m * k) : ℕ) : ℝ)| :=
                mul_le_mul_of_nonneg_left hg hT.le
        have hz : w.k (T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)) = 0 :=
          TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight hκ
        rw [hz, mul_zero, mul_zero]
  have hs := hasSum_single (f := fun ℓ : ℕ => if ℓ * (m * k) = n then
      ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0) (n / (m * k)) (fun ℓ hℓ => by
    rw [if_neg]
    intro h
    apply hℓ
    rw [← h, Nat.mul_div_cancel _ hmk])
  convert hs using 1
  · exact funext hpt
  · by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos (Nat.div_mul_cancel hd)]
    · rw [if_neg hd, if_neg (fun h => hd (Dvd.intro_left _ h))]
theorem Forw_eq_tri (w : Weight) (T : ℝ) : D.Forw w T = tri D T fun k m n =>
    (((if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
      * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
  unfold NData.Forw tri forwCoef
  rw [mul_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (D.v T n / (n : ℝ))]
theorem PsV_eq (w : Weight) (hD : D.h < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    PsV D w T = ReflV D w T + D.Forw w T := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := kappa_lt_gap D hD w.kappa
  refine ⟨max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  rw [Forw_eq_tri D w T]
  unfold PsV ReflV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hn1, hnT⟩ := mem_S D hT2 hn
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm1
  have hn1R : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnR : (0:ℝ) < n := by linarith
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hgap : w.kappa * ((n:ℝ) + 1) < T := by
    have h1 := hT₀ T hTT
    have h2 := w.kappa_pos
    nlinarith
  have hfw := fwd_hasSum w hT0 hk1 hm1 hn1 hgap
  have hR : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ)
      = ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
        ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      unfold Fpk
      rw [← div_div, Real.log_div hx.ne' hℓR.ne', neg_add_eq_sub]
  have hRs : Summable (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
      ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))) := by
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt] at hℓ
    have hℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < ℓ :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hℓ)
    have hnℓ : (ℓ : ℝ) ≤ (n : ℝ) * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn1R
    have hnℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < (n : ℝ) * ℓ := hℓ'.trans_le hnℓ
    have hn0 : (0 : ℝ) < (n : ℝ) * ℓ := lt_trans (by positivity) hnℓ'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnℓ'
    simp only [hz, mul_zero]
  have hsplit : Pside w T ((m:ℝ) * k / n)
      = (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
          * ((T : ℂ) * w.k 0) else 0)
        + ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
          ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    unfold Pside
    simp_rw [mul_add, hR]
    rw [hfw.summable.tsum_add hRs, hfw.tsum_eq]
  have hfwd : ccs D T k m n * (if m * k ∣ n then
        ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0)
      = (((if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
          * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
    by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos hd]
      set ℓ₀ := n / (m * k) with hℓ₀
      have hℓ : ℓ₀ * (m * k) = n := Nat.div_mul_cancel hd
      have hℓR' : (ℓ₀ : ℝ) * ((m : ℝ) * k) = n := by exact_mod_cast hℓ
      have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt (ℓ₀ : ℝ) = n := by
        rw [← Real.sqrt_mul (by positivity)]
        have e : (m:ℝ) * k * n * ℓ₀ = (n:ℝ) * n := by
          calc (m:ℝ) * k * n * ℓ₀ = ((ℓ₀ : ℝ) * ((m : ℝ) * k)) * n := by ring
            _ = (n:ℝ) * n := by rw [hℓR']
        rw [e]
        exact Real.sqrt_mul_self hnR.le
      have hreal : cc D T k m n / Real.sqrt ((m:ℝ) * k * n) * (Λ ℓ₀ / Real.sqrt (ℓ₀ : ℝ))
          = bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ ℓ₀ * (D.v T n / n) := by
        rw [div_mul_div_comm, hsq]
        unfold cc
        ring
      unfold ccs
      rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
    · rw [if_neg hd, if_neg hd, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul]
  dsimp only
  rw [hsplit, mul_add, hfwd, add_comm]
theorem GamV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) : GamV D w T = D.Gdiag w T + GoffV D w T := by
  have hdiag : D.Gdiag w T = tri D T fun k m n => if m * k = n then
      (((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m) * (D.v T n / n) : ℝ) : ℂ) * Gam w T 1 else 0 := by
    unfold NData.Gdiag tri diagCoef
    rw [mul_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [mul_comm (D.v T n / (n : ℝ))]
    · rw [mul_zero, Complex.ofReal_zero, zero_mul]
  rw [hdiag]
  unfold GamV GoffV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  split_ifs with h
  · rw [add_zero]
    have hnR : (0:ℝ) < n := by exact_mod_cast (mem_S D hT hn).1
    have hmk : (m:ℝ) * k = n := by exact_mod_cast h
    have hx : (m:ℝ) * k / n = 1 := by rw [hmk, div_self hnR.ne']
    have hsq : Real.sqrt ((m:ℝ) * k * n) = n := by
      rw [hmk]; exact Real.sqrt_mul_self hnR.le
    rw [hx]
    unfold ccs cc
    rw [hsq]
    congr 2
    ring
  · rw [zero_add]
theorem far_sum (hD : D.h < 1 / 2) {T : ℝ} (hT : 2 ≤ T) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) ≤ 16 * T ^ (1/4 : ℝ) * T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  set q := T ^ (1/4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hT0 _
  have hq4 : q ^ 4 = T := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hq6 : q ^ 6 = Xtr T := by
    rw [hq, Xtr, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hSp : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ 2 * q := by
    have h1 : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ ∑ n ∈ Finset.Icc 1 ⌊ymol D.h T⌋₊, 1 / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (D.hS T hT) (fun _ _ _ => by positivity)
    refine h1.trans ((GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_)
    have := GammaAux.sqrt_rpow_le hT1 hD.le
    unfold ymol; linarith
  have hSk : ∑ k ∈ Krange D.L.θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := GammaAux.sqrt_rpow_le hT1 D.L.hθ'.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange D.L.θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]
theorem near_sum {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange D.L.θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊M / k⌋₊, ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := by
    intro k _
    rw [Finset.sum_comm]
    have hnn : ∀ m : ℕ, 0 ≤ ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := fun m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    calc ∑ m ∈ Mrange (Xtr T), ∑ p ∈ D.S T,
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
        = ∑ m ∈ Mrange (Xtr T), (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ = ∑ m ∈ (Mrange (Xtr T)).filter (fun m => m ∈ Finset.Ioc 0 ⌊M / k⌋₊),
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            (fun m _ _ => hnn m)
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol D.L.θ T⌋₊ hM hT)
theorem term_le (w : Weight) {T W CG M : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hCG : 0 ≤ CG)
    {k m p : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hpM : 2 * (p:ℝ) ≤ M) (hne : m * k ≠ p)
    (hcc : |cc D T k m p| ≤ W)
    (hG : ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ CG * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG / T) :
    ‖ccs D T k m p * Gam w T ((m:ℝ) * k / p)‖ ≤
      W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hdR : (0:ℝ) < (m:ℝ) * k := mul_pos hmR hkR
  have hdne : (p:ℝ) ≠ (m:ℝ) * k := by
    intro h; apply hne; exact_mod_cast h.symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : 0 < Real.sqrt ((m:ℝ) * k * p) := Real.sqrt_pos.mpr (by positivity)
  have hB : 1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) = 1 / Real.sqrt ((m:ℝ) * k * p) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmR
    have : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hkR
    have : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hpR
    field_simp
  have hccs : ‖ccs D T k m p‖ = |cc D T k m p| / Real.sqrt ((m:ℝ) * k * p) := by
    unfold ccs; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hspos]
  rw [hB, norm_mul, hccs]
  set s := Real.sqrt ((m:ℝ) * k * p) with hs
  set ℓ := Real.log ((m:ℝ) * k / p) with hℓ
  have hden : 0 < 1 + T ^ 2 * ℓ ^ 2 := by positivity
  have h1 : |cc D T k m p| / s * ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T) := by
    have : |cc D T k m p| / s ≤ W / s := div_le_div_of_nonneg_right hcc hspos.le
    exact mul_le_mul this hG (norm_nonneg _) (div_nonneg hW hspos.le)
  refine h1.trans ?_
  have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
    split_ifs <;> positivity
  have hWC : 0 ≤ W * CG := mul_nonneg hW hCG
  have hc1 : 1 ≤ 1 / Real.log 2 ^ 2 + 1 := by
    have : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
    linarith
  by_cases hnear : (p:ℝ) ≤ 2 * ((m:ℝ) * k) ∧ (m:ℝ) * k ≤ 2 * p
  · have hgn := ReflectedPackets.gamma_near hdR hpR hT hnear.1 hnear.2 hdne
    rw [← Real.log_div hdR.ne' hpR.ne', ← hℓ, ← hs] at hgn
    have hmem : m ∈ Finset.Ioc 0 ⌊M / k⌋₊ := by
      refine Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hkR]; linarith [hnear.2]
    rw [if_pos hmem]
    have e1 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        = W * CG * (T / (s * (1 + (T * ℓ) ^ 2))) + W * CG / T * (1 / s) := by
      field_simp
    have e2 : W * CG * 8 * (((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2))
        = W * CG * (8 * ((m:ℝ) * k) / (T * ((p:ℝ) - (m:ℝ) * k) ^ 2)) := by
      push_cast; field_simp
    rw [e1, e2]
    have h3 : W * CG / T * (1 / s) ≤ W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      have : 0 ≤ W * CG / T * (1 / s) := by positivity
      calc W * CG / T * (1 / s) = 1 * (W * CG / T * (1 / s)) := by ring
        _ ≤ (1 / Real.log 2 ^ 2 + 1) * (W * CG / T * (1 / s)) := mul_le_mul_of_nonneg_right hc1 this
        _ = _ := by ring
    exact add_le_add (mul_le_mul_of_nonneg_left hgn hWC) h3
  · have hfar : Real.log 2 ≤ |ℓ| := by
      rcases not_and_or.mp hnear with h | h
      · push Not at h
        have hx : (m:ℝ) * k / p ≤ 1 / 2 := by
          rw [div_le_iff₀ hpR]; linarith
        have hl : ℓ ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) hx
        rw [one_div, Real.log_inv] at hl
        exact le_trans (by linarith) (neg_le_abs ℓ)
      · push Not at h
        have hx : 2 ≤ (m:ℝ) * k / p := by
          rw [le_div_iff₀ hpR]; linarith
        have hl : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hx
        exact le_trans hl (le_abs_self ℓ)
    have hsq : Real.log 2 ^ 2 ≤ ℓ ^ 2 := by
      rw [← sq_abs ℓ]; exact pow_le_pow_left₀ hlog2.le hfar 2
    have hT2 : T ^ 2 * Real.log 2 ^ 2 ≤ 1 + T ^ 2 * ℓ ^ 2 := by nlinarith [sq_nonneg T]
    have h4 : CG * T / (1 + T ^ 2 * ℓ ^ 2) ≤ CG * (1 / Real.log 2 ^ 2) / T := by
      rw [div_le_iff₀ hden]
      have : CG * (1 / Real.log 2 ^ 2) / T * (1 + T ^ 2 * ℓ ^ 2)
          ≥ CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have e : CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) = CG * T := by
        field_simp
      linarith
    have h5 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        ≤ W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hW hspos.le)
    have e3 : W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T)
        = W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      field_simp
    have h6 : 0 ≤ W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := mul_nonneg (by positivity) hind0
    linarith
theorem norm_GoffV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖GoffV D w T‖ ≤ C * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
  obtain ⟨CG, TG, hG⟩ := norm_Gam_near w
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  obtain ⟨Mf, hMf1, hMf⟩ : ∃ Mf : ℝ, 1 ≤ Mf ∧ ∀ T : ℝ, 2 ≤ T → ∀ n, |D.v T n| ≤ Mf :=
    ⟨max D.M 1, le_max_right _ _, fun T hT n => (D.hM.2 T hT n).trans (le_max_left _ _)⟩
  obtain ⟨T₂, hT₂1, hT₂⟩ := kappa_lt_gap D hD w.kappa
  set CG' := max CG 0 with hCG'
  have hCG'0 : 0 ≤ CG' := le_max_right _ _
  set c₀ : ℝ := 1 / Real.log 2 ^ 2 + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨MP * Mf * CG' * 3 * (1152 + 16 * c₀), max TG (max T₂ 3), fun T hT => ?_⟩
  have hTG : T ≥ TG := le_trans (le_max_left _ _) hT
  have hTb : max T₂ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT2' : T ≥ T₂ := le_trans (le_max_left _ _) hTb
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hTb
  have hT2 : 2 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  set q := T ^ (1/4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hT1.le (by norm_num)
  have hX0 : 0 < Xtr T := by unfold Xtr; positivity
  set W := MP * (3 * L) * Mf with hW
  have hW0 : 0 ≤ W := by positivity
  set M := 2 * T ^ D.h with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ ≤
      W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
    intro p hp k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
      split_ifs <;> positivity
    by_cases hmk : m * k = p
    · rw [if_pos hmk, norm_zero]; positivity
    · rw [if_neg hmk]
      have hcc : |cc D T k m p| ≤ W := by
        unfold cc
        rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
        have hb := (abs_b_le' D) (fun x hx => (hMP x hx).1) hT1 hk
        have hv := hMf T hT2 p
        have hd : dco (Xtr T) m ≤ 3 * L :=
          (dco_le_log_two_mul hX0.le hm).trans (S1Aux.log_two_Xtr_le (by linarith))
        exact mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) (by linarith)) hv (abs_nonneg _)
          (by positivity)
      have hκ : w.kappa < T * |Real.log ((m:ℝ) * k / p)| := by
        have hN : 0 < m * k := by positivity
        have h1 : w.kappa * ((p:ℝ) + 1) < T := by
          have := hT₂ T hT2'
          have := w.kappa_pos
          nlinarith
        have := GammaAux.kappa_lt_mul_log hT0 (by omega) hN (Ne.symm hmk) h1
        rwa [Nat.cast_mul] at this
      have hxpos : 0 < (m:ℝ) * k / p := by
        have : (0:ℝ) < m := by exact_mod_cast hm1
        have : (0:ℝ) < k := by exact_mod_cast hk1
        have : (0:ℝ) < p := by exact_mod_cast hp1
        positivity
      have hGb := hG T hTG _ hxpos hκ
      have hGb' : ‖Gam w T ((m:ℝ) * k / p)‖
          ≤ CG' * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG' / T := by
        refine hGb.trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le)
            (by positivity)
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hT0.le
      have hpM : 2 * (p:ℝ) ≤ M := by rw [hM]; linarith
      exact term_le D w hT0 hW0 hCG'0 hk1 hm1 (by omega) hpM hmk hcc hGb'
  have hnear := near_sum D hT0 hM0
  have hfar := far_sum D hD hT2
  have hM2 : M ^ 2 / T ≤ 4 := by
    have h1 : (T ^ D.h) ^ 2 ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      calc T ^ (D.h * ((2:ℕ):ℝ)) ≤ T ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1.le (by push_cast; linarith)
        _ = T := Real.rpow_one T
    rw [div_le_iff₀ hT0, hM]; nlinarith
  have hlogK : 1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol D.L.θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol D.L.θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ D.L.θ ≤ T ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1.le (D.L.hθ'.le.trans (by norm_num))
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol D.L.θ T⌋₊; linarith
  unfold GoffV tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) := by ring
            _ ≤ 18 * 4 * (2 * L) := by gcongr
        exact add_le_add_left (mul_le_mul_of_nonneg_left hfac (by positivity)) _
    _ = MP * Mf * CG' * 3 * (1152 * L ^ 2 + 16 * c₀ * (q * L)) := by
        rw [hW]; field_simp; ring
    _ ≤ MP * Mf * CG' * 3 * (1152 * (q * L ^ 3) + 16 * c₀ * (q * L ^ 3)) := by
        have hL2 : L ^ 2 ≤ q * L ^ 3 := by
          have h1 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          have h2 : L ^ 3 ≤ q * L ^ 3 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 3]
          linarith
        have hL3 : q * L ≤ q * L ^ 3 := by
          have : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          exact mul_le_mul_of_nonneg_left this (by linarith)
        gcongr
    _ = MP * Mf * CG' * 3 * (1152 + 16 * c₀) * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
        rw [← hq, ← hL]; ring
end ShortRed
end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Gamma
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
