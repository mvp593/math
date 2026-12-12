/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51c
section Src_Distinct67_WPD_LongDev_LogPart
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
open D9.LongDevAux (Jk lgf dconv_eq_sum_S DB_lgf DB_kap2 reindex_S J_unit J_bound)
namespace LongDev
variable (D : NData)
def a1 (T : ℝ) : ℕ → ℝ := dconv (D.v T) BHB.MT.kap2
def zk (T : ℝ) (k n : ℕ) : ℝ := D.v T n * (Real.log n - Real.log k)
def a2 (T : ℝ) (k : ℕ) : ℕ → ℝ := dconv (zk D T k) lgf
theorem S_pos {T : ℝ} (hT : 2 ≤ T) : ∀ n ∈ D.S T, 0 < n :=
  fun n hn => BHB.Red.one_le_of_mem_Krange (D.hS T hT hn)
theorem v_zero {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by have := S_pos D hT 0 h; omega
theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) : |D.L.b T k| ≤ 1 :=
  LowBand.abs_b_le D.L D.hPb hT hk
theorem AV_split {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 0 < k) (u : ℕ) :
    D.AV T k u = a1 D T u + a2 D T k u := by
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  rw [a1, a2, dconv_eq_sum_S _ _ _ (D.hv T) (by simp [BHB.MT.kap2]) u,
    dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u, ← Finset.sum_add_distrib]
  show (∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0) = _
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs with hnu
  · rw [LowBand.PerKAux.acoefV_eq hk (S_pos D hT n hn)]
    unfold zk lgf
    ring
  · simp
theorem DB_v {T : ℝ} (hT : 2 ≤ T) : DB 2 D.M (D.v T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [v_zero D hT, abs_zero, dtau_zero_right, mul_zero]
  · have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    have h2 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ (by linarith [Real.log_natCast_nonneg n])
    calc |D.v T n| ≤ D.M := D.hM.2 T hT n
      _ ≤ D.M * (1 + Real.log n) ^ 2 * dtau 2 n := by
          have := D.hM.1
          nlinarith [mul_le_mul h2 h1 zero_le_one (by positivity)]
theorem DB_zk {T : ℝ} (hT : 2 ≤ T) {k : ℕ} : DB 1 (D.M * (2 * (1 + Real.log k))) (zk D T k) := by
  intro n
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : zk D T k 0 = 0 := by unfold zk; rw [v_zero D hT, zero_mul]
    rw [h0, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one hn.ne', mul_one, pow_one]
    have hy := D.hM.2 T hT n
    have hln := Real.log_natCast_nonneg n
    have hd : |Real.log n - Real.log k| ≤ Real.log n + Real.log k := by
      rw [abs_le]; constructor <;> linarith
    unfold zk
    rw [abs_mul]
    calc |D.v T n| * |Real.log n - Real.log k| ≤ D.M * (Real.log n + Real.log k) :=
          mul_le_mul hy hd (abs_nonneg _) hM
      _ ≤ D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) := by
          have hx : Real.log n + Real.log k ≤ 2 * (1 + Real.log k) * (1 + Real.log n) := by nlinarith
          have := mul_le_mul_of_nonneg_left hx hM
          linarith [show D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) =
            D.M * (2 * (1 + Real.log k) * (1 + Real.log n)) by ring]
theorem inner_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 1 ≤ k) :
    (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
      - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) =
    (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  have hT0 : 0 < T := by linarith
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  have h1 : DB (2 + 2) (D.M * 1) (a1 D T) :=
    (DB_v D hT).dconv DB_kap2 hM (by norm_num)
  have h2' : DB (1 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    (DB_zk D hT).dconv DB_lgf (by positivity) (by norm_num)
  have h2 : DB (2 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    h2'.mono (by norm_num) le_rfl (by positivity)
  have hAV : D.AV T k = fun u => a1 D T u + a2 D T k u := funext (AV_split D hT hk)
  have hDB : DB (2 + 2) (D.M * 1 + D.M * (2 * (1 + Real.log k)) * 1) (D.AV T k) := by
    rw [hAV]; exact h1.add h2
  rw [Asm.tsum_wtwo_sub_tsum_wmean w hDB hk hT0, hAV, Asm.Dev_add w h1 h2 hk hT0 (Or.inl rfl),
    Asm.Dev_add w h1 h2 hk hT0 (Or.inr rfl)]
  have h3 := Asm.tsum_wtwo_sub_tsum_wmean w h2 hk hT0
  obtain ⟨C1, hW1⟩ := LowBand.ArithAux.wtwo_decay w hT0 hk
  obtain ⟨C2, hW2⟩ := LowBand.ArithAux.wmean_decay w hT0 hk
  have hS : ∀ n ∈ D.S T, 1 ≤ n := S_pos D hT
  have hr1 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wtwo w.h T ((u : ℝ) / k)) hW1
  have hr2 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wmean w.h T ((u : ℝ) / k) (rmean k u)) hW2
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  have ha2 : ∀ u, (∑ n ∈ D.S T, if n ∣ u then zk D T k n * lgf (u / n) else 0) = a2 D T k u :=
    fun u => (dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u).symm
  simp only [ha2] at hr1 hr2
  have hlog : Dev w.h T (a2 D T k) k 1 + Dev w.h T (a2 D T k) k (-1) =
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
    rw [← h3, ← hr1, ← hr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Jk
    ring
  rw [← hlog]
  ring
theorem LinV_sub_MainV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.LinV w T - D.MainV w T =
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  unfold NData.LinV NData.MainV
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Asm.mem_Krange hk).1
  rw [← mul_sub, inner_eq D w hT hk1, mul_add]
theorem log_part (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ‖∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ C * T := by
  obtain ⟨CJ0, hCJ00, hCJ⟩ := J_bound w
  set θ := D.L.θ with hθdef
  set H := max D.h θ with hHdef
  have hθ0 : (0 : ℝ) < θ := D.L.hθ
  have hθH : θ ≤ H := le_max_right _ _
  have hhH : D.h ≤ H := le_max_left _ _
  have hH1 : H < 1 := max_lt D.hh₁ (by linarith [D.L.hθ'])
  have hε : (0 : ℝ) < 1 - H := by linarith
  have hM0 := D.hM.1
  set CJ := CJ0 * (D.M + 1) with hCJdef
  have hCJ0 : 0 ≤ CJ := by positivity
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 7
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁, eventually_ge_atTop 2,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hT2 hTε
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  have hTsplit : T ^ (1 - H) * T ^ H = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (H) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (H) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (H) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hS : ∀ n ∈ D.S T, 1 ≤ n ∧ n ≤ ⌊T ^ H⌋₊ ∧ (n : ℝ) ≤ T ^ H := by
    intro n hn
    have hmem := D.hS T hT2 hn
    have h1 := BHB.Red.one_le_of_mem_Krange hmem
    have h2 : (n : ℝ) ≤ T ^ H := (BHB.Red.le_of_mem_Krange hT0.le hmem).trans
      (Real.rpow_le_rpow_of_exponent_le hT1.le hhH)
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange D.L.θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (H)⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Asm.mem_Krange hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (H)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((D.S T).card : ℝ) ≤ M := by
    have hsub : D.S T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : (D.S T).card ≤ M)
  have hterm : ∀ k ∈ Krange D.L.θ T, ‖((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by
    intro k hk
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ BHB.Arith.dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hRHS : 0 ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsq : Squarefree k
    · have hb : |D.L.b T k / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk0]
        exact div_le_div_of_nonneg_right (abs_bcoef_le D hT1 hk) hk0.le
      have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
      have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
      have hlk0 := Real.log_natCast_nonneg k
      have hn_bound : ∀ n ∈ D.S T, ‖(zk D T k n : ℂ) * Jk w T k n‖ ≤
          (if ¬ k ∣ n then 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)
            else 0) := by
        intro n hn
        obtain ⟨hn1, _, hnT⟩ := hS n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        by_cases hkn : k ∣ n
        · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
        rw [if_pos hkn]
        have hpi : 0 < 2 * π * n := by positivity
        have hnT' : 2 * π * n ≤ T :=
          (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
        have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
          rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
        have h1 : (1 : ℝ) ≤ 2 * π * n := by
          have hp3 := Real.pi_gt_three
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc (1 : ℝ) ≤ 2 * π * 1 := by linarith
            _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
        have hYle : k * T / (2 * π * n) ≤ T * T := by
          rw [div_le_iff₀ hpi]
          calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
            _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
        have hYpos : 0 < k * T / (2 * π * n) := by positivity
        have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
          have h := Real.log_le_log hYpos hYle
          rw [Real.log_mul hT0.ne' hT0.ne'] at h
          linarith
        have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY
        have hz : |zk D T k n| ≤ (D.M + 1) * L := by
          have hln : Real.log n ≤ L := Real.log_le_log hn0 (hnT.trans h2θT)
          have hln0 := Real.log_natCast_nonneg n
          unfold zk
          rw [abs_mul]
          have hd : |Real.log n - Real.log k| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul ((D.hM.2 T hT2 n).trans (by linarith)) hd (abs_nonneg _) (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2 := by positivity
        calc |zk D T k n| * ‖Jk w T k n‖
            ≤ ((D.M + 1) * L) * (CJ0 * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)) :=
              mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogY hCJ00) hX)) (norm_nonneg _) (by positivity)
          _ = 3 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              rw [hCJdef]; ring
          _ ≤ 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              have : 0 ≤ CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
                positivity
              nlinarith
      have hsp := ReflectedLog.label_spacing hk1 ((D.S T).filter (fun n => ¬ k ∣ n))
        (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      have hcf : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
        (by exact_mod_cast Finset.card_filter_le _ _ : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ)
          ≤ (D.S T).card).trans hcard
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hsum : ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
          calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = 4 * L * M := by ring
        have h2 : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) * BHB.Arith.dtau 2 k ^ 2 ≤
            M * BHB.Arith.dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
        have h3 : 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2) ≤
            30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
          have hA : 4 * L * M ≤ 4 * L * M * BHB.Arith.dtau 2 k ^ 2 :=
            le_mul_of_one_le_right (by positivity) hτ1
          have hB : M * BHB.Arith.dtau 2 k ^ 2 ≤ L * (M * BHB.Arith.dtau 2 k ^ 2) :=
            le_mul_of_one_le_left (by positivity) hL
          have hC : 0 ≤ 6 * CJ * L ^ 2 := by positivity
          calc 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2)
              ≤ 6 * CJ * L ^ 2 * (4 * L * M * BHB.Arith.dtau 2 k ^ 2 + L * (M * BHB.Arith.dtau 2 k ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
            _ = 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by ring
        refine le_trans ?_ h3
        exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
      calc |D.L.b T k / k| * ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖
          ≤ 1 / k * (30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2) :=
            mul_le_mul hb hsum (norm_nonneg _) (by positivity)
        _ = BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by ring
    · have hb0 : D.L.b T k = 0 := LowBand.b_eq_zero_of_not_squarefree D.L hsq
      rw [hb0, zero_div, abs_zero, zero_mul]
      exact hRHS
  have hKsum : ∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hK : Krange D.L.θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 7 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (H) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (H) = T * T ^ (-(1 - H)) := by
      rw [← Real.rpow_one_add' hT0.le (by linarith)]
      norm_num
    calc L ^ 7 * M ≤ L ^ 7 * T ^ (H) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - H)) * L ^ 7) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 3 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 3 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 7 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LogPart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
