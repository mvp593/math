/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part43
section Src_D9_Short_Arith
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace S2
theorem mem_S (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h :=
  BHB.Arith.Asm.mem_Krange (D.hS T hT hn)
theorem v_zero (D : GData) {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by
    have := (mem_S D hT h).1
    omega
theorem v_eq_zero_of_gt (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) {n : ℕ}
    (hn : T ^ a < (n : ℝ)) : D.v T n = 0 :=
  D.hv T n fun hm => by
    have h1 := (mem_S D hT hm).2
    have h2 : T ^ D.h ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    linarith
theorem acoefV_zero_right (k M : ℕ) : acoefV k 0 M = 0 := by
  unfold acoefV
  refine Finset.sum_eq_zero fun n _ => ?_
  simp
theorem AV_eq_sum_divisors (D : GData) (T : ℝ) (k u : ℕ) :
    D.AV T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold GData.AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [D.hv T d, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)
theorem tsum_shift {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) (n : ℕ) :
    Summable (fun u : ℕ => (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) ∧
      ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
        ∑' u : ℕ, (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u : ℕ, (BHB.Arith.Asm.shiftSeq 0 (acoefV k 0) u : ℂ) * W u = 0 := by
      intro u
      unfold BHB.Arith.Asm.shiftSeq
      split_ifs <;> simp [acoefV_zero_right]
    refine ⟨?_, ?_⟩
    · simp only [h0]
      exact summable_zero
    · simp only [h0, acoefV_zero_right, Complex.ofReal_zero, zero_mul, tsum_zero]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity)
      (LowBand.ArithAux.DB_acoefV hk hn) hn
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine ⟨?_, BHB.Arith.Asm.tsum_shiftSeq hn (acoefV k n) W⟩
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq n (acoefV k n) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
theorem reindex (D : GData) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
      ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
  calc ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n)
      = ∑ n ∈ D.S T, ∑' u : ℕ,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(tsum_shift hT hk W hW n).2, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ D.S T,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n _ => (tsum_shift hT hk W hW n).1.mul_left _).symm
    _ = ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold GData.AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring
def atom1 (D : GData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf
def atom2 (D : GData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)
theorem DB_atom1 (D : GData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom1 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom1
    rw [v_zero D hT2, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := D.hM.2 T hT2 n
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    unfold atom1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith
theorem DB_atom2 (D : GData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom2 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom2
    rw [v_zero D hT2, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 : |D.v T n| ≤ Mf := by linarith [D.hM.2 T hT2 n]
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    have hL := LowBand.ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold atom2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith
theorem SuppLe_atom1 (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom1 D T Mf) := by
  intro n hn
  unfold atom1
  rw [v_eq_zero_of_gt D hT ha hn, zero_div]
theorem SuppLe_atom2 (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom2 D T Mf) := by
  intro n hn
  unfold atom2
  rw [v_eq_zero_of_gt D hT ha hn, zero_mul, zero_div]
theorem AV_eq (D : GData) (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => D.AV T k u) = fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
      - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [LowBand.ArithAux.seqA_zero_eq]
  rw [LowBand.ArithAux.sum_lin, AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [LowBand.ArithAux.acoefV_eq hk0 hd0]
  unfold atom1 atom2
  field_simp
  ring
def E1 (w : BHB.Weight) (D : GData) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) k s‖
def Esum (w : BHB.Weight) (D : GData) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))
theorem Esum_nonneg (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity
theorem sum_Esum (w : BHB.Weight) (D : GData) (θ' T Mf : ℝ) :
    ∑ k ∈ Krange θ' T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring
theorem norm_inner_le (w : BHB.Weight) (D : GData) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ MP) (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange θ T) :
    ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) * (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hF1 := DB_atom1 D hMf hT
  have hF2 := DB_atom2 D hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (D.AV T k) := by
    refine LowBand.ArithAux.DB_congr
      (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf) fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖BHB.Arith.Dev w.h T (D.AV T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (D.AV T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, LowBand.ArithAux.Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |bcoefP taper78 θ T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le dataU hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |bcoefP taper78 θ T k / k| *
        ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring
end S2
namespace GData
variable (D : GData)
theorem LinVp_eq_LinV (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.LinVp w T = D.LinV w T := by
  unfold GData.LinVp GData.LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring
theorem dev_short (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T := by
  obtain ⟨MP, hMP1, hMP⟩ := dataU.exists_MP
  have hMP' : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ MP := fun x hx => (hMP x hx).1
  set Mf : ℝ := D.M + 1 with hMfdef
  have hMf : D.M + 1 ≤ Mf := le_rfl
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ12 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  set θs : ℝ := max θ D.h with hθsdef
  have hθs0 : 0 < θs := lt_of_lt_of_le hθ0 (le_max_left _ _)
  have hθs1 : θs < 1 / 2 := max_lt hθ12 hD
  obtain ⟨C₁, T₁, hC₁⟩ := BHB.Arith.DevSum_seqA_le w hθs0 hθs1
  refine ⟨MP * Mf * (6 * |C₁|), max T₁ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 := LowBand.ArithAux.one_le_log hT3
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hMP0 : (0 : ℝ) < MP := by linarith
  have hF1 := S2.DB_atom1 D hMf hT3
  have hF2 := S2.DB_atom2 D hMf hT3
  have hsF1 := S2.SuppLe_atom1 D hT2 (le_max_right θ D.h) Mf
  have hsF2 := S2.SuppLe_atom2 D hT2 (le_max_right θ D.h) Mf
  have hC₁T : C₁ * T / Real.log T ≤ |C₁| * T / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hT0.le) hL0.le
  have hA : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 1) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 1 s hF1 hsF1 (by simp) (by simp) le_rfl hs).trans hC₁T
  have hB : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom2 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF2 hsF2 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hC : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF1 hsF1 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hsub : Krange θ T ⊆ Krange θs T := by
    intro k hk
    unfold Krange at hk ⊢
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, le_trans hk.2 (Nat.floor_le_floor ?_)⟩
    unfold ymol
    exact Real.rpow_le_rpow_of_exponent_le hT1.le (le_max_left _ _)
  have hdiff : D.LinV w T - D.MainV w T
      = ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) := by
    unfold GData.LinV GData.MainV
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hA1 := hA 1 (Or.inl rfl)
  have hA2 := hA (-1) (Or.inr rfl)
  have hB1 := mul_le_mul_of_nonneg_left (hB 1 (Or.inl rfl)) hL0.le
  have hB2 := mul_le_mul_of_nonneg_left (hB (-1) (Or.inr rfl)) hL0.le
  have hC1 := mul_le_mul_of_nonneg_left (hC 1 (Or.inl rfl)) hL0.le
  have hC2 := mul_le_mul_of_nonneg_left (hC (-1) (Or.inr rfl)) hL0.le
  have hK : |C₁| * T / Real.log T ≤ |C₁| * T := by
    rw [div_le_iff₀ hL0]
    exact le_mul_of_one_le_right (by positivity) hL1
  have hKL : Real.log T * (|C₁| * T / Real.log T) = |C₁| * T := by field_simp
  calc ∑ k ∈ Krange θ T, ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ ∑ k ∈ Krange θ T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum fun k hk => S2.norm_inner_le w D hMP' hMf hT3 hk
    _ ≤ ∑ k ∈ Krange θs T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (by positivity) (S2.Esum_nonneg w D hT1.le Mf k)
    _ = MP * Mf * (∑ k ∈ Krange θs T, S2.Esum w D T Mf k) := by rw [Finset.mul_sum]
    _ ≤ MP * Mf * (6 * |C₁| * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [S2.sum_Esum]
        nlinarith
    _ = MP * Mf * (6 * |C₁|) * T := by ring
end GData
end D9
end
end Src_D9_Short_Arith
section Src_D9_Main_SumK
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace M1
theorem dataU_θ : dataU.θ = θ := rfl
theorem dataU_b (T : ℝ) (k : ℕ) : dataU.b T k = bcoefP taper78 θ T k := rfl
theorem MainV_eq_perp (D : GData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.MainV w T =
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k n M : ℂ) * wmean w.h T ((M:ℝ) * n / k) (rmean k (M * n)) := by
  unfold GData.MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring
theorem MainV_eq_Iper (D : GData) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) : D.MainV w T =
    ((∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
      Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k) : ℝ) : ℂ) := by
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  rw [MainV_eq_perp D w hT1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (S2.mem_S D hT hn).1
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  rw [Complex.ofReal_mul]
  by_cases hsq : Squarefree k
  · rw [LowBand.PerKAux.tsum_eq_Iper w hT0 hk1 hn0 hsq]
  · have hb : bcoefP taper78 θ T k = 0 := b_eq_zero_of_not_squarefree dataU hsq
    rw [hb]
    simp
theorem sum_comp_kred_le {n : ℕ} (hn : 0 < n) (N : ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ k ∈ Finset.Icc 1 N, g (kred k n) ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 N, g K := by
  have hmaps : ∀ k ∈ Finset.Icc 1 N, kred k n ∈ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    obtain ⟨h1, h2⟩ := LowBand.SumKAux.kred_bounds (p := n) hk.1
    exact ⟨h1, h2.trans hk.2⟩
  calc ∑ k ∈ Finset.Icc 1 N, g (kred k n)
      = ∑ K ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N with kred k n = K, g (kred k n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ K ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) * g K := by
        refine Finset.sum_le_sum fun K _ => ?_
        calc ∑ k ∈ Finset.Icc 1 N with kred k n = K, g (kred k n)
            = ∑ k ∈ Finset.Icc 1 N with kred k n = K, g K :=
              Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          _ = (((Finset.Icc 1 N).filter (fun k => kred k n = K)).card : ℝ) * g K := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.divisors.card : ℝ) * g K := by
              refine mul_le_mul_of_nonneg_right ?_ (hg K)
              have hcard : ((Finset.Icc 1 N).filter (fun k => kred k n = K)).card ≤ n.divisors.card := by
                refine Finset.card_le_card_of_injOn (fun k => Nat.gcd k n) ?_ ?_
                · intro k _
                  exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn.ne'⟩
                · intro k₁ hk₁ k₂ hk₂ he
                  have e₁ : kred k₁ n = K := (Finset.mem_filter.mp hk₁).2
                  have e₂ : kred k₂ n = K := (Finset.mem_filter.mp hk₂).2
                  have he' : Nat.gcd k₁ n = Nat.gcd k₂ n := he
                  unfold kred at e₁ e₂
                  calc k₁ = k₁ / Nat.gcd k₁ n * Nat.gcd k₁ n :=
                        (Nat.div_mul_cancel (Nat.gcd_dvd_left k₁ n)).symm
                    _ = k₂ / Nat.gcd k₂ n * Nat.gcd k₂ n := by rw [e₁, he', ← e₂]
                    _ = k₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left k₂ n)
              exact_mod_cast hcard
    _ = (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 N, g K := by rw [Finset.mul_sum]
theorem sum_kred_le {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 0 < n) (hτ : n.divisors.card ≤ 4) :
    ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ 8 * (1 + Real.log T) ^ 4 := by
  have hθ : (0 : ℝ) ≤ θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hKr : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
  rw [hKr]
  have hg : ∀ m : ℕ, 0 ≤ BHB.Arith.dtau 2 m / (Nat.totient m : ℝ) := fun m =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 m) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ θ⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hθ hθ1 hT
  have hlogN : 0 ≤ Real.log (⌊T ^ θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  have hτR : (n.divisors.card : ℝ) ≤ 4 := by exact_mod_cast hτ
  have hS0 : 0 ≤ ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
    Finset.sum_nonneg fun K _ => hg K
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        sum_comp_kred_le hn _ (fun m => BHB.Arith.dtau 2 m / (Nat.totient m : ℝ)) hg
    _ ≤ 4 * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        mul_le_mul_of_nonneg_right hτR hS0
    _ ≤ 4 * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          LowBand.SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) (by norm_num)
    _ ≤ 4 * (1 + Real.log (⌊T ^ θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 4 * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)
    _ ≤ 8 * (1 + Real.log T) ^ 4 := by
        have : 0 ≤ (1 + Real.log T) ^ 4 := pow_nonneg (by linarith [Real.log_nonneg hT]) 4
        linarith
theorem two_pi_mul_le {h : ℝ} (hh : 0 < h) (hh₁ : h < 1) {T : ℝ} (hT : 1 ≤ T)
    (hT8 : (8 : ℝ) ^ (1 / (1 - h)) ≤ T) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ T ^ h) :
    2 * π * x ≤ T ∧ x ≤ T := by
  have hT0 : 0 < T := by linarith
  have h1h : 0 < 1 - h := by linarith
  have h8 : (8 : ℝ) ≤ T ^ (1 - h) := by
    have e : ((8 : ℝ) ^ (1 / (1 - h))) ^ (1 - h) = 8 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1h.ne', Real.rpow_one]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hT8 h1h.le
  have hsplit : T ^ (1 - h) * T ^ h = T := by
    rw [← Real.rpow_add hT0, sub_add_cancel, Real.rpow_one]
  have hTh0 : 0 ≤ T ^ h := Real.rpow_nonneg hT0.le _
  have hπ := Real.pi_le_four
  have hxT : 8 * x ≤ T := by
    calc 8 * x ≤ T ^ (1 - h) * T ^ h := mul_le_mul h8 hx hx0 (by linarith)
      _ = T := hsplit
  constructor <;> nlinarith [Real.pi_pos]
theorem per_n_le (D : GData) (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ n ∈ D.S T,
      |∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k)
        - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n|
        ≤ C * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := dataU.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |dataU.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  refine ⟨4 * MP * |C| * 8, max ((8 : ℝ) ^ (1 / (1 - D.h))) 2, fun T hT n hn => ?_⟩
  have hT2 : (2:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT8 : (8 : ℝ) ^ (1 / (1 - D.h)) ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  obtain ⟨hn1, hnT⟩ := S2.mem_S D hT2 hn
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨h2πn, hnT'⟩ := two_pi_mul_le D.hh D.hh₁ hT1.le hT8 hn0.le hnT
  have hlogn : Real.log n ≤ Real.log T := Real.log_le_log hn0 hnT'
  have hdiff : (∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
        (Real.log n - Real.log k)) - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n
      = ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * (Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k) - w.kap1 * (k * T / (2 * π * n)) / (Nat.totient (kred k n) : ℝ) *
            Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k)) := by
    unfold Phi
    simp only [dataU_θ, dataU_b]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hn0' : (n:ℝ) ≠ 0 := hn0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := sum_kred_le hT1.le (n := n) (by omega) (D.hτ T n hn)
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    positivity
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)) :=
        Finset.sum_le_sum fun k hk =>
          LowBand.SumKAux.term_le w dataU β hC hPb hT1 hn1' h2πn hlogn hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (8 * (1 + Real.log T) ^ 4) := mul_le_mul_of_nonneg_left hsumg hE0
    _ = 4 * MP * |C| * 8 * (1 + Real.log T) ^ 9 * ((T / n) ^ (1 - δ) + 1) := by ring
    _ ≤ 4 * MP * |C| * 8 * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
        have h910 : (1 + Real.log T) ^ 9 ≤ (1 + Real.log T) ^ 10 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have hc0 : 0 ≤ 4 * MP * |C| * 8 := by positivity
        have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h910 hc0) (by linarith)
theorem sum_n_le (D : GData) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
  have hM0 : 0 ≤ D.M := D.hM.1
  have hs := D.hh
  have hs' := D.hh₁
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ ≤ 1 := by norm_num
  have hq : 0 < δ * (1 - D.h) := mul_pos hδ0 (by linarith)
  have hac : 1 - δ * (1 - D.h) < 1 - δ * (1 - D.h) / 2 := by linarith
  have hsa : D.h ≤ 1 - δ * (1 - D.h) := by
    have : δ * (1 - D.h) ≤ 1 * (1 - D.h) := mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  obtain ⟨U, hU⟩ := LowBand.SumKAux.eventually_rpow_log_le hac 11
  refine ⟨2 * D.M * 2 ^ 11, δ * (1 - D.h) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : (2:ℝ) ≤ T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := LowBand.ArithAux.one_le_log hT3
  have hNT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T ^ D.h := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := D.hS T hT2
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) 10) (by linarith)
  have step1 : ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
        ≤ ∑ n ∈ D.S T, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right (D.hM.2 T hT2 n) (hXnn n)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun n _ _ =>
            mul_nonneg hM0 (hXnn n)
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊,
      (T / n) ^ (1 - δ) ≤ T ^ (1 - δ * (1 - D.h)) * (1 / (n:ℝ)) := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n:ℝ) ≤ ⌊T ^ D.h⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn0 : (0:ℝ) < n := by linarith
    have e1 : (T / n) ^ (1 - δ) = T ^ (1 - δ) * (n:ℝ) ^ δ * (1 / n) := by
      rw [Real.div_rpow hT0.le hn0.le, Real.rpow_sub hn0, Real.rpow_one]
      field_simp
    have h2 : (n:ℝ) ^ δ ≤ T ^ (D.h * δ) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hn0.le (hnN.trans hNT) hδ0.le
    have e3 : T ^ (1 - δ) * T ^ (D.h * δ) = T ^ (1 - δ * (1 - D.h)) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    rw [e1, ← e3]
    have h4 : 0 ≤ T ^ (1 - δ) := Real.rpow_nonneg hT0.le _
    have h5 : 0 ≤ 1 / (n:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) h5
  have hTa : 0 ≤ T ^ (1 - δ * (1 - D.h)) := Real.rpow_nonneg hT0.le _
  have hlogN : Real.log (⌊T ^ D.h⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hs.le hs'.le hT1.le
  have step2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
      ≤ T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T) := by
    calc ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, T ^ (1 - δ * (1 - D.h)) * (1 / (n:ℝ)) :=
          Finset.sum_le_sum hpt
      _ = T ^ (1 - δ * (1 - D.h)) * ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, 1 / (n:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left
            ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans (by linarith)) hTa
  have step3 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ) ≤ T ^ (1 - δ * (1 - D.h)) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hNT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le hsa)
  have hlog11 := hU T hTU
  have hpow : (1 + Real.log T) ^ 11 ≤ 2 ^ 11 * Real.log T ^ 11 := by
    calc (1 + Real.log T) ^ 11 ≤ (2 * Real.log T) ^ 11 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 11
      _ = 2 ^ 11 * Real.log T ^ 11 := by ring
  have hL10 : 0 ≤ (1 + Real.log T) ^ 10 := pow_nonneg (by linarith) 10
  calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = D.M * (1 + Real.log T) ^ 10 * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ D.M * (1 + Real.log T) ^ 10 * (T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hL10)
    _ = 2 * D.M * ((1 + Real.log T) ^ 10 * (1 + Real.log T) * T ^ (1 - δ * (1 - D.h)))
          - D.M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.h)) * Real.log T := by ring
    _ ≤ 2 * D.M * ((1 + Real.log T) ^ 11 * T ^ (1 - δ * (1 - D.h))) := by
        have : 0 ≤ D.M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.h)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hL10) hTa) (by linarith)
        have e : (1 + Real.log T) ^ 10 * (1 + Real.log T) = (1 + Real.log T) ^ 11 := by ring
        rw [e]
        linarith
    _ ≤ 2 * D.M * (2 ^ 11 * Real.log T ^ 11 * T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * D.M * 2 ^ 11 * (T ^ (1 - δ * (1 - D.h)) * Real.log T ^ 11) := by ring
    _ ≤ 2 * D.M * 2 ^ 11 * T ^ (1 - δ * (1 - D.h) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)
end M1
namespace GData
variable (D : GData)
theorem MainV_approx_Phi (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨C₂, T₂, h₂⟩ := M1.per_n_le D w β hβ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := M1.sum_n_le D
  refine ⟨|C₂| * C₃, η, max T₂ (max T₃ 2), hη, fun T hT => ?_⟩
  have hT₂ : T ≥ T₂ := le_trans (le_max_left _ _) hT
  have hT₃ : T ≥ T₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : (2:ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT1 : (1:ℝ) ≤ T := by linarith
  rw [M1.MainV_eq_Iper D w hT2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold GData.PhiSum
  have hsplit : (∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * Phi dataU β T n
      = ∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)| ≤
      |C₂| * (|D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) := by
    intro n hn
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTn : 0 ≤ T / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have := Real.rpow_nonneg hTn (1 - δ)
      positivity
    calc |D.v T n| * |(∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
          Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
            - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n|
        ≤ |D.v T n| * (C₂ * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ n hn) (abs_nonneg _)
      _ ≤ |D.v T n| * (|C₂| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)|
      ≤ ∑ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ D.S T, |C₂| * (|D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring
end GData
end D9
end
end Src_D9_Main_SumK
section Src_D9_Main_ClassLemmas
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace ClassAux
open LowBand.ClassesAux
def V1 (D : Data) (β : Betas) (T a u : ℝ) : ℝ :=
  ptaper D.P D.θ a * (Qpoly β.β₀ β.β₁ (Real.log T - Real.log (2 * π) - u)
    + u * (Real.log T - Real.log (2 * π) - u + β.βL))
def Vl (D : Data) (β : Betas) (T a u : ℝ) (ℓ : ℕ) : ℝ :=
  -ptaper D.P D.θ (a + Real.log ℓ / Real.log T) *
    (-Real.log ℓ * (Real.log ℓ + Real.log T - Real.log (2 * π) - u) + Real.log ℓ ^ 2 / 2
      - β.β₁ * Real.log ℓ + Real.log ℓ ^ 2 * ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) / ((ℓ : ℝ) - 1)
def Vll (D : Data) (T a : ℝ) (ℓ₁ ℓ₂ : ℕ) : ℝ :=
  Real.log ℓ₁ * Real.log ℓ₂ / (((ℓ₁ : ℝ) - 1) * ((ℓ₂ : ℝ) - 1)) *
    ptaper D.P D.θ (a + (Real.log ℓ₁ + Real.log ℓ₂) / Real.log T)
def row (D : Data) (β : Betas) (T a u z : ℝ) (e₁ e₂ : ℕ) : ℝ :=
  V1 D β T a u + ∑ ℓ ∈ ((primesUpTo z).erase e₁).erase e₂, Vl D β T a u ℓ
    + (1 / 2) * ∑ ℓ₁ ∈ ((primesUpTo z).erase e₁).erase e₂,
        ∑ ℓ₂ ∈ (((primesUpTo (z / ℓ₁)).erase e₁).erase e₂).erase ℓ₁, Vll D T a ℓ₁ ℓ₂
end ClassAux
end D9
end
end Src_D9_Main_ClassLemmas
section Src_D9_Main_ClassSplit
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace ClassAux
open LowBand.ClassesAux
end ClassAux
end D9
end
end Src_D9_Main_ClassSplit
section Src_D9_Main_Classes
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace ClassAux
open LowBand.ClassesAux
end ClassAux
end D9
end
end Src_D9_Main_Classes
section Src_D9_Main_Pieces
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace M3
theorem θ_pos : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_lt : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem dco_eq_log {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : (m : ℝ) ≤ X) : dco X m = Real.log m := by
  unfold dco
  rw [vcut_of_abs_le_one, mul_one]
  rw [abs_of_nonneg (by positivity), div_le_one hX]
  exact hm
theorem mem_Mrange {X : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ 2 * X) : m ∈ Mrange X := by
  unfold Mrange
  exact Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm⟩
theorem sum_Mrange_eq {X : ℝ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hnX : (n : ℝ) ≤ 2 * X)
    (g : ℕ → ℝ) :
    ∑ m ∈ Mrange X, (if m * k = n then g m else 0) = if k ∣ n then g (n / k) else 0 := by
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    have hiff : ∀ m : ℕ, m * k = n ↔ m = n / k := by
      intro m
      constructor
      · intro h
        rw [← h, Nat.mul_div_cancel _ hk]
      · intro h
        rw [h, Nat.div_mul_cancel hkn]
    have hc : ∀ m ∈ Mrange X, (if m * k = n then g m else 0) = (if m = n / k then g m else 0) := by
      intro m _
      by_cases h : m * k = n
      · rw [if_pos h, if_pos ((hiff m).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hiff m).mpr h'))]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Mrange X) (n / k) g, if_pos]
    refine mem_Mrange (Nat.div_pos (Nat.le_of_dvd hn hkn) hk) ?_
    calc ((n / k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n k
      _ ≤ 2 * X := hnX
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h
    exact hkn ⟨m, by rw [← h, mul_comm]⟩
end M3
end D9
end
end Src_D9_Main_Pieces
section Src_D9_Mertens2
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace MertensAux
theorem θ_pos : (0:ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_le_one : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT
def TS (Φ : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo (T ^ θ), ∑ q ∈ primesUpTo (T ^ (θ - xs T p)),
    Real.log p / p * (Real.log q / q) * Φ (xs T p) (xs T q)
def TI (Φ : ℝ → ℝ → ℝ) : ℝ := ∫ u in (0:ℝ)..θ, ∫ v in (0:ℝ)..(θ - u), Φ u v
inductive Sep : (ℝ → ℝ → ℝ) → Prop
  | prod {α β : ℝ → ℝ} : ContDiff ℝ 1 α → ContDiff ℝ 1 β → Sep fun u v => α u * β v
  | add {Φ Ψ : ℝ → ℝ → ℝ} : Sep Φ → Sep Ψ → Sep fun u v => Φ u v + Ψ u v
theorem Sep.congr {Φ Ψ : ℝ → ℝ → ℝ} (h : Sep Φ) (e : ∀ u v, Φ u v = Ψ u v) : Sep Ψ := by
  have : Φ = Ψ := funext fun u => funext fun v => e u v
  exact this ▸ h
theorem Sep.left {α : ℝ → ℝ} (hα : ContDiff ℝ 1 α) : Sep fun u _ => α u :=
  Sep.congr (Sep.prod hα (contDiff_const (c := (1:ℝ)))) fun u v => by simp
theorem Sep.right {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) : Sep fun _ v => β v :=
  Sep.congr (Sep.prod (contDiff_const (c := (1:ℝ))) hβ) fun u v => by simp
theorem Sep.mul {Φ Ψ : ℝ → ℝ → ℝ} (h₁ : Sep Φ) (h₂ : Sep Ψ) : Sep fun u v => Φ u v * Ψ u v := by
  induction h₁ with
  | @prod α β hα hβ =>
    induction h₂ with
    | @prod α' β' hα' hβ' =>
      exact Sep.congr (Sep.prod (hα.mul hα') (hβ.mul hβ')) fun u v => by dsimp only; ring
    | @add Φ₁ Φ₂ _ _ ih₁ ih₂ =>
      exact Sep.congr (Sep.add ih₁ ih₂) fun u v => by dsimp only; ring
  | @add Φ₁ Φ₂ _ _ ih₁ ih₂ =>
    exact Sep.congr (Sep.add ih₁ ih₂) fun u v => by dsimp only; ring
theorem Sep.const (c : ℝ) : Sep fun _ _ => c := Sep.left (contDiff_const (c := c))
theorem Sep.neg {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) : Sep fun u v => -Φ u v :=
  Sep.congr ((Sep.const (-1)).mul h) fun u v => by ring
theorem Sep.sub {Φ Ψ : ℝ → ℝ → ℝ} (h₁ : Sep Φ) (h₂ : Sep Ψ) : Sep fun u v => Φ u v - Ψ u v :=
  Sep.congr (h₁.add h₂.neg) fun u v => by ring
theorem Sep.div_const {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) (c : ℝ) : Sep fun u v => Φ u v / c :=
  Sep.congr (h.mul (Sep.const c⁻¹)) fun u v => by ring
theorem Sep.pow {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) (n : ℕ) : Sep fun u v => Φ u v ^ n := by
  induction n with
  | zero => exact Sep.congr (Sep.const 1) fun u v => by simp
  | succ n ih => exact Sep.congr (ih.mul h) fun u v => by ring
theorem Sep.cont {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) : Continuous (Function.uncurry Φ) := by
  induction h with
  | prod hα hβ => exact (hα.continuous.comp continuous_fst).mul (hβ.continuous.comp continuous_snd)
  | add _ _ h₁ h₂ => exact h₁.add h₂
macro "sep_tac" : tactic => `(tactic| repeat (first
  | apply Sep.left | apply Sep.right | apply Sep.sub | apply Sep.add | apply Sep.mul
  | apply Sep.neg | apply Sep.div_const | apply Sep.pow | fun_prop))
end MertensAux
end D9
end
end Src_D9_Mertens2
section Src_D9_Diagonal
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace DiagAux
theorem amgm_pt {η : ℝ} (hη : 0 < η) (a b : ℝ) : a * b ≤ η * a ^ 2 + b ^ 2 / (4 * η) := by
  have h : 0 ≤ (2 * η * a - b) ^ 2 / (4 * η) := by positivity
  have e : η * a ^ 2 + b ^ 2 / (4 * η) - a * b = (2 * η * a - b) ^ 2 / (4 * η) := by
    field_simp
    ring
  linarith
end DiagAux
theorem cross_amgm {wt : Zeta23.zetaZeroConfig.carrier → ℝ} (hwt : ∀ z, 0 ≤ wt z)
    {f g : Zeta23.zetaZeroConfig.carrier → ℂ} {A B η : ℝ} (hη : 0 < η)
    (hA : HasSum (fun z => wt z * ‖f z‖ ^ 2) A) (hB : HasSum (fun z => wt z * ‖g z‖ ^ 2) B) :
    ∃ v : ℝ, HasSum (fun z => wt z * (f z * (starRingEnd ℂ) (g z)).re) v ∧ |v| ≤ η * A + B / (4 * η) := by
  have hpt : ∀ z, |wt z * (f z * (starRingEnd ℂ) (g z)).re| ≤
      wt z * (η * ‖f z‖ ^ 2 + ‖g z‖ ^ 2 / (4 * η)) := by
    intro z
    rw [abs_mul, abs_of_nonneg (hwt z)]
    apply mul_le_mul_of_nonneg_left _ (hwt z)
    calc |(f z * (starRingEnd ℂ) (g z)).re| ≤ ‖f z * (starRingEnd ℂ) (g z)‖ := Complex.abs_re_le_norm _
      _ = ‖f z‖ * ‖g z‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := DiagAux.amgm_pt hη _ _
  have hS : HasSum (fun z => wt z * (η * ‖f z‖ ^ 2 + ‖g z‖ ^ 2 / (4 * η))) (η * A + B / (4 * η)) := by
    refine ((hA.mul_left η).add (hB.div_const (4 * η))).congr_fun fun z => ?_
    ring
  have hsum : Summable (fun z => wt z * (f z * (starRingEnd ℂ) (g z)).re) :=
    Summable.of_norm_bounded hS.summable (fun z => by rw [Real.norm_eq_abs]; exact hpt z)
  refine ⟨_, hsum.hasSum, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := hasSum_le (fun z => neg_le_of_abs_le (hpt z)) hS.neg hsum.hasSum
    linarith
  · exact hasSum_le (fun z => le_of_abs_le (hpt z)) hsum.hasSum hS
namespace DiagAux
end DiagAux
end D9
end
end Src_D9_Diagonal
section Src_D9_Long_Rows
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
def sumRowsG (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (row : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Krange y T, ∑ n ∈ S, ((PrincipalBand.mollifier F (Real.log T) k * c n : ℝ) : ℂ) * row k n
def recipRow (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)
theorem bcoefP_eq_mollifier {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    bcoefP taper78 θ T k = PrincipalBand.mollifier (PrincipalBand.taper (39/50)) (Real.log T) k := by
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  have ht₀ : 0 < T := by linarith
  have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hθ : θ ≠ 0 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hid : Real.log (ymol θ T / k) / Real.log (ymol θ T) = 1 - Real.log k / Real.log T / θ := by
    rw [ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
    field_simp
  rw [PrincipalBand.mollifier, bcoefP, hid, PrincipalBand.taper, taper78]
  congr 1
  simp only [PrincipalBand.theta, θ, ShortProbe.RealResidual.lengthExponent]
  ring
namespace L1
abbrev Fm : ℝ → ℝ := PrincipalBand.taper (39/50)
theorem abs_mollifier_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |PrincipalBand.mollifier Fm (Real.log T) k| ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp hk₂
    rwa [ymol] at h
  have h₀ : 0 ≤ Real.log k / Real.log T := div_nonneg (Real.log_natCast_nonneg k) hL.le
  have h₁ : Real.log k / Real.log T ≤ PrincipalBand.theta := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hk₀ hkT
    rw [Real.log_rpow hT₀] at h
    have he : PrincipalBand.theta = θ := by
      norm_num [PrincipalBand.theta, θ, ShortProbe.RealResidual.lengthExponent]
    rw [he]; linarith
  rw [PrincipalBand.mollifier, abs_mul]
  exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)) (abs_nonneg _)
    (PrincipalBand.taper_bound (by constructor <;> norm_num) _ ⟨h₀, h₁⟩)
theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoefP taper78 θ T k| ≤ 1 := by
  rw [bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1]
  exact abs_mollifier_le hT hk
theorem sumRowsG_add (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n + r₂ k n) = sumRowsG F T y S c r₁ + sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_add, Finset.sum_add_distrib]
theorem sumRowsG_sub (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n - r₂ k n) = sumRowsG F T y S c r₁ - sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_sub, Finset.sum_sub_distrib]
theorem sumRowsG_neg (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => -r k n) = -sumRowsG F T y S c r := by
  simp only [sumRowsG, mul_neg, Finset.sum_neg_distrib]
theorem sumRowsG_congr (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) {r₁ r₂ : ℕ → ℕ → ℂ}
    (h : ∀ k ∈ Krange y T, ∀ n ∈ S, r₁ k n = r₂ k n) :
    sumRowsG F T y S c r₁ = sumRowsG F T y S c r₂ :=
  Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => by rw [h k hk n hn]
theorem norm_sumRowsG_le (D : GData) {T : ℝ} (hT : 2 ≤ T) (r : ℕ → ℕ → ℂ) {g : ℕ → ℕ → ℝ}
    (hr : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ g k n) :
    ‖sumRowsG Fm T θ (D.S T) (D.v T) r‖ ≤ D.M * ∑ k ∈ Krange θ T, ∑ n ∈ D.S T, g k n := by
  have hT₁ : 1 < T := by linarith
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hm := abs_mollifier_le hT₁ hk
  have hv := D.hM.2 T hT n
  have hc : |PrincipalBand.mollifier Fm (Real.log T) k| * |D.v T n| ≤ D.M :=
    (mul_le_mul hm hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul hc (hr k hk n hn) (norm_nonneg _) D.hM.1
theorem sum_inv_S_le (D : GData) {T : ℝ} (hT : 2 ≤ T) :
    ∑ n ∈ D.S T, (1:ℝ) / n ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by
  have hS : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := by
    have h := D.hS T hT
    simpa only [Krange, ymol] using h
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    (BHB.Arith.sum_Icc_one_div_le_one_add_log _)
theorem card_Krange_le {T : ℝ} (hT : 0 < T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  simp only [Krange, ymol, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_pos_of_pos hT _).le
theorem n_le_rpow (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : (n:ℝ) ≤ T ^ D.h := by
  have h := (Finset.mem_Icc.mp (D.hS T hT hn)).2
  have h' := (Nat.le_floor_iff (by unfold ymol; positivity)).mp h
  rwa [ymol] at h'
theorem one_le_n (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n :=
  (Finset.mem_Icc.mp (D.hS T hT hn)).1
theorem k_lt_n {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : k ∈ Krange θ T) (hn : T ^ θ < (n:ℝ)) : k < n := by
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp (Finset.mem_Icc.mp hk).2
    rwa [ymol] at h
  exact_mod_cast hkT.trans_lt hn
theorem log_floor_le (D : GData) {T : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ Real.log T) :
    1 + Real.log ⌊T ^ D.h⌋₊ ≤ 2 * Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hMT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hT D.hh₁.le).trans_eq (Real.rpow_one T))
  by_cases hm : ⌊T ^ D.h⌋₊ = 0
  · rw [hm, Nat.cast_zero, Real.log_zero]; linarith
  · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hMT
    linarith
theorem band_boundG (D : GData) {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (r : ℕ → ℕ → ℂ)
    (hr : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ B / n) :
    ‖sumRowsG Fm T θ (D.S T) (D.v T) r‖ ≤ T ^ θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
  have hT₀ : 0 < T := by linarith
  apply (norm_sumRowsG_le D hT r hr).trans
  have hin : ∀ k ∈ Krange θ T, ∑ n ∈ D.S T, B / (n:ℝ) ≤ B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
    intro k _
    simp_rw [div_eq_mul_one_div B]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_S_le D hT) hB
  have hlog : 0 ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊]
  calc D.M * ∑ k ∈ Krange θ T, ∑ n ∈ D.S T, B / (n:ℝ)
      ≤ D.M * ∑ _k ∈ Krange θ T, B * (1 + Real.log ⌊T ^ D.h⌋₊) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) D.hM.1
    _ = D.M * ((Krange θ T).card * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.M * (T ^ θ * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        gcongr
        · exact D.hM.1
        · exact card_Krange_le hT₀
    _ = _ := by ring
theorem sumRowsG_recip (w : BHB.Weight) {T : ℝ} (hT : 1 < T) (D : GData) :
    sumRowsG Fm T θ (D.S T) (D.v T) (recipRow w T) = D.Forw w T := by
  let A : ℂ := (T : ℂ) * w.k 0
  let f : ℕ → ℕ → ℕ → ℝ := fun k m n => if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0
  have hterm : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T,
      ((PrincipalBand.mollifier Fm (Real.log T) k * D.v T n : ℝ) : ℂ) * recipRow w T k n =
        A * ((D.v T n / n * ∑ m ∈ Mrange (Xtr T),
          (if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0) : ℝ) : ℂ) := by
    intro k hk n _
    have hb := bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1
    have hs : (∑ m ∈ Mrange (Xtr T),
        (if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)) =
        bcoefP taper78 θ T k * ∑ m ∈ Mrange (Xtr T), f k m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      split_ifs <;> ring
    rw [hs, ← hb]
    unfold recipRow
    simp only [f]
    push_cast
    ring
  unfold GData.Forw
  rw [sumRowsG, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => hterm k hk n hn]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  unfold forwCoef
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
end L1
end D9
end
end Src_D9_Long_Rows
section Src_D9_Long_Explicit
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace L1
def kernel (w : BHB.Weight) (T : ℝ) (m k p n : ℕ) : ℂ :=
  ((1/Real.sqrt ((m:ℝ)*k*(n*p:ℕ)):ℝ):ℂ)*((T:ℂ)*w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ))))
theorem summable_kernel (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {m k p : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hp : 0 < p) : Summable (fun n : ℕ => (Λ n:ℂ) * kernel w T m k p n) := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply summable_of_ne_finset_zero (s:=Finset.range (⌊(m:ℝ)*k*Real.exp (w.kappa/T)⌋₊+1))
  intro n hn
  rw [Finset.mem_range,not_lt] at hn
  have he : (m:ℝ)*k*Real.exp (w.kappa/T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
    (by exact_mod_cast hn.trans (Nat.le_mul_of_pos_right n hp))
  have hnp : (0:ℝ) < (n*p:ℕ) := lt_trans (by positivity) he
  have hz : w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ)))=0 := by
    apply PO.bump_log_eq_zero (Bump.ofWeight w) hT (by positivity) (Or.inl ?_)
    rw [div_lt_iff₀ hnp,Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _),mul_comm]
    exact he
  simp only [kernel,hz,mul_zero]
theorem m_sum (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*∑' n : ℕ, (Λ n:ℂ)*kernel w T m k p n =
      ReflectedExplicit.poissonRow w T k p := by
  have hT₀ := zero_lt_one.trans_le hT
  have hX := Xtr_pos hT₀
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply PO.sum_tsum_poisson_split
  · intro m hm
    exact summable_kernel w hT₀ (Finset.mem_Icc.mp hm).1 hk hp
  · intro n hn
    have hn₀ : 0 < n := Nat.pos_of_ne_zero (fun he => by subst n; simp at hn)
    exact S1main_inner w hT hk (Nat.mul_pos hn₀ hp)
  · refine ⟨⌊2*Real.exp (w.kappa/T)*(k*Xtr T)⌋₊,fun n hn j => ?_⟩
    have he : 2*Real.exp (w.kappa/T)*(k*Xtr T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast hn.trans_le (Nat.le_mul_of_pos_right n hp))
    have hz : Iex w.k T (Real.log (((n*p:ℕ):ℝ)/k)) (((n*p:ℕ):ℝ)/(k*Xtr T))
        (2*Real.pi*j*(n*p:ℕ)/(k*T))=0 := by
      apply Iex_eq_zero (Bump.ofWeight w) hT₀ ?_ _ _
      exact (le_div_iff₀ (by positivity)).mpr he.le
    unfold Iterm1; rw [hz,mul_zero]
theorem recip_vanish (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k m n ℓ : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n) (hgap : w.kappa * ((n:ℝ) + 1) < T) (hℓ : 0 < ℓ) (hne : m * k * ℓ ≠ n) :
    Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) = 0 := by
  have hi := FejerPrimeMoments.integer_gap hn (Nat.mul_pos (Nat.mul_pos hm hk) hℓ) hne.symm
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm hk
  have hl' : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hid : Real.log ℓ + Real.log ((m:ℝ) * k / n) = Real.log (m * k * ℓ : ℕ) - Real.log n := by
    push_cast
    rw [Real.log_mul hmk.ne' hl'.ne', Real.log_div hmk.ne' hn'.ne']; ring
  rw [Fpk, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
  rw [abs_mul, abs_of_pos hT, hid, abs_sub_comm]
  have hg : w.kappa < T / ((n:ℝ) + 1) := (lt_div_iff₀ (by positivity)).mpr hgap
  exact hg.trans_le (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi hT.le)
theorem recip_m (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)))
      (((T : ℂ) * w.k 0) *
        (((if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)) := by
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : ∀ ℓ : ℕ, m * k * ℓ ≠ n → ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) = 0 := by
    intro ℓ hne
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · rw [recip_vanish w hT hk hm hn hgap hℓ hne]; simp
  by_cases hd : m * k ∣ n
  · obtain ⟨ℓ, hℓ⟩ := hd
    have hℓ₀ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · omega
      · exact h
    have hl' : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ₀
    have hnr : (n:ℝ) = (m:ℝ) * k * ℓ := by exact_mod_cast hℓ
    have hdiv : n / (m * k) = ℓ := by rw [hℓ, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hk)]
    rw [if_pos ⟨ℓ, hℓ⟩, hdiv]
    have hF : Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) = (T:ℂ) * w.k 0 := by
      have h0 : Real.log ℓ + Real.log ((m:ℝ) * k / n) = 0 := by
        rw [hnr, Real.log_div hmk.ne' (by positivity), Real.log_mul hmk.ne' hl'.ne']; ring
      rw [Fpk, h0, mul_zero]
    have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt ℓ = n := by
      rw [← Real.sqrt_mul (by positivity), show (m:ℝ) * k * n * ℓ = n * n by rw [hnr]; ring,
        Real.sqrt_mul_self hn'.le]
    have hval : ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) * ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) =
        ((dco (Xtr T) m * Λ ℓ / n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, hsq]
    have hs := hasSum_single (f := fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) ℓ
      (fun ℓ' hne => hz ℓ' (fun he => hne (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hk)
        (he.trans hℓ))))
    convert hs using 1
    rw [hF]
    linear_combination (-((T:ℂ) * w.k 0)) * hval
  · rw [if_neg hd, zero_div, Complex.ofReal_zero, mul_zero]
    have hall : (fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) = fun _ => 0 :=
      funext fun ℓ => hz ℓ (fun he => hd ⟨ℓ, he.symm⟩)
    rw [hall]
    exact hasSum_zero
theorem side_rowG (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      Pside w T ((m:ℝ) * k / n) = ReflectedExplicit.poissonRow w T k n + recipRow w T k n := by
  have hT₀ := zero_lt_one.trans_le hT
  rw [← m_sum w hT hk hn]
  unfold recipRow
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Icc.mp hm).1
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm' hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := recip_m w hT₀ hk hm' hn hgap
  have hd := (summable_kernel w hT₀ hm' hk hn).mul_left (dco (Xtr T) m : ℂ)
  have hterm : ∀ ℓ : ℕ, ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * (Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) +
        Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ))) =
      (dco (Xtr T) m : ℂ) * ((Λ ℓ : ℂ) * kernel w T m k n ℓ) +
      ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    have hl₀ : (0:ℝ) < ℓ := by exact_mod_cast hℓ
    have harg : -Real.log ℓ + Real.log ((m:ℝ)*k/n) = Real.log ((m:ℝ)*k/(ℓ*n:ℕ)) := by
      push_cast
      rw [Real.log_div hmk.ne' hn'.ne', Real.log_div hmk.ne' (mul_pos hl₀ hn').ne',
        Real.log_mul hl₀.ne' hn'.ne']
      ring
    have hk2 : Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ) =
        (T:ℂ) * w.k (T * Real.log ((m:ℝ)*k/(ℓ*n:ℕ))) := by
      rw [Fpk, harg]
    rw [hk2]
    simp only [kernel, Nat.cast_mul]
    rw [show (m:ℝ)*k*(ℓ*n) = ((m:ℝ)*k*n)*ℓ by ring, Real.sqrt_mul (mul_pos hmk hn').le]
    push_cast; ring
  unfold Pside
  conv_lhs => rw [← tsum_mul_left]
  rw [tsum_congr hterm, (hd.hasSum.add hr).tsum_eq, tsum_mul_left]
end L1
theorem zero_rowG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hgap : w.kappa * ((n : ℝ) + 1) < T) :
    -ReflectedExplicit.zeroRow w T k n = ReflectedExplicit.poissonRow w T k n + recipRow w T k n
      - ReflectedExplicit.poleRow w T k n - ReflectedExplicit.gammaRow w T k n := by
  rw [← L1.side_rowG w hT hk hn hgap]
  unfold ReflectedExplicit.zeroRow ReflectedExplicit.poleRow ReflectedExplicit.gammaRow
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : 0 < (m:ℝ)*k := by exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hm).1 hk
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Kx_eq hRH w (zero_lt_one.trans_le hT) (div_pos hmk hp'), Real.sqrt_div hmk.le,
    Real.sqrt_mul hmk.le]
  have hs : (Real.sqrt ((m:ℝ)*k):ℂ)^2 = (m:ℂ)*k := by exact_mod_cast Real.sq_sqrt hmk.le
  have ht : (Real.sqrt (n:ℝ):ℂ)^2 = (n:ℂ) := by exact_mod_cast Real.sq_sqrt hp'.le
  have h₁ : (Real.sqrt ((m:ℝ)*k):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hmk).ne'
  have h₂ : (Real.sqrt (n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp').ne'
  push_cast
  rw [← hs, ← ht]
  field_simp
  ring
theorem trace_identityG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) (D : GData) :
    zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      sumRowsG (PrincipalBand.taper (39/50)) T θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) := by
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  let K := Krange θ T
  let P := D.S T
  let Dm := Mrange (Xtr T)
  let S := K ×ˢ (P ×ˢ Dm)
  let a := bcoefP taper78 θ T
  let b := D.v T
  let c := dco (Xtr T)
  let coef (i : ℕ × ℕ × ℕ) := ((a i.1*b i.2.1*c i.2.2 : ℝ):ℂ)
  let atom (i : ℕ × ℕ × ℕ) (s : ℂ) := ((i.2.2*i.1:ℕ):ℂ)^(-s)*(starRingEnd ℂ) ((i.2.1:ℂ)^(-s))
  have hfun : (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      fun s => ∑ i ∈ S, coef i*atom i s := by
    funext s
    unfold Dtr BmolP GData.V dirPoly
    simp only [map_sum,map_mul,Complex.conj_ofReal]
    change (∑ m ∈ Dm, (c m:ℂ)*(m:ℂ)^(-s))*(∑ k ∈ K,(a k:ℂ)*(k:ℂ)^(-s))*
      (∑ p ∈ P,(b p:ℂ)*(starRingEnd ℂ) ((p:ℂ)^(-s)))=_
    rw [mul_assoc,mul_comm,Finset.sum_mul_sum,Finset.sum_mul]
    dsimp only [S]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [coef,atom]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    push_cast; ring
  have hpos (i : ℕ × ℕ × ℕ) (hi : i ∈ S) : 1 ≤ i.2.2*i.1 ∧ 1 ≤ i.2.1 := by
    obtain ⟨hk,hp,hm⟩ := Finset.mem_product.mp hi |>.imp_right Finset.mem_product.mp
    exact ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp (D.hS T hT hp)).1⟩
  rw [hfun,S1Aux.zsum_finset_sum w.h T S coef atom (fun i hi =>
    (zsum_cpow_mul_conj hRH w hT₀ (hpos i hi).1 (hpos i hi).2).1)]
  dsimp only [S]
  rw [Finset.sum_product]
  unfold sumRowsG
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  unfold ReflectedExplicit.zeroRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi : (k,p,m) ∈ S := Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hp,hm⟩⟩
  dsimp only [atom]
  rw [(zsum_cpow_mul_conj hRH w hT₀ (hpos _ hi).1 (hpos _ hi).2).2,
    ← bcoefP_eq_mollifier hT₁ (Finset.mem_Icc.mp hk).1]
  dsimp only [coef,a,b,c]
  push_cast; ring
end D9
end
end Src_D9_Long_Explicit
section Src_D9_Long_Reduction
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace L1
theorem θ_lt_half : θ < 1/2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_pos : 0 < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem norm5 (a b c d e : ℂ) : ‖a + b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a + b + c - d) e
  have h2 := norm_sub_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith
theorem zv_add_zd (hRH : RiemannHypothesis) (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.ZV w T +
      zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))‖ ≤ C * T := by
  obtain ⟨C,hC,hc⟩ := ReflectedDerivative.perturbation hRH w
  obtain ⟨Bz,hBz⟩ := norm_deriv_zeta_le
  refine ⟨C * (4 * D.M), ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  have hM := D.hM.1
  have hMT : 0 ≤ 4 * D.M * T := mul_nonneg (mul_nonneg (by norm_num) hM) hT₀.le
  let V : ℂ → ℂ := fun s => BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
  have hv : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ 4 * D.M * T := by
    intro ρ
    have hb := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le zero_le_one (subset_refl (Krange θ T))
      (bcoefP taper78 θ T) (fun k hk => abs_bcoef_le hT₁ hk) (ρ:ℂ).im
    have hvv := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hM (D.hS T hT)
      (D.v T) (fun n _ => D.hM.2 T hT n) (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at hb hvv
    change ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly (D.S T) (D.v T) ρ)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    unfold BmolP dirPoly
    apply (mul_le_mul hb hvv (norm_nonneg _) (by positivity)).trans
    have hex : T ^ (θ/2) * T ^ (D.h/2) ≤ T := by
      rw [← Real.rpow_add hT₀]
      have h₁ := D.hh₁
      have h₂ := θ_lt_half
      exact (Real.rpow_le_rpow_of_exponent_le hT₁.le (show θ/2 + D.h/2 ≤ 1 by linarith)).trans_eq
        (Real.rpow_one T)
    calc 2 * 1 * T ^ (θ/2) * (2 * D.M * T ^ (D.h/2)) = 4 * D.M * (T ^ (θ/2) * T ^ (D.h/2)) := by ring
      _ ≤ 4 * D.M * T := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hM)
  have hs : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := Bz * (4 * D.M * T)) 1
    intro ρ
    have h := hBz (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at h
    rw [mul_assoc, norm_mul, pow_one]
    exact (mul_le_mul h (hv ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hd : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (4 * D.M * T)) 0
    intro ρ
    rw [mul_assoc, norm_mul, pow_zero, mul_one]
    exact mul_le_mul (S1Aux.norm_Dtr_le _ (S1Aux.zero_re hRH ρ)) (hv ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  have heq : D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      zsum w.h T (fun s => (deriv riemannZeta s + Dtr (Xtr T) s) * V s) := by
    unfold GData.ZV Zcross zsum
    rw [← hs.tsum_add hd]
    exact tsum_congr fun ρ => by simp only [V]; ring
  rw [heq]
  exact (hc hT hMT V hv).trans_eq (by ring)
theorem gap_eventually (w : BHB.Weight) (D : GData) :
    ∀ᶠ T in atTop, ∀ n ∈ D.S T, w.kappa * ((n:ℝ) + 1) < T := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr D.hh₁)).eventually_gt_atTop (2*w.kappa)] with T hT hg
  intro n hn
  have hT₀ : 0 < T := by linarith
  have ht := Real.one_le_rpow (by linarith : (1:ℝ) ≤ T) D.hh.le
  have hp' := n_le_rpow D hT hn
  have h₁ : w.kappa*((n:ℝ)+1) ≤ T^D.h*(2*w.kappa) := by
    nlinarith only [mul_le_mul_of_nonneg_left hp' w.kappa_pos.le, mul_le_mul_of_nonneg_left ht w.kappa_pos.le]
  apply h₁.trans_lt ((mul_lt_mul_of_pos_left hg (Real.rpow_pos_of_pos hT₀ _)).trans_eq ?_)
  rw [← Real.rpow_add hT₀, add_sub_cancel, Real.rpow_one]
theorem zero_mode_boundG (w : BHB.Weight) (D : GData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)‖ ≤ C * T := by
  obtain ⟨C,T₀,hC,hZ⟩ := ReflectedPackets.zero_mode w
  refine ⟨98*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr θ_lt_half)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, eventually_ge_atTop T₀, eventually_ge_atTop (2:ℝ),
    hslow, hlow] with T hsc ht hT2 hslow hlow
  obtain ⟨hL,_,_,hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hX := Xtr_pos hT₀
  have hM := D.hM.1
  let B := C*(Xtr T/T)*(1+Real.log (4*Xtr T))^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he := band_boundG D hT2 hB (ReflectedRemainder.zeroMode w T) (by
    intro k hk n hn
    have hz := hZ T ht k n (Finset.mem_Icc.mp hk).1 (k_lt_n hT₀ hk (hlow n hn)).le
    let f := fun ℓ : ℕ => (Λ ℓ:ℂ)*Iterm1 w T k (ℓ*n) 0
    have hf (ℓ : ℕ) : ‖f ℓ‖=(Λ ℓ:ℝ)*‖Iterm1 w T k (ℓ*n) 0‖ := by
      simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have H (N : Finset ℕ) : (∑ ℓ ∈ N, ‖f ℓ‖) ≤ B/n := by
      simp_rw [hf]
      exact (hz N).trans_eq (by dsimp [B]; ring)
    exact (norm_tsum_le_tsum_norm (summable_of_sum_le (fun ℓ => norm_nonneg (f ℓ)) H)).trans
      (Real.tsum_le_of_sum_le (fun ℓ => norm_nonneg (f ℓ)) H))
  have hxl : Xtr T/T=T^(1/2:ℝ) := by
    calc
      _ = T^(3/2:ℝ)/T^(1:ℝ) := by rw [Real.rpow_one,Xtr]
      _ = _ := by rw [← Real.rpow_sub hT₀]; norm_num
  have hlog₀ : 0 ≤ 1+Real.log (4*Xtr T) := by
    have h := Real.log_nonneg (show 1 ≤ 4*Xtr T by linarith [one_le_Xtr hT]); linarith
  have hlog : 1+Real.log (4*Xtr T) ≤ 7*L := by
    rw [Xtr,Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hT₀ _).ne',Real.log_rpow hT₀]
    dsimp only [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hMlog := log_floor_le D hT hL
  have hs : L^3 ≤ T^(1/2-θ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,
      Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),L] using hslow
  have hpow : T^θ*T^(1/2:ℝ)*T^(1/2-θ)=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show θ+1/2+(1/2-θ)=1 by ring,Real.rpow_one]
  have hq := pow_le_pow_left₀ hlog₀ hlog 2
  apply he.trans
  dsimp only [B]; rw [hxl]
  have hθp : 0 < T ^ θ := Real.rpow_pos_of_pos hT₀ _
  have hhp : 0 < T ^ (1/2:ℝ) := Real.rpow_pos_of_pos hT₀ _
  calc T ^ θ * D.M * (C * T ^ (1/2:ℝ) * (1 + Real.log (4 * Xtr T)) ^ 2) * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ θ * D.M * (C * T ^ (1/2:ℝ) * (7 * L) ^ 2) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
          (mul_nonneg hθp.le hM)) hMlog (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (98*C*D.M*(T^θ*T^(1/2:ℝ)))*L^3 := by ring
    _ ≤ (98*C*D.M*(T^θ*T^(1/2:ℝ)))*T^(1/2-θ) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = 98*C*D.M*T := by rw [mul_assoc (98*C*D.M), hpow]
theorem linear_boundG (w : BHB.Weight) (D : GData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
        sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T)‖ ≤ C * T := by
  let ε := (1/2-θ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [θ_lt_half]
  have hε' : ε ≤ 1/2 := by dsimp [ε]; linarith [θ_pos]
  obtain ⟨C,T₀,hC,hE⟩ := ReflectedLinear.row_error w hε hε'
  refine ⟨4*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 hε).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, eventually_ge_atTop T₀, eventually_ge_atTop (2:ℝ),
    hslow, hlow] with T hsc ht hT2 hslow hlow
  obtain ⟨hL,hMX,_,hT₀⟩ := hsc
  let L := Real.log T
  let B := 2*C*T^(1/2+ε)*L^2
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hM := D.hM.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx : 2*T^D.h ≤ T := by
    rw [PrincipalBand.heightScale,Real.exp_log hT₀] at hMX
    have he := (le_div_iff₀ (by positivity)).mp hMX
    nlinarith only [he,mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Real.rpow_pos_of_pos hT₀ D.h).le,
      (Real.rpow_pos_of_pos hT₀ D.h).le]
  have he := band_boundG D hT2 hB
    (fun k n => ReflectedRemainder.otherModes w T k n - ReflectedLinear.linearRow w T k n) (by
    intro k hk n hn
    have hk₁ := (Finset.mem_Icc.mp hk).1
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk₁
    have hkp := (k_lt_n hT₀ hk (hlow n hn)).le
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hk₁.trans hkp
    have hpM := n_le_rpow D hT2 hn
    have hS : 2 ≤ (k:ℝ)*T/n := (le_div_iff₀ hp').mpr (by
      nlinarith only [hx,hpM,mul_le_mul_of_nonneg_right hk' hT₀.le])
    let S := (k:ℝ)*T/n
    have hs₀ : 0 < S := by dsimp [S]; positivity
    have hsT : S ≤ T := (div_le_iff₀ hp').mpr (by
      have hh : (k:ℝ) ≤ n := by exact_mod_cast hkp
      nlinarith only [mul_le_mul_of_nonneg_right hh hT₀.le])
    have hlog := Real.log_le_log hs₀ hsT
    have hS₀ : 0 ≤ Real.log S := Real.log_nonneg (by dsimp only [S]; linarith)
    have hpT : (n:ℝ) ≤ T := by linarith [Real.rpow_pos_of_pos hT₀ D.h]
    have hz := hE T ht k n hk₁ hkp hpT hS
    change ‖_‖ ≤ C/k*T^(-(1/2):ℝ)*(1+L)*S^(1+ε)*Real.log S at hz
    have hSp : S^(1+ε) ≤ S*T^ε := by rw [Real.rpow_add hs₀,Real.rpow_one]; gcongr
    have hfac : T^(-(1/2):ℝ)*T*T^ε=T^(1/2+ε) := by
      calc
        _ = T^(-(1/2):ℝ)*T^(1:ℝ)*T^ε := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀]; congr 1; ring
    apply hz.trans
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by dsimp [L]; linarith)
      (by positivity : 0 ≤ C/k*T^(-(1/2):ℝ))) hSp (by positivity) (by positivity)) hlog hS₀
        (by positivity)).trans_eq
    dsimp only [B,S]; rw [← hfac]; field_simp; ring)
  rw [← sumRowsG_sub]
  apply he.trans
  have hMlog := log_floor_le D hT hL
  have hs : L^3 ≤ T^ε := by
    simpa only [Real.norm_eq_abs,Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,L] using hslow
  have hpow : T^θ*T^(1/2+ε)*T^ε=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show θ+(1/2+ε)+ε=1 by dsimp [ε]; ring,Real.rpow_one]
  have hθp : 0 < T ^ θ := Real.rpow_pos_of_pos hT₀ _
  apply (mul_le_mul_of_nonneg_left hMlog (mul_nonneg (mul_nonneg hθp.le hM) hB)).trans
  calc
    _ = (4*C*D.M*(T^θ*T^(1/2+ε)))*L^3 := by dsimp [B]; ring
    _ ≤ (4*C*D.M*(T^θ*T^(1/2+ε)))*T^ε :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = _ := by rw [mul_assoc (4*C*D.M),hpow]
theorem pole_boundG (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dc, T₀, hD⟩ := norm_Hc_le w
  refine ⟨36 * D.M * |Dc|, ?_⟩
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr θ_lt_half)).bound zero_lt_one
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, h₁, h₂, eventually_ge_atTop T₀,
    eventually_ge_atTop (2:ℝ)] with T hsc h₁ h₂ ht hT2
  obtain ⟨hL, _, _, hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT1 : 1 ≤ T := by linarith
  have hM := D.hM.1
  have hp (a : ℝ) := Real.rpow_pos_of_pos hT₀ a
  have hL₁ : L ≤ T ^ (1/2 - θ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₁
  have hL₂ : L ≤ T ^ (1/2:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₂
  let N := ⌊2 * Xtr T⌋₊
  have hN : (N:ℝ) ≤ 2 * T ^ (3/2:ℝ) := Nat.floor_le (by unfold Xtr; positivity)
  have hNlog : 1 + Real.log N ≤ 4 * L := by
    by_cases hn : N = 0
    · rw [hn, Nat.cast_zero, Real.log_zero]; dsimp [L]; linarith
    · have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hN
      rw [Real.log_mul (by norm_num) (hp _).ne', Real.log_rpow hT₀] at h
      dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hdco : ∀ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 3 * L :=
    fun m hm => (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT2)
  have hDc : ‖Hc w (Complex.I / (2 * T))‖ ≤ |Dc| / T ∧ ‖Hc w (-Complex.I / (2 * T))‖ ≤ |Dc| / T := by
    have hd := div_le_div_of_nonneg_right (le_abs_self Dc) hT₀.le
    exact ⟨(hD T ht).1.trans hd, (hD T ht).2.trans hd⟩
  let B := 3 * L * (|Dc| / T) * (N + T * (1 + Real.log N))
  have hB : 0 ≤ B := by
    have : 0 ≤ 1 + Real.log N := by positivity [Real.log_natCast_nonneg N]
    dsimp [B]; positivity
  have hrow : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖ReflectedExplicit.poleRow w T k n‖ ≤ B / n := by
    intro k hk n hn
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast one_le_n D hT2 hn
    have hn0 : (0:ℝ) < n := by linarith
    have hnT : (n:ℝ) ≤ T := (n_le_rpow D hT2 hn).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 D.hh₁.le).trans_eq (Real.rpow_one T))
    have hterm : ∀ m ∈ Mrange (Xtr T), ‖(dco (Xtr T) m : ℂ) * (Hc w (Complex.I/(2*T))/(n:ℂ) +
        Hc w (-Complex.I/(2*T))/((m:ℂ)*k))‖ ≤ 3 * L * ((|Dc| / T) * ((1 + T * (1/(m:ℝ))) / n)) := by
      intro m hm
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg _ _)]
      apply mul_le_mul (hdco m hm) _ (norm_nonneg _) (by positivity)
      apply (norm_add_le _ _).trans
      rw [norm_div, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have e1 : ‖Hc w (Complex.I/(2*T))‖ / n ≤ |Dc| / T * (1/n) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hDc.1 hn0.le
      have e2 : ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ |Dc| / T * (T * (1/m) / n) := by
        have hmk : (m:ℝ) ≤ m * k := le_mul_of_one_le_right (by linarith) hk1
        calc ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ (|Dc| / T) / m :=
              div_le_div₀ (by positivity) hDc.2 (by linarith) hmk
          _ ≤ |Dc| / T * (T * (1/m) / n) := by
              rw [div_eq_mul_one_div (|Dc| / T)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ hn0]
              calc 1 / (m:ℝ) * n ≤ 1 / m * T := mul_le_mul_of_nonneg_left hnT (by positivity)
                _ = T * (1 / m) := by ring
      calc ‖Hc w (Complex.I/(2*T))‖ / n + ‖Hc w (-Complex.I/(2*T))‖ / (m * k)
          ≤ |Dc| / T * (1/n) + |Dc| / T * (T * (1/m) / n) := add_le_add e1 e2
        _ = |Dc| / T * ((1 + T * (1/(m:ℝ))) / n) := by ring
    unfold ReflectedExplicit.poleRow
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum hterm).trans
    have hsum1 : (∑ m ∈ Mrange (Xtr T), (1:ℝ)) = N := by simp [Mrange, N]
    have hsum2 : (∑ m ∈ Mrange (Xtr T), 1/(m:ℝ)) ≤ 1 + Real.log N :=
      BHB.Arith.sum_Icc_one_div_le_one_add_log N
    have hre : ∀ m : ℕ, 3 * L * ((|Dc| / T) * ((1 + T * (1/(m:ℝ))) / n)) =
        (3 * L * (|Dc| / T) / n) * (1 + T * (1/(m:ℝ))) := fun m => by ring
    simp_rw [hre]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    calc 3 * L * (|Dc| / T) / n * (N + T * ∑ m ∈ Mrange (Xtr T), 1/(m:ℝ))
        ≤ 3 * L * (|Dc| / T) / n * (N + T * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hsum2 hT₀.le])
            (by positivity)
      _ = B / n := by dsimp only [B]; ring
  apply (band_boundG D hT2 hB _ hrow).trans
  have hMlog := log_floor_le D hT1 hL
  have hB' : B ≤ 18 * |Dc| * L * T ^ (1/2:ℝ) := by
    have h32 : T ^ (3/2:ℝ) = T * T ^ (1/2:ℝ) := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hT₀, Real.rpow_one]
    have hin : (N:ℝ) + T * (1 + Real.log N) ≤ T * (6 * T ^ (1/2:ℝ)) := by
      have := mul_le_mul_of_nonneg_left hNlog hT₀.le
      nlinarith [mul_le_mul_of_nonneg_left hL₂ hT₀.le]
    dsimp only [B]
    calc 3 * L * (|Dc| / T) * (N + T * (1 + Real.log N)) ≤ 3 * L * (|Dc| / T) * (T * (6 * T ^ (1/2:ℝ))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 18 * |Dc| * L * T ^ (1/2:ℝ) := by field_simp; ring
  have hθp : 0 < T ^ θ := hp θ
  have hpow : T ^ θ * T ^ (1/2:ℝ) * T ^ (1/2 - θ) = T := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, show θ + 1/2 + (1/2 - θ) = 1 by ring, Real.rpow_one]
  calc T ^ θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ θ * D.M * (18 * |Dc| * L * T ^ (1/2:ℝ)) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB' (mul_nonneg hθp.le hM)) hMlog
          (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (36 * D.M * |Dc| * L * (T ^ θ * T ^ (1/2:ℝ))) * L := by ring
    _ ≤ (36 * D.M * |Dc| * L * (T ^ θ * T ^ (1/2:ℝ))) * T ^ (1/2 - θ) :=
        mul_le_mul_of_nonneg_left hL₁ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
          (abs_nonneg _)) hL₀.le) (by positivity))
    _ = 36 * D.M * |Dc| * T * L := by rw [mul_assoc (36 * D.M * |Dc| * L), hpow]; ring
theorem offSum_eq (w : BHB.Weight) (T : ℝ) (q : Finset ℕ) (a : ℕ → ℕ → ℕ → ℝ) :
    ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ q a = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      ∑ p ∈ q, if m*k=p then (0:ℂ) else (a k m p/Real.sqrt (((m*k:ℕ):ℝ)*p)) • Gam w T (((m*k:ℕ):ℝ)/p) :=
  rfl
theorem gamma_split (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 1 < T) :
    sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) = D.Gdiag w T +
      ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
        (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) := by
  have hlhs : sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) =
      ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
        ((if m * k = n then Gam w T 1 *
            ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ) else 0) +
         (if m*k=n then (0:ℂ) else ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) /
            Real.sqrt (((m*k:ℕ):ℝ)*n)) • Gam w T (((m*k:ℕ):ℝ)/n))) := by
    unfold sumRowsG ReflectedExplicit.gammaRow
    refine Finset.sum_congr rfl fun k hk => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
    rw [← bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1]
    have hmk : (0:ℝ) < (m:ℝ) * k := by
      exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1
    split_ifs with he
    · have hn' : (n:ℝ) = (m:ℝ) * k := by exact_mod_cast he.symm
      have h1 : (m:ℝ) * k / n = 1 := by rw [hn']; exact div_self hmk.ne'
      have h2 : Real.sqrt ((m:ℝ) * k * n) = n := by rw [hn']; exact Real.sqrt_mul_self hmk.le
      rw [h1, h2, add_zero]
      push_cast; ring
    · rw [zero_add, Complex.real_smul]
      push_cast; ring
  have hdiag : D.Gdiag w T = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
      (if m * k = n then Gam w T 1 * ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ)
        else 0) := by
    have hn : ∀ n : ℕ, D.v T n / n * diagCoef T n = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
        (if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      intro n
      unfold diagCoef
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have hswap : (∑ n ∈ D.S T, D.v T n / n * diagCoef T n) = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
        ∑ n ∈ D.S T, (if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      rw [Finset.sum_congr rfl fun n _ => hn n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    unfold GData.Gdiag
    rw [hswap, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hlhs, hdiag, offSum_eq]
  simp only [Finset.sum_add_distrib]
theorem gamma_off_boundG (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
      (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dg,hD,hE⟩ := ReflectedGamma.off_sum w
  refine ⟨3*D.M*Dg*(16+144), ?_⟩
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr D.hh₁)).eventually_gt_atTop (2*w.kappa)
  have hslow := (isLittleO_log_rpow_atTop (sub_pos.mpr D.hh₁)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, hpow, hslow, eventually_ge_atTop (2:ℝ)]
    with T hsc hgap hslow hT
  obtain ⟨hL,hMX,hXT,hT₀⟩ := hsc
  have hM := D.hM.1
  let h := D.h
  let L := Real.log T
  let K := ⌊ymol θ T⌋₊
  let N := ⌊2*Xtr T⌋₊
  let M := ⌊T^h⌋₊
  let q := D.S T
  have hT₁ : 1 ≤ T := by linarith
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have ht : 1 ≤ T^h := Real.one_le_rpow hT₁ D.hh.le
  have hMt : (M:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hMT := hMt.trans (hMX.trans hXT)
  have hKT : (K:ℝ) ≤ T := (Nat.floor_le (by unfold ymol; positivity)).trans (by
    unfold ymol
    exact (Real.rpow_le_rpow_of_exponent_le hT₁
      (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])).trans_eq (Real.rpow_one T))
  have hmul : T^h*T^(1-h)=T := by rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]
  have hg : w.kappa*(M+1)<T := by
    apply lt_of_le_of_lt (show w.kappa*(M+1) ≤ (T^h)*(2*w.kappa) by
      nlinarith only [mul_le_mul_of_nonneg_left hMt w.kappa_pos.le,mul_le_mul_of_nonneg_left ht w.kappa_pos.le])
    exact (mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hT₀ _)).trans_eq hmul
  have hpq : q ⊆ Finset.Icc 1 M := by simpa only [Krange, ymol] using D.hS T hT
  have ha : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ q,
      |bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n| ≤ 3*L*D.M := by
    intro k hk m hm n _
    rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
    have hb := abs_bcoef_le (by linarith) hk
    have hd := (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT)
    have hv := D.hM.2 T hT n
    calc |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T n| ≤ 1 * (3*L) * D.M :=
          mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) zero_le_one) hv (abs_nonneg _) (by positivity)
      _ = 3*L*D.M := by ring
  have hsum := hE T (3*L*D.M) K N M q _ hT (mul_nonneg (by positivity) hM) hg hpq ha
  have hN : (N:ℝ) ≤ 4*T^2 := by
    apply (Nat.floor_le (mul_nonneg (by norm_num) (Xtr_pos hT₀).le)).trans
    have hX : Xtr T ≤ T^2 := by
      rw [Xtr,← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
    nlinarith only [hX,sq_nonneg T]
  have hNs : Real.sqrt N ≤ 2*T := by
    apply (Real.sqrt_le_iff).mpr; exact ⟨by positivity,by nlinarith only [hN]⟩
  have hroot : Real.sqrt K*Real.sqrt M ≤ T := (mul_le_mul (Real.sqrt_le_sqrt hKT) (Real.sqrt_le_sqrt hMT)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hT₀.le)
  have hf : 8*Real.sqrt K*Real.sqrt N*Real.sqrt M/T ≤ 16*T := by
    rw [div_le_iff₀ hT₀]
    have hz := mul_le_mul hroot hNs (Real.sqrt_nonneg _) hT₀.le
    nlinarith only [hz]
  have hKlog : Real.log K ≤ L := by
    by_cases hk : K=0
    · rw [hk,Nat.cast_zero,Real.log_zero]; exact hL₀.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk) hKT
  have hLt : L ≤ T^(1-h) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hL₀.le,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,L]
      using hslow
  have hn : 18*(2*(M:ℝ))^2/T*(1+Real.log K) ≤ 144*T := by
    have hM2 : (M:ℝ)^2/T ≤ M := (div_le_iff₀ hT₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hMT (Nat.cast_nonneg (α:=ℝ) M)])
    have hML : (M:ℝ)*L ≤ T := (mul_le_mul hMt hLt hL₀.le (Real.rpow_pos_of_pos hT₀ _).le).trans_eq hmul
    calc
      _ = 72*((M:ℝ)^2/T)*(1+Real.log K) := by ring
      _ ≤ 72*M*(2*L) := mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by norm_num))
        (by dsimp [L] at *; linarith) (by positivity [Real.log_natCast_nonneg K]) (by positivity)
      _ ≤ _ := by nlinarith only [hML]
  exact hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add hf hn)
    (mul_nonneg (mul_nonneg (by positivity) hM) hD)).trans_eq (by ring))
theorem linear_rows (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 2 ≤ T) :
    sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T) = D.LinVp w T := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 < T := by linarith
  unfold sumRowsG GData.LinVp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := one_le_n D hT hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := (Finset.mem_Icc.mp hk).1
  rw [ReflectedArithmetic.divisor_row w hT₀ hk0 hn0, ← bcoefP_eq_mollifier hT₁ hk0]
  have hc : ∀ M : ℕ, ((BHB.MT.kap2 M - Real.log ((k:ℝ)/n) * Real.log M : ℝ) : ℂ) = (acoefV k n M : ℂ) := by
    intro M; rw [acoefV, ReflectedPackets.linear_coefficient hk0 hn0 M]
  simp_rw [hc]
  push_cast; ring
end L1
namespace GData
variable (D : GData)
theorem reduction_long (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨C₁, h₁⟩ := L1.zv_add_zd hRH w D
  obtain ⟨C₂, h₂⟩ := L1.zero_mode_boundG w D hlow
  obtain ⟨C₃, h₃⟩ := L1.linear_boundG w D hlow
  obtain ⟨C₄, h₄⟩ := L1.pole_boundG w D
  obtain ⟨C₅, h₅⟩ := L1.gamma_off_boundG w D
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + |C₅|, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, h₅, L1.gap_eventually w D, eventually_ge_atTop (Real.exp 1)]
    with T h₁ h₂ h₃ h₄ h₅ hgap hT
  have hT₀ : 0 < T := (Real.exp_pos 1).trans_le hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT₀).mpr hT
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hT1 : 1 < T := by linarith
  have hZD := trace_identityG hRH w hT2 D
  have hrows : -sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) =
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) +
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (recipRow w T) -
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T) -
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) := by
    rw [← L1.sumRowsG_neg, L1.sumRowsG_congr L1.Fm T θ (D.S T) (D.v T) (fun k hk n hn =>
      zero_rowG hRH w hT1.le (Finset.mem_Icc.mp hk).1 (L1.one_le_n D hT2 hn) (hgap n hn)),
      L1.sumRowsG_sub, L1.sumRowsG_sub, L1.sumRowsG_add]
  have hpois : sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) =
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T) +
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) :=
    L1.sumRowsG_add L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      (ReflectedRemainder.otherModes w T)
  have hrec := L1.sumRowsG_recip w hT1 D
  have hgam := L1.gamma_split w D hT1
  have hlin := L1.linear_rows w D hT2
  have key : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      (D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)))
      + sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      + (sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
          sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T))
      - sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)
      - ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
          (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) := by
    linear_combination (-1:ℂ) * hZD + hrows + hpois + hrec - hgam + hlin
  rw [key]
  set L := Real.log T
  have e (C : ℝ) : C * T ≤ |C| * T * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hT₀.le).trans
      (le_mul_of_one_le_right (mul_nonneg (abs_nonneg C) hT₀.le) hL)
  have e' (C : ℝ) : C * T * L ≤ |C| * T * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hT₀.le) (by linarith)
  refine (L1.norm5 _ _ _ _ _).trans ?_
  have := add_le_add (add_le_add (add_le_add (add_le_add ((h₁).trans (e C₁)) ((h₂).trans (e C₂)))
    ((h₃).trans (e C₃))) ((h₄).trans (e' C₄))) ((h₅).trans (e' C₅))
  linarith
end GData
end D9
end
end Src_D9_Long_Reduction
section Src_D9_Long_LargeCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace LargeCondAux
open BHB.Arith
theorem pairSet_bounds {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ θ * T ^ θ := by
  unfold pairSet at hn
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hn
  have hpq' := (Finset.mem_filter.mp hpq).1
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq'
  have hp' := Asm.mem_Krange (Finset.mem_filter.mp hp).1
  have hq' := Asm.mem_Krange (Finset.mem_filter.mp hq).1
  simp only at hp' hq' ⊢
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  push_cast
  exact mul_le_mul hp'.2 hq'.2 (Nat.cast_nonneg q) ((Nat.cast_nonneg p).trans hp'.2)
theorem rpow_theta_sq {T : ℝ} (hT : 0 < T) : T ^ θ * T ^ θ = T ^ (2 * θ) := by
  rw [← Real.rpow_add hT]; ring_nf
theorem abs_cU_le {T : ℝ} (hT : 1 < T) {m : ℕ} (hm : 1 ≤ m) (hmT : (m : ℝ) ≤ T) : |cU T m| ≤ 1 := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 ≤ Real.log m / Real.log T := div_nonneg (Real.log_natCast_nonneg m) hL.le
  have hx1 : Real.log m / Real.log T ≤ 1 := by
    rw [div_le_one hL]; exact Real.log_le_log hm0 hmT
  set x := Real.log m / Real.log T
  show |vcoef fU T m| ≤ 1
  unfold vcoef fU
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]
theorem abs_ycoef_le_two {T : ℝ} (hT : 1 < T) (n : ℕ) : |ycoef T n| ≤ 2 := by
  unfold ycoef
  split_ifs with hn
  · have hT0 : 0 < T := by linarith
    obtain ⟨hn1, hnT⟩ := pairSet_bounds hn
    have hθ : T ^ θ * T ^ θ ≤ T := by
      rw [rpow_theta_sq hT0]
      exact (Real.rpow_le_rpow_of_exponent_le hT.le
        (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])).trans_eq (Real.rpow_one T)
    have hn0 : n ≠ 0 := by omega
    have hmf : 1 ≤ n.minFac := Nat.minFac_pos n
    have hmfn : n.minFac ≤ n := Nat.minFac_le (by omega)
    have hq1 : 1 ≤ n / n.minFac := Nat.div_pos hmfn hmf
    have hqn : n / n.minFac ≤ n := Nat.div_le_self n _
    have h1 := abs_cU_le hT hmf ((by exact_mod_cast hmfn : (n.minFac : ℝ) ≤ n).trans (hnT.trans hθ))
    have h2 := abs_cU_le hT hq1 ((by exact_mod_cast hqn : ((n / n.minFac : ℕ) : ℝ) ≤ n).trans (hnT.trans hθ))
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (cU T n.minFac), abs_nonneg (cU T (n / n.minFac))]
  · rw [abs_zero]; norm_num
theorem ylong_zero (T : ℝ) (hT : 0 < T) : ylong T 0 = 0 := by
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (Finset.mem_filter.mp h).2
  have : (0 : ℝ) < T ^ βc := Real.rpow_pos_of_pos hT _
  push_cast at h2
  linarith
theorem abs_ylong_le {T : ℝ} (hT : 1 < T) (n : ℕ) : |ylong T n| ≤ 2 := by
  unfold ylong
  split_ifs
  · exact abs_ycoef_le_two hT n
  · rw [abs_zero]; norm_num
theorem DB_rd_of_bdd {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha0 : a 0 = 0) (hab : ∀ n, |a n| ≤ B)
    (g r : ℕ) : DB 2 B (rd a g r) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold rd
    rw [mul_zero, ha0, ite_self, abs_zero, dtau_zero_right, mul_zero]
  · have h1 : 1 ≤ (1 + Real.log m) ^ 2 := one_le_pow₀ (one_le_one_add_log_natCast m)
    have h2 : 1 ≤ dtau 2 m := one_le_dtau (by norm_num) hm.ne'
    have h3 : |rd a g r m| ≤ B := by
      unfold rd
      split_ifs
      · exact hab _
      · rw [abs_zero]; exact hB
    calc |rd a g r m| ≤ B := h3
      _ = B * 1 * 1 := by ring
      _ ≤ B * (1 + Real.log m) ^ 2 * dtau 2 m :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hB) h2 zero_le_one (by positivity)
theorem suppLe_mono {X Y : ℝ} {a : ℕ → ℝ} (ha : SuppLe X a) (h : X ≤ Y) : SuppLe Y a :=
  fun n hn => ha n (lt_of_le_of_lt h hn)
theorem X0_le_A0_mul {T : ℝ} (hT : 1 ≤ T) : X0 θ T ≤ A0 θ T * T ^ βc := by
  have hT0 : 0 < T := by linarith
  unfold X0 A0
  rw [← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT
    (by norm_num [eps, θ, ShortProbe.RealResidual.lengthExponent])
theorem two_theta_le_A0 {T : ℝ} (hT : 1 ≤ T) : T ^ θ * T ^ θ ≤ A0 θ T := by
  have hT0 : 0 < T := by linarith
  rw [rpow_theta_sq hT0]
  unfold A0
  exact Real.rpow_le_rpow_of_exponent_le hT
    (by norm_num [eps, θ, ShortProbe.RealResidual.lengthExponent])
theorem ylong_suppGt {T : ℝ} : SuppGt (T ^ βc) (ylong T) := by
  intro n hn
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (Finset.mem_filter.mp h).2
  linarith
theorem ylong_suppLe {T : ℝ} (hT : 1 ≤ T) : SuppLe (A0 θ T) (ylong T) := by
  intro n hn
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (pairSet_bounds (Finset.mem_filter.mp h).1).2
  linarith [two_theta_le_A0 hT]
theorem ylong_DB_two {T : ℝ} (hT : 1 < T) : DB 2 2 (ylong T) := by
  have h := DB_rd_of_bdd (by norm_num) (ylong_zero T (by linarith)) (abs_ylong_le hT) 1 1
  have he : rd (ylong T) 1 1 = ylong T := by
    funext m; simp [rd]
  rwa [he] at h
end LargeCondAux
open BHB.Arith LargeCondAux
theorem ylong_DB : ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 1 < T → BHB.Arith.DB 2 B (ylong T) :=
  ⟨2, by norm_num, fun _ hT => ylong_DB_two hT⟩
theorem large_conductor_band_V {θ' : ℝ} (hθ : 0 < θ') (hθ' : θ' < 1/2)
    (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g : ℕ) (V B D : ℝ) (p a : ℕ → ℝ),
      1 ≤ g → 0 ≤ B → 0 ≤ D → BHB.Arith.X0 θ' T ≤ BHB.Arith.A0 θ' T * V →
      BHB.Arith.DB s B p → BHB.Arith.DB s D a →
      BHB.Arith.SuppGt (V / g) p → BHB.Arith.SuppLe (BHB.Arith.A0 θ' T) p →
      BHB.Arith.LCB θ' H T g (BHB.Arith.dconv p a) (C * B * D * Real.log T ^ c) := by
  obtain ⟨C₁,T₁,c,hC₁,h₁⟩ := LCB_typeII hθ hθ' H hH s
  obtain ⟨C₂,T₂,hC₂,h₂⟩ := LCB_tail hθ hθ' H hH (s+s)
  refine ⟨C₁+C₂, max (max T₁ T₂) (Real.exp 1), c, by positivity, ?_⟩
  intro T hT g V B D p a hg hB hD hV hp ha hlow hupp
  have he : Real.exp 1 ≤ T := (le_max_right ..).trans hT
  have hT1 : 1 ≤ T := (by linarith [Real.add_one_le_exp (1:ℝ)] : 1 ≤ Real.exp 1).trans he
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hA : 0 ≤ A0 θ' T := by unfold A0; positivity
  have hA' : 0 < A0 θ' T := by unfold A0; positivity
  have hX : 0 < X0 θ' T := by unfold X0; positivity
  have hV0 : 0 ≤ V := by
    by_contra hneg
    nlinarith [mul_neg_of_pos_of_neg hA' (not_le.mp hneg)]
  have hdb := hp.dconv (ha.cut hD (A0 θ' T)) hB hD
  have hdb' := hp.dconv (ha.cutgt hD (A0 θ' T)) hB hD
  have hsup : SuppGt (X0 θ' T / g) (dconv p (cutgt (A0 θ' T) a)) := by
    apply T2.suppGt_mono (hlow.dconv (SuppGt_cutgt (A0 θ' T) a) (by positivity) hA)
    rw [div_mul_eq_mul_div, mul_comm V]
    exact div_le_div_of_nonneg_right hV hg0.le
  have hsmall := h₁ T ((le_max_left T₁ T₂).trans ((le_max_left ..).trans hT)) g B D p
    (cut (A0 θ' T) a) hg hB hD hp (ha.cut hD _) hupp (SuppLe_cut _ _)
  have htail := h₂ T ((le_max_right T₁ T₂).trans ((le_max_left ..).trans hT)) g (B*D)
    _ hg (mul_nonneg hB hD) hdb' hsup
  have hh := T2.LCB_add hH hT0 ⟨_,_,hdb⟩ ⟨_,_,hdb'⟩ hsmall htail
  rw [← dconv_add_right, cut_add_cutgt] at hh
  apply LCB.mono hh _ hT0
  have hc := one_le_pow₀ hL (n := c)
  have hpos : 0 ≤ C₂*(B*D) := by positivity
  have hbd := (div_le_self hpos hT1).trans (le_mul_of_one_le_right hpos hc)
  linarith only [hbd]
theorem lcu_long {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop,
      BHB.Arith.LCU θ H T (BHB.Arith.dconv (ylong T) BHB.MT.kap2) (C * Real.log T ^ c) := by
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨C, T₀, c, hC, hband⟩ := large_conductor_band_V hθ0 hθ1 H hH 2
  refine ⟨8 * C, c + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith)
  have hT1' : 1 < T := by
    rcases hT1.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_one] at hL; linarith
  intro g r Q hg hr hQ hcap
  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith) hgT
  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd (ylong T) g₁ (r * (g / g₁))) (rd BHB.MT.kap2 (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * 2 * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    have h2 := Nat.dvd_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (DB_rd_of_bdd (by norm_num) (ylong_zero T hTpos) (abs_ylong_le hT1') g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap2_DB h2 r) (by norm_num) (sq_nonneg _)⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ βc / g) (rd (ylong T) g₁ (r * (g / g₁))) := by
      apply T2.suppGt_mono (ylong_suppGt.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ T) (rd (ylong T) g₁ (r * (g / g₁))) := by
      apply suppLe_mono ((ylong_suppLe hT1).rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    exact hband T hT₀ g (T ^ βc) 2 _ _ _ hg (by norm_num) (sq_nonneg _) (X0_le_A0_mul hT1)
      (DB_rd_of_bdd (by norm_num) (ylong_zero T hTpos) (abs_ylong_le hT1') g₁ _)
      (HighPrime.reduced_kap2_DB h2 r) hlow hupp
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv (ylong T) BHB.MT.kap2) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv (ylong T) BHB.MT.kap2 hg r
  rw [hrd]
  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (8 * C * Real.log T ^ (c + 2)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 8 * C * Real.log T ^ (c + 2) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith) c
      calc K g₁ = 2 * C * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c := by
            simp only [K]; ring
        _ ≤ 2 * C * (4 * Real.log T ^ 2) * Real.log T ^ c := by gcongr
        _ = 8 * C * Real.log T ^ (c + 2) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 8 * C * Real.log T ^ (c + 2) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (8 * C * Real.log T ^ (c + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (8 * C * Real.log T ^ (c + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))
      ≤ (wt g r * (8 * C * Real.log T ^ (c + 2))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 8 * C * Real.log T ^ (c + 2) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by ring
end D9
end
end Src_D9_Long_LargeCond
section Src_D9_Long_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace D9
open LowBand BHB BHB.Red
namespace L3
theorem card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
end L3
theorem prime_weighted_dyad_masked (A : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      ∀ (a b : ℕ) (f : ℕ → ℝ) (Mf : ℝ), X ≤ a → a < b → (b : ℝ) ≤ 2 * X →
        (∀ n ∈ Finset.Ioc a b, |f n| ≤ Mf) →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm), f n • ReflectedSmall.primeTwist χ n‖ ≤
          (|f b| + |f (a+1)| + (∑ i ∈ Finset.Ioc a (b-1), |f (i+1) - f i|)) * (C * X / Real.log X ^ A)
            + Nat.log 2 Dm * Mf * Real.log (2 * X) := by
  obtain ⟨C, X₀, hC, hX₀, h⟩ := ReflectedSmall.prime_weighted_dyad A hA
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX q hq hqX χ hχ Dm hDm a b f Mf ha hab hb hf
  have hX₁ : 1 < X := by linarith
  have hfull := h X hX q hq hqX χ hχ a b f ha hab hb
  set I := Finset.Ioc a b
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf (a + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun n => Nat.Coprime n Dm)
    (fun n => f n • ReflectedSmall.primeTwist χ n)
  rw [eq_sub_of_add_eq hsplit]
  refine (norm_sub_le _ _).trans (add_le_add hfull ?_)
  have hterm (n : ℕ) (hn : n ∈ I.filter (fun n => ¬ Nat.Coprime n Dm)) :
      ‖f n • ReflectedSmall.primeTwist χ n‖ ≤
        if n ∈ Dm.primeFactors then Mf * Real.log (2 * X) else 0 := by
    obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hn
    have hnI' := Finset.mem_Ioc.mp hnI
    by_cases hp : n.Prime
    · have hmem : n ∈ Dm.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (Nat.Prime.dvd_iff_not_coprime hp).mpr hnc, by omega⟩
      rw [if_pos hmem]
      unfold ReflectedSmall.primeTwist
      rw [if_pos hp, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
      have hlogn : |Real.log n| ≤ Real.log (2 * X) := by
        rw [abs_of_nonneg (Real.log_nonneg hn1)]
        exact Real.log_le_log (by linarith) ((show (n : ℝ) ≤ b by exact_mod_cast hnI'.2).trans hb)
      have hχn := χ.norm_le_one (n : ZMod q)
      calc |f n| * (|Real.log n| * ‖χ (n : ZMod q)‖) ≤ Mf * (Real.log (2 * X) * 1) :=
            mul_le_mul (hf n hnI) (mul_le_mul hlogn hχn (norm_nonneg _) hlog2X)
              (by positivity) hMf
        _ = Mf * Real.log (2 * X) := by ring
    · unfold ReflectedSmall.primeTwist
      rw [if_neg hp, smul_zero, norm_zero]
      split_ifs <;> positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter (fun n => n ∈ Dm.primeFactors)).card
      ≤ Nat.log 2 Dm :=
    (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)).trans
      (L3.card_primeFactors_le_log Dm)
  have hcard' : (((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter
      (fun n => n ∈ Dm.primeFactors)).card : ℝ) ≤ Nat.log 2 Dm := by exact_mod_cast hcard
  calc _ ≤ (Nat.log 2 Dm : ℝ) * (Mf * Real.log (2 * X)) :=
        mul_le_mul_of_nonneg_right hcard' (mul_nonneg hMf hlog2X)
    _ = _ := by ring
namespace L3
open BHB.Arith ReflectedSmall
theorem fU_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |fU x| ≤ 1 := by
  unfold fU
  rw [abs_le]
  constructor <;> nlinarith
theorem fU_hasDerivAt (x : ℝ) : HasDerivAt fU (-(1/5) - 9 * x / 10) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have h := ((h1.div_const 5).const_sub 1).sub (h2.const_mul (9/20))
  have hf : fU = fun t => 1 - t/5 - 9/20 * t^2 := by funext t; unfold fU; ring
  rw [hf]
  exact h.congr_deriv (by ring)
theorem fU_deriv_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |-(1/5) - 9 * x / 10| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith
theorem variation_on_dyad {X U V : ℝ} {a b : ℕ} (hX : 0 < X) (ha : X ≤ a)
    (hab : a < b) (hb : (b:ℝ) ≤ 2*X) (f f' : ℝ → ℝ)
    (hf : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ U)
    (hd : ∀ y ∈ Set.Icc (a:ℝ) b, HasDerivAt f (f' y) y)
    (hV : 0 ≤ V) (hv : ∀ y ∈ Set.Icc (a:ℝ) b, |f' y| ≤ V/X) :
    |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 2*U+V := by
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hv₀ := div_nonneg hV hX.le
  have hsum : (∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ V := by
    have hstep (i : ℕ) (hi : i ∈ Finset.Ioc a (b-1)) : |f ((i:ℝ)+1)-f i| ≤ V/X := by
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hsub := Set.Icc_subset_Icc hlo hup
      have he := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(i:ℝ)) (b:=(i:ℝ)+1)
        (fun y hy => (hd y (hsub hy)).hasDerivWithinAt)
        (fun y hy => (Real.norm_eq_abs _).trans_le (hv y (hsub (Set.Ico_subset_Icc_self hy))))
        ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,mul_one] using he
    have hc : ((Finset.Ioc a (b-1)).card:ℝ) ≤ X := by
      rw [Nat.card_Ioc]
      have ha' : a ≤ b-1 := by omega
      rw [Nat.cast_sub ha']
      have hc' : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
      linarith
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc a (b-1), V/X := Finset.sum_le_sum hstep
      _ = ((Finset.Ioc a (b-1)).card:ℝ)*(V/X) := by simp
      _ ≤ X*(V/X) := mul_le_mul_of_nonneg_right hc hv₀
      _ = V := by field_simp
  linarith only [hsum,hf b ⟨by linarith,le_rfl⟩,hf ((a:ℝ)+1) ⟨by linarith,hab'⟩]
theorem taper_dyad (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
          C*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(5*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX₁' : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  have hLX := Real.log_pos hX₁'
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let f := fun y : ℝ => fU (Real.log y/D)*H (v*y)
  let f' := fun y : ℝ => ((-(1/5) - 9*(Real.log y/D)/10)*(y⁻¹/D))*H (v*y)+fU (Real.log y/D)*(H' (v*y)*v)
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |f y| ≤ U ∧ HasDerivAt f (f' y) y ∧ |f' y| ≤ (3*U)/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hlog := Real.log_nonneg (hX₁'.le.trans hxy)
    have hu : Real.log y/D ≤ 1 := (div_le_one hDpos).mpr ((Real.log_le_log hypos hy.2).trans htop)
    have hu₀ : 0 ≤ Real.log y/D := div_nonneg hlog hDpos.le
    have ht : |fU (Real.log y/D)| ≤ 1 := fU_abs_le hu₀ hu
    have ht' := fU_deriv_abs_le hu₀ hu
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₀ : |y⁻¹/D| ≤ 1/X := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hD).trans (by simpa only [one_div] using inv_anti₀ hXpos hxy)
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨(abs_mul ..).le.trans (by simpa using mul_le_mul ht hH₀ (abs_nonneg _) zero_le_one),?_,?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      have hlg : HasDerivAt (fun t : ℝ => Real.log t/D) (y⁻¹/D) y :=
        (Real.hasDerivAt_log hypos.ne').div_const D
      have taper := (fU_hasDerivAt (Real.log y/D)).comp y hlg
      exact taper.mul ((hd (v*y)).comp y inner)
    · dsimp [f']
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg hv]
      have he₁ := mul_le_mul (mul_le_mul ht' hd₀ (abs_nonneg _) (by norm_num)) hH₀ (abs_nonneg _)
        (by positivity)
      have hi := mul_le_mul ht ((mul_le_mul_of_nonneg_right hdH hv).trans hd₁) (by positivity) zero_le_one
      calc _ ≤ 2*(1/X)*U+1*(U/X) := add_le_add he₁ hi
        _ = (3*U)/X := by ring
  have hvsum := variation_on_dyad hXpos ha hab hb f f' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) (by positivity) (fun y hy => (hpair y hy).2.2)
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact (hpair n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩).1
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) U ha hab hb hMf
  push_cast at hm
  have hlog2 : Real.log (2*X) ≤ 2*Real.log X := by
    rw [← Real.log_rpow hXpos, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLX2 : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h1.le h1.le h0.le (by norm_num)
    linarith
  have hbig : 2*Real.log X^(P+3) ≤ X := by
    have h := he X hXX₁
    rw [Real.rpow_neg hXpos.le, Real.rpow_one, inv_mul_le_iff₀ hXpos, mul_one] at h
    calc 2*Real.log X^(P+3) ≤ Real.log X*Real.log X^(P+3) :=
          mul_le_mul_of_nonneg_right hLX2 (by positivity)
      _ = Real.log X^(P+4) := by ring
      _ ≤ X := h
  have hmask : (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) ≤ U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) = U*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ U*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) hU
  apply hm.trans
  calc
    _ ≤ (2*U+3*U)*(C*X/Real.log X^P)+U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hvsum (by positivity)) hmask
    _ = _ := by dsimp [U]; ring
theorem taper_series (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*(X/Real.log X^P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity)
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)
def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (fU (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n
theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm D S a c j = blk H χ g r Dm D S a b j + blk H χ g r Dm D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]
theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm D S a u) ∧ ‖∑' j, blk H χ g r Dm D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm D S b U) ∧
      ‖∑' j, blk H χ g r Dm D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm D S b x) ∧ ‖∑' j, blk H χ g r Dm D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk H χ g r Dm D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))
theorem natLog_le {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) ≤ T) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log T := by
  have hL := Real.log_nonneg hT
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; linarith
  have hv : (2:ℝ)^(Nat.log 2 n) ≤ T :=
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne').trans hn
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_pow] at hl
  have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
  linarith
theorem θ_le_one : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_pos : 0 < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem window (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ b₀ → (⌊T ^ θ⌋₊ : ℝ) ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊) ∧
        ‖∑' j, blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊ j‖ ≤ K * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series P hP H hH
  let κ : ℝ := 40000000
  have hκ : 1 ≤ κ := by norm_num [κ]
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (2*κ^2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40000000)).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro g r Dm q χ S b₀ hg hgT hDm hDmT hq hqL hχ hb₀ hUS hST
  let L := Real.log T
  let U := ⌊T ^ θ⌋₊
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 2*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^(1/40000000:ℝ) := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^(1/40000000:ℝ) := (le_max_right _ _).trans hx
  have hU : (U:ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hθT : T^θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le θ_le_one).trans_eq (Real.rpow_one T)
  have hUT := hU.trans hθT
  have hbs : T^(1/40000000:ℝ) ≤ (b₀:ℝ) := by
    have he : T^(1/40000000:ℝ)*T^(1/40000000:ℝ)=T^(1/20000000:ℝ) := by
      rw [← Real.rpow_add hT₀]; norm_num
    have hf := Nat.lt_floor_add_one (T^(1/20000000:ℝ))
    have hfb : (⌊T^(1/20000000:ℝ)⌋₊:ℝ) ≤ b₀ := by exact_mod_cast hb₀
    nlinarith only [he,h2T,hf,hfb,
      mul_nonneg (by linarith : 0 ≤ T^(1/40000000:ℝ)-1) (by linarith : 0 ≤ T^(1/40000000:ℝ)-2)]
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 2*L := natLog_le hT₁.le hDmT
  let E := K₀*S/L^(B+2)
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by
      have h1 : (1:ℝ) ≤ T^θ := Real.one_le_rpow hT₁.le θ_pos.le
      exact_mod_cast Nat.one_le_floor_iff _ |>.mpr h1
    linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm L S a u) ∧ ‖∑' j, blk H χ g r Dm L S a u j‖ ≤ E := by
    have hax : T^(1/40000000:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by dsimp [L,κ]; linarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by norm_num [κ])
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 2*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 2*L ≤ Real.log a^2 := by
        have : 2*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+8) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp
theorem cofactor {p m a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (h : p * m = a * b) :
    (p = a ∧ m = b) ∨ (p = b ∧ m = a) := by
  have hdvd : p ∣ a * b := ⟨m, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp h1
    subst e
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hp hb).mp h1
    subst e
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_comm _ _))⟩
theorem prime_of_mem_primeSet {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : p.Prime :=
  (Finset.mem_filter.mp hp).2
theorem ycoef_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) (hne : p ≠ ℓ) :
    p * ℓ ∈ pairSet T ∧ ycoef T (p * ℓ) = 2 * cU T p * cU T ℓ := by
  have pp := prime_of_mem_primeSet hp
  have pℓ := prime_of_mem_primeSet hℓ
  rcases lt_or_gt_of_ne hne with h | h
  · have hmem : p * ℓ ∈ pairSet T := mem_pairSet.mpr ⟨p, hp, ℓ, hℓ, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pp pℓ h
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
  · have e : p * ℓ = ℓ * p := mul_comm _ _
    have hmem : ℓ * p ∈ pairSet T := mem_pairSet.mpr ⟨ℓ, hℓ, p, hp, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pℓ pp h
    rw [e]
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
    ring
theorem mem_pairGt_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) :
    p * ℓ ∈ pairGt T ↔ p ≠ ℓ ∧ T ^ βc < ((p * ℓ : ℕ) : ℝ) := by
  unfold pairGt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hlt⟩
    refine ⟨?_, hlt⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    rcases cofactor (prime_of_mem_primeSet hp) (prime_of_mem_primeSet ha)
      (prime_of_mem_primeSet hb) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
  · rintro ⟨hne, hlt⟩
    exact ⟨(ycoef_mul hp hℓ hne).1, hlt⟩
theorem θ_le_βc : θ ≤ βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem rd_ylong_zero {T : ℝ} (hT : 1 ≤ T) {g d : ℕ} (hg0 : 0 < g) (hg : (g:ℝ) ≤ T ^ θ) (hdg : d ∣ g)
    (hd1 : d ≠ 1) (hdp : ¬ d.Prime) (R m : ℕ) : rd (ylong T) d R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    have hℓ := Nat.minFac_prime hd1
    obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
    have he' : d.minFac * (d' * m) = a * b := by rw [← mul_assoc, ← hd']; exact he
    have hprime : (d' * m).Prime := by
      rcases cofactor hℓ (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he' with
        ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact prime_of_mem_primeSet hb
      · rw [h2]; exact prime_of_mem_primeSet ha
    rcases Nat.prime_mul_iff.mp hprime with ⟨_, hm1⟩ | ⟨_, hd'1⟩
    · rw [hm1, mul_one] at hlt
      have hdle : (d:ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg0 hdg
      have hθβ : T ^ θ ≤ T ^ βc := Real.rpow_le_rpow_of_exponent_le hT θ_le_βc
      linarith
    · apply hdp
      rw [hd', hd'1, mul_one]
      exact hℓ
  · rfl
theorem rd_ylong_prime_supp {T : ℝ} {p : ℕ} (hp : p.Prime) (R m : ℕ) (hm : m ∉ primeSet θ T) :
    rd (ylong T) p R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, -, he⟩ := mem_pairSet.mp hmem
    rcases cofactor hp (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he with
      ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hm (h2 ▸ hb)
    · exact hm (h2 ▸ ha)
  · rfl
theorem rd_ylong_one_supp {T : ℝ} (Dm m : ℕ) (hm : m ∉ pairGt T) : rd (ylong T) 1 Dm m = 0 := by
  simp [rd, ylong, hm]
theorem sum_filter_primeTwist {T : ℝ} (lo Dm : ℕ) (w : ℕ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ∑ n ∈ (Finset.Ioc lo ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm), w n • primeTwist ψ n =
      ∑ n ∈ primeSet θ T, if lo < n ∧ Nat.Coprime n Dm then
        (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
  have h1 : ∀ n, w n • primeTwist ψ n =
      if n.Prime then (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
    intro n; unfold primeTwist; split_ifs <;> simp [Complex.real_smul]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, primeSet, Krange, Finset.mem_Icc, BHB.ymol]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h4.one_lt.le, h2⟩, h4⟩, h1, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h5, h3⟩
    exact ⟨⟨⟨h5, h2⟩, h3⟩, h4⟩
theorem prime_case_sum {T : ℝ} (hT : 1 < T) {p R Dm : ℕ} (hp : p ∈ primeSet θ T) (hRD : Dm = R * p)
    (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (S : ℝ) (j : ℕ) :
    ∑ m ∈ primeSet θ T, (rd (ylong T) p R m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ((2 * cU T p / Real.log T : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Ioc ⌊T ^ βc / p⌋₊ ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) • primeTwist ψ n := by
  have pp := prime_of_mem_primeSet hp
  have hconv := sum_filter_primeTwist (T := T) ⌊T ^ βc / p⌋₊ Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have pm := prime_of_mem_primeSet hm
  have hL : 0 < Real.log T := Real.log_pos hT
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hlo : ⌊T ^ βc / p⌋₊ < m ↔ T ^ βc < ((p * m : ℕ) : ℝ) := by
    rw [Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le), div_lt_iff₀ hp0,
      Nat.cast_mul, mul_comm (m:ℝ)]
  have hcop : Nat.Coprime m Dm ↔ Nat.Coprime m R ∧ p ≠ m := by
    rw [hRD, Nat.coprime_mul_iff_right, Nat.coprime_primes pm pp]
    exact ⟨fun h => ⟨h.1, Ne.symm h.2⟩, fun h => ⟨h.1, Ne.symm h.2⟩⟩
  have hG := mem_pairGt_mul hp hm
  unfold rd ylong
  by_cases hc : ⌊T ^ βc / p⌋₊ < m ∧ Nat.Coprime m Dm
  · rw [if_pos hc]
    have hc' := hcop.mp hc.2
    rw [if_pos hc'.1, if_pos (hG.mpr ⟨hc'.2, hlo.mp hc.1⟩), (ycoef_mul hp hm hc'.2).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * m = j / S * m := by ring
    rw [e]
    push_cast
    field_simp
  · rw [if_neg hc, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hc
      exact ⟨hlo.mpr (hG.mp h2).2, hcop.mpr ⟨h1, (hG.mp h2).1⟩⟩
    · simp
    · simp
theorem one_case_sum {T : ℝ} (hT : 1 < T) (Dm : ℕ) (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {S : ℝ} (hS : 0 < S) (j : ℕ) :
    ∑ m ∈ pairGt T, (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ p ∈ primeSet θ T, ((if Nat.Coprime p Dm then 2 * cU T p / Real.log T else 0 : ℝ) : ℂ) *
        ψ (p : ZMod q) *
        ∑ n ∈ (Finset.Ioc (max p ⌊T ^ βc / p⌋₊) ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) • primeTwist ψ n := by
  set G : ℕ → ℂ := fun m => (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)
    with hGdef
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ↑((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2)) := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hx'
    dsimp only at hx hx' he
    rcases cofactor (prime_of_mem_primeSet hx.1.1) (prime_of_mem_primeSet hx'.1.1)
      (prime_of_mem_primeSet hx'.1.2) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · omega
  have hLHS : ∑ m ∈ pairGt T, G m = ∑ p ∈ primeSet θ T, ∑ n ∈ primeSet θ T,
      if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0 := by
    unfold pairGt
    rw [Finset.sum_filter]
    unfold pairSet
    rw [Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro p hp
  have pp := prime_of_mem_primeSet hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hconv := sum_filter_primeTwist (T := T) (max p ⌊T ^ βc / p⌋₊) Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have pn := prime_of_mem_primeSet hn
  have hL : 0 < Real.log T := Real.log_pos hT
  have hlo : max p ⌊T ^ βc / p⌋₊ < n ↔ p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) := by
    rw [max_lt_iff, Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le),
      div_lt_iff₀ hp0, Nat.cast_mul, mul_comm (n:ℝ)]
  by_cases hc : p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) ∧ Nat.Coprime p Dm ∧ Nat.Coprime n Dm
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos ⟨hlo.mpr ⟨h1, h2⟩, h4⟩]
    simp only [hGdef]
    unfold rd ylong
    rw [one_mul, if_pos (Nat.coprime_mul_iff_left.mpr ⟨h3, h4⟩), if_pos ((mem_pairGt_mul hp hn).mpr ⟨h1.ne, h2⟩),
      (ycoef_mul hp hn h1.ne).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * ((p * n : ℕ) : ℝ) = j / (S / p) * n := by
      push_cast; field_simp
    rw [e, Nat.cast_mul, map_mul]
    push_cast
    field_simp
  · have hL0 : (if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · simp only [hGdef]
        unfold rd
        rw [if_neg]
        · simp
        · intro hcop
          rw [Nat.coprime_mul_iff_left] at hcop
          exact hc ⟨h1, h2, hcop.1, hcop.2⟩
      · rfl
      · rfl
    rw [hL0]
    split_ifs with h3 h4
    · exact absurd ⟨(hlo.mp h4.1).1, (hlo.mp h4.1).2, h3, h4.2⟩ hc
    · simp
    · simp
    · simp
theorem TW0_dconv_fin {H : ℝ → ℝ} (hH : Adm H) {s t : ℕ} {B B' : ℝ} {u κ : ℕ → ℝ} (hu : DB s B u)
    (hκ : DB t B' κ) {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) (F : Finset ℕ)
    (hF : ∀ m ∉ F, u m = 0) :
    TW0 H (dconv u κ) c ψ = ∑' j : ℕ, (κ j : ℂ) * ψ (j : ZMod q) *
      ∑ m ∈ F, (u m : ℂ) * ψ (m : ZMod q) * (H (c * j * m) : ℂ) := by
  rw [dconv_comm]
  obtain ⟨hs, he⟩ := TW0_dconv hH hκ hu hc ψ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (κ v.1 : ℂ) * (u v.2 : ℂ) * ψ (v.1 : ZMod q) * ψ (v.2 : ZMod q) *
    (H (c * v.1 * v.2) : ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul (ψ.norm_le_one (v.1 : ZMod q)) (ψ.norm_le_one (v.2 : ZMod q))
      (norm_nonneg _) zero_le_one
    calc _ = (|κ v.1| * |u v.2| * |H (c * v.1 * v.2)|) *
          (‖ψ (v.1 : ZMod q)‖ * ‖ψ (v.2 : ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v) = _
  rw [hf.tsum_prod]
  apply tsum_congr
  intro j
  rw [tsum_eq_sum (s := F) (fun m hm => by simp [f, hF m hm]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [f]
  ring
theorem mem_primeSet_le {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : 1 ≤ p ∧ (p : ℝ) ≤ T ^ θ := by
  have h := (Finset.mem_filter.mp hp).1
  simp only [Krange, Finset.mem_Icc, BHB.ymol] at h
  have hT : 0 < T ^ θ ∨ T ^ θ ≤ 0 := lt_or_ge 0 (T ^ θ)
  refine ⟨h.1, ?_⟩
  rcases hT with hT | hT
  · exact (Nat.le_floor_iff hT.le).mp h.2
  · have : ⌊T ^ θ⌋₊ = 0 := Nat.floor_of_nonpos hT
    omega
theorem cU_abs_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp1 : 1 ≤ p) (hpT : (p : ℝ) ≤ T) : |cU T p| ≤ 1 := by
  have hL := Real.log_pos hT
  have hx0 : 0 ≤ Real.log p / Real.log T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hL.le
  have hx1 : Real.log p / Real.log T ≤ 1 :=
    (div_le_one hL).mpr (Real.log_le_log (by exact_mod_cast hp1) hpT)
  simp only [cU, vcoef]
  rw [abs_mul, abs_of_nonneg hx0]
  exact (mul_le_mul hx1 (fU_abs_le hx0 hx1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
theorem sum_primeSet_inv_le {T : ℝ} (hT : 1 < T) :
    ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ 1 + Real.log T := by
  have h1 : ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, (1 : ℝ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  refine h1.trans ((sum_Icc_one_div_le_one_add_log _).trans ?_)
  have hT0 : 0 < T := by linarith
  have hθT : T ^ θ ≤ T := (Real.rpow_le_rpow_of_exponent_le hT.le θ_le_one).trans_eq (Real.rpow_one T)
  rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h0 | hpos
  · rw [h0]; simp; exact (Real.log_pos hT).le
  · have := Real.log_le_log (by exact_mod_cast hpos)
      ((Nat.floor_le (Real.rpow_nonneg hT0.le _)).trans hθT)
    linarith
theorem βc_eq : (1/20000000 : ℝ) + θ = βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem floor_le_lo {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) (hxT : x ≤ T ^ θ) :
    ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ ⌊T ^ βc / x⌋₊ := by
  apply Nat.floor_le_floor
  rw [le_div_iff₀ hx]
  calc T ^ (1/20000000 : ℝ) * x ≤ T ^ (1/20000000 : ℝ) * T ^ θ :=
        mul_le_mul_of_nonneg_left hxT (Real.rpow_nonneg hT.le _)
    _ = T ^ βc := by rw [← Real.rpow_add hT, βc_eq]
end L3
theorem scu_long {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      BHB.Arith.SCU θ H T A (BHB.Arith.dconv (ylong T) BHB.MT.kap2) (C / Real.log T ^ B) := by
  open BHB.Arith in
  obtain ⟨K, hK, hwin⟩ := L3.window A B hH
  obtain ⟨By, -, hyDB⟩ := ylong_DB
  refine ⟨16 * K, by positivity, ?_⟩
  have h2θ : (0:ℝ) < 1 - 2 * θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  filter_upwards [hwin, Filter.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop h2θ).eventually_ge_atTop (2 * π)] with T hW hT₁ hL1 hT2θ
  intro g r q ψ hg hr hq hqA hcap hψ
  have hT₀ : 0 < T := by linarith
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  rw [Real.rpow_natCast] at hqA
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  have hθT : T ^ θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le L3.θ_le_one).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hTS : T/(2*π) ≤ S :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)
  have h2θle : T^θ * T^θ ≤ T/(2*π) := by
    rw [← Real.rpow_add hT₀, le_div_iff₀ (by positivity)]
    have he : T^(θ+θ) * T^(1-2*θ) = T := by
      rw [← Real.rpow_add hT₀, show θ+θ+(1-2*θ) = 1 by ring, Real.rpow_one]
    calc T^(θ+θ) * (2*π) ≤ T^(θ+θ) * T^(1-2*θ) :=
          mul_le_mul_of_nonneg_left hT2θ (Real.rpow_nonneg hT₀.le _)
      _ = T := he
  have hU : (⌊T^θ⌋₊ : ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hpS (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ T^θ) : (⌊T^θ⌋₊:ℝ) * p ≤ S :=
    (mul_le_mul hU hp hp0 (Real.rpow_nonneg hT₀.le _)).trans (h2θle.trans hTS)
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv (ylong T) BHB.MT.kap2 hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (B : ℝ),
      DB s B (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    exact BHB.Arith.SC9.exists_DB_dconv (BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 _)
      ⟨2, _, HighPrime.reduced_kap2_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E₁ := 4 * K * S / L^(B+1) with hE₁
  set E₂ := 2 * K * S / L^(B+2) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hbound : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤
        (if d = 1 then E₁ else 0) + (if d.Prime then E₂ else 0) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    by_cases hd1' : d = 1
    ·
      subst hd1'
      rw [if_pos rfl, if_neg Nat.not_prime_one, add_zero, Nat.div_one]
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ (le_refl 1) (r*g)
      have hκ := HighPrime.reduced_kap2_DB hg r
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (pairGt T)
        (fun m hm => L3.rd_ylong_one_supp _ m hm)]
      let a : ℕ → ℂ := fun p =>
        ((if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ) : ℂ) * ψ (p : ZMod q)
      let lo : ℕ → ℕ := fun p => max p ⌊T ^ βc / p⌋₊
      have hwinp : ∀ p ∈ primeSet θ T,
          Summable (L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊) ∧
          ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤ K * (S/p) / L^(B+1) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        exact hW g r (r*g) q ψ (S/p) (lo p) hg hgT (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ
          (le_max_of_le_right (L3.floor_le_lo hT₀ hp0 hpθ))
          ((le_div_iff₀ hp0).mpr (hpS p hp0.le hpθ))
          ((div_le_self hS.le (by exact_mod_cast hp1)).trans hS₂)
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 g r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ pairGt T, (rd (ylong T) 1 (r*g) m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ p ∈ primeSet θ T, a p * L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.one_case_sum hT₁ (r*g) H ψ hS j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [a, lo, L3.blk]
        ring
      rw [tsum_congr hrw, Summable.tsum_finsetSum (fun p hp => (hwinp p hp).1.mul_left (a p))]
      simp_rw [tsum_mul_left]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ primeSet θ T,
          ‖a p * ∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤
            2 * K * S / L^(B+2) * (1 / p) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        have ha : ‖a p‖ ≤ 2 / L := by
          simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hψp := ψ.norm_le_one (p : ZMod q)
          have hα : |(if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ)| ≤ 2 / L := by
            split_ifs
            · rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
              exact div_le_div_of_nonneg_right (by
                linarith [L3.cU_abs_le hT₁ hp1 (hpθ.trans hθT)]) hL0.le
            · simp; positivity
          exact (mul_le_mul hα hψp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        rw [norm_mul]
        calc ‖a p‖ * ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖
            ≤ 2 / L * (K * (S/p) / L^(B+1)) :=
              mul_le_mul ha (hwinp p hp).2 (norm_nonneg _) (by positivity)
          _ = 2 * K * S / L^(B+2) * (1 / p) := by field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc 2 * K * S / L^(B+2) * ∑ p ∈ primeSet θ T, (1:ℝ) / p
          ≤ 2 * K * S / L^(B+2) * (2 * L) :=
            mul_le_mul_of_nonneg_left ((L3.sum_primeSet_inv_le hT₁).trans (by linarith))
              (by positivity)
        _ = E₁ := by rw [hE₁, pow_succ]; field_simp; ring
    by_cases hdp : d.Prime
    ·
      rw [if_neg hd1', if_pos hdp, zero_add]
      have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 (r*(g/d))
      have hκ := HighPrime.reduced_kap2_DB hgd r
      have hdθ : (d:ℝ) ≤ T ^ θ := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
      have hdS : d ∈ primeSet θ T := by
        refine Finset.mem_filter.mpr ⟨?_, hdp⟩
        simp only [Krange, Finset.mem_Icc, BHB.ymol]
        exact ⟨hd1, Nat.le_floor hdθ⟩
      have hRD : r * g = r * (g / d) * d := by rw [mul_assoc, Nat.div_mul_cancel hdg]
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (primeSet θ T)
        (fun m hm => L3.rd_ylong_prime_supp hdp _ m hm)]
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
      have hwd := hW (g/d) r (r*g) q ψ S ⌊T ^ βc / d⌋₊ hgd
        ((show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT)
        (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ (L3.floor_le_lo hT₀ hd0 hdθ)
        ((le_of_eq (mul_one _).symm).trans (hpS 1 zero_le_one (Real.one_le_rpow hT₁.le L3.θ_pos.le))) hS₂
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 (g/d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ primeSet θ T, (rd (ylong T) d (r*(g/d)) m : ℂ) * ψ (m : ZMod q) *
            (H (1 / S * j * m) : ℂ) =
          ((2 * cU T d / L : ℝ) : ℂ) * L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.prime_case_sum hT₁ hdS hRD H ψ S j]
        simp only [L3.blk]
        ring
      rw [tsum_congr hrw, tsum_mul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hβ : |2 * cU T d / L| ≤ 2 / L := by
        rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
        exact div_le_div_of_nonneg_right (by
          linarith [L3.cU_abs_le hT₁ hd1 (hdθ.trans hθT)]) hL0.le
      calc |2 * cU T d / L| * ‖∑' j, L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j‖
          ≤ 2 / L * (K * S / L^(B+1)) := mul_le_mul hβ hwd.2 (norm_nonneg _) (by positivity)
        _ = E₂ := by rw [hE₂]; field_simp; ring
    ·
      rw [if_neg hd1', if_neg hdp, add_zero]
      have hz : rd (ylong T) d (r*(g/d)) = fun _ => 0 :=
        funext (L3.rd_ylong_zero hT₁.le hg hgθ hdg hd1' hdp _)
      rw [hz]
      simp [TW0, dconv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr (by omega)),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((g.divisors.filter Nat.Prime).card : ℝ) ≤ 2 * L := by
    have h1 : (g.divisors.filter Nat.Prime).card ≤ g.primeFactors.card :=
      Finset.card_le_card (fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp2, Nat.dvd_of_mem_divisors hp1, by omega⟩)
    have h2 := L3.card_primeFactors_le_log g
    exact (show ((g.divisors.filter Nat.Prime).card : ℝ) ≤ Nat.log 2 g by
      exact_mod_cast h1.trans h2).trans (L3.natLog_le hT₁.le hgT)
  have hw : 1 ≤ BHB.Arith.wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg)))
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  calc E₁ + ((g.divisors.filter Nat.Prime).card : ℝ) * E₂ ≤ E₁ + 2 * L * E₂ := by gcongr
    _ = 8 * K * S / L^(B+1) := by rw [hE₁, hE₂]; field_simp; ring
    _ ≤ 8 * K * ((q:ℝ)*r*T) / L^B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L^B ≤ L^(B+1) := pow_le_pow_right₀ hL1 (Nat.le_succ B)
        have h2 : S * L^B ≤ ((q:ℝ)*r*T) * L^(B+1) := mul_le_mul hS₁ h1 (by positivity) (by positivity)
        nlinarith [h2, hK]
    _ ≤ _ := by
        rw [show 16 * K / L^B * BHB.Arith.wt g r * ((q:ℝ)*r*T) =
          (8 * K * ((q:ℝ)*r*T) / L^B) * (2 * BHB.Arith.wt g r) by ring]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
end D9
end
end Src_D9_Long_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
