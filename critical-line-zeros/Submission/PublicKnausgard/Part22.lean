/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part21
section Src_BHB_SW_Range
open Complex
noncomputable section
namespace BHB.SW
theorem ell_le_in_range {A B : ℝ} (hB : 0 < B) {x : ℝ} (hx : 16 ≤ x) {q : ℕ}
    [NeZero q] (hq : (q : ℝ) ≤ Real.log x ^ A) {t : ℝ} (ht : |t| ≤ Real.log x ^ B) :
    ell q t ≤ (A + B + 2) * Real.log (Real.log x) := by
  set L := Real.log x with hL
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL2 : 2 ≤ L := by
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hL0 : 0 < L := by linarith
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hbound : (q : ℝ) * (|t| + 2) ≤ L ^ (A + B + 2) := by
    have e : L ^ (A + B + 2) = L ^ A * (L ^ B * L ^ 2) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two]
      ring
    rw [e]
    have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have h5 : L ^ B * 4 ≤ L ^ B * L ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h1 : |t| + 2 ≤ L ^ B * L ^ 2 := by linarith
    have h0 : 0 ≤ |t| + 2 := by positivity
    exact mul_le_mul hq h1 h0 hLA.le
  unfold ell
  calc Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (L ^ (A + B + 2)) :=
        Real.log_le_log (by positivity) hbound
    _ = (A + B + 2) * Real.log L := Real.log_rpow hL0 _
open Asymptotics in
theorem eventually_range_ineq (D θ : ℝ) (hθ : 0 < θ) (k : ℕ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → D * Real.log (Real.log x) ^ k ≤ Real.log x ^ θ := by
  have hD : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  have ho : (fun x : ℝ => Real.log (Real.log x) ^ (k : ℝ)) =o[Filter.atTop]
      fun x : ℝ => Real.log x ^ θ :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hθ).comp_tendsto Real.tendsto_log_atTop
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (ho.bound hD)
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hP : 0 < Real.log x ^ θ := Real.rpow_pos_of_pos hL θ
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP] at hb
  calc D * Real.log (Real.log x) ^ k ≤ |D * Real.log (Real.log x) ^ k| := le_abs_self _
    _ = |D| * |Real.log (Real.log x) ^ k| := abs_mul _ _
    _ ≤ |D| * (1 / (|D| + 1) * Real.log x ^ θ) := by gcongr
    _ = |D| / (|D| + 1) * Real.log x ^ θ := by ring
    _ ≤ 1 * Real.log x ^ θ := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = Real.log x ^ θ := one_mul _
theorem logDeriv_bound_in_range (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ,
        1 - Real.log x ^ (-(1 / 2 : ℝ)) ≤ s.re → s.re ≤ 2 → |s.im| ≤ Real.log x ^ B →
          χ.LFunction s ≠ 0 ∧
            ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log x ^ (1 / 2 : ℝ) := by
  obtain ⟨cS, hcS, hsiegel⟩ := siegel (1 / (8 * A)) (by positivity)
  obtain ⟨c, C, hc, hc1, hC, hR3⟩ := logDeriv_LFunction_bound
  have hm0 : 0 < min 1 cS := lt_min one_pos hcS
  have hm1 : min 1 cS ≤ 1 := min_le_left _ _
  have hmS : min 1 cS ≤ cS := min_le_right _ _
  generalize min 1 cS = m at hm0 hm1 hmS
  have hAB : 0 < A + B + 2 := by linarith
  obtain ⟨x₁, hx₁, h1⟩ :=
    eventually_range_ineq ((A + B + 2) ^ 12 / (c * m)) (3 / 8) (by norm_num) 12
  obtain ⟨x₂, hx₂, h2⟩ :=
    eventually_range_ineq (C * (A + B + 2) ^ 12 / m) (3 / 8) (by norm_num) 12
  refine ⟨max x₁ x₂, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ s hs hs2 hst
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have h1' := h1 x hxx₁
  have h2' := h2 x hxx₂
  have hℓle := ell_le_in_range (A := A) hB hx16 hq hst
  have hℓ1 : 1 < ell q s.im := one_lt_ell hχ s.im
  have hR : ∀ η : ℝ, 0 < η → η ≤ 1 → (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) →
      1 - c * η / ell q s.im ^ 12 ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧
          ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * ell q s.im ^ 12 / η :=
    fun η h0 h1 hr => hR3 q χ hχ η h0 h1 hr s
  have hL2 : 2 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  generalize Real.log x = L at *
  generalize ell q s.im = ℓ at *
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hpow12 : ℓ ^ 12 ≤ ((A + B + 2) * Real.log L) ^ 12 := pow_le_pow_left₀ hℓ0.le hℓle 12
  rw [mul_pow] at hpow12
  have hP8 : 0 < L ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hP8le : L ^ (-(1 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hP38 : 0 < L ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hP18 : 0 < L ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hPm12 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have e12 : L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ) = L ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e12' : L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e8 : L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hη0 : 0 < m * L ^ (-(1 / 8 : ℝ)) := by positivity
  have hη1 : m * L ^ (-(1 / 8 : ℝ)) ≤ 1 := by
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ 1 * 1 := mul_le_mul hm1 hP8le hP8.le zero_le_one
      _ = 1 := one_mul 1
  have hreal : χ ^ 2 = 1 → m * L ^ (-(1 / 8 : ℝ)) ≤ ‖χ.LFunction 1‖ := by
    intro hsq
    have hS := hsiegel q χ hχ hsq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hε : 0 < 1 / (8 * A) := by positivity
    have hle : L ^ (-(1 / 8 : ℝ)) ≤ (q : ℝ) ^ (-(1 / (8 * A))) := by
      calc L ^ (-(1 / 8 : ℝ)) = (L ^ A) ^ (-(1 / (8 * A))) := by
            rw [← Real.rpow_mul hL0.le]
            congr 1
            field_simp
        _ ≤ (q : ℝ) ^ (-(1 / (8 * A))) := Real.rpow_le_rpow_of_nonpos hq0 hq (by linarith)
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ cS * (q : ℝ) ^ (-(1 / (8 * A))) :=
          mul_le_mul hmS hle hP8.le hcS.le
      _ ≤ ‖χ.LFunction 1‖ := hS
  have hcm : 0 < c * m := by positivity
  have h1'' : (A + B + 2) ^ 12 * Real.log L ^ 12 ≤ c * m * L ^ (3 / 8 : ℝ) := by
    calc (A + B + 2) ^ 12 * Real.log L ^ 12
        = c * m * ((A + B + 2) ^ 12 / (c * m) * Real.log L ^ 12) := by field_simp
      _ ≤ c * m * L ^ (3 / 8 : ℝ) := by gcongr
  have h2'' : C * ((A + B + 2) ^ 12 * Real.log L ^ 12) ≤ m * L ^ (3 / 8 : ℝ) := by
    calc C * ((A + B + 2) ^ 12 * Real.log L ^ 12)
        = m * (C * (A + B + 2) ^ 12 / m * Real.log L ^ 12) := by field_simp
      _ ≤ m * L ^ (3 / 8 : ℝ) := by gcongr
  have hregion : 1 - c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 ≤ s.re := by
    have hkey : L ^ (-(1 / 2 : ℝ)) ≤ c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 := by
      rw [le_div_iff₀ (by positivity)]
      calc L ^ (-(1 / 2 : ℝ)) * ℓ ^ 12
          ≤ L ^ (-(1 / 2 : ℝ)) * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
        _ ≤ L ^ (-(1 / 2 : ℝ)) * (c * m * L ^ (3 / 8 : ℝ)) := by gcongr
        _ = c * m * (L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ)) := by ring
        _ = c * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12]; ring
    linarith
  obtain ⟨hne, hbd⟩ := hR (m * L ^ (-(1 / 8 : ℝ))) hη0 hη1 hreal hregion hs2
  refine ⟨hne, le_trans hbd ?_⟩
  rw [div_le_iff₀ hη0]
  calc C * ℓ ^ 12 ≤ C * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
    _ ≤ m * L ^ (3 / 8 : ℝ) := h2''
    _ = m * L ^ (3 / 8 : ℝ) * (L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ)) := by rw [e8, mul_one]
    _ = L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by ring
    _ = L ^ (1 / 2 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12']
theorem eventually_contour_ineq (K : ℝ) (hK : 0 < K) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    Real.log x ^ (1 / 2 : ℝ) * x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) ≤ Real.log x ^ (-K) := by
  have _ := hK
  have ht : Filter.Tendsto (fun u : ℝ => u ^ (2 * K + 1) * Real.exp (-1 * u)) Filter.atTop
      (nhds 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * K + 1) 1 one_pos
  have hu : Filter.Tendsto (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hev := (ht.comp hu).eventually (eventually_le_nhds (zero_lt_one' ℝ))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Function.comp_apply] at hb
  have e1 : x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) = Real.exp (-1 * Real.log x ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    have h : Real.log x * Real.log x ^ (-(1 / 2 : ℝ)) = Real.log x ^ (1 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hL]
      norm_num
    linarith
  generalize Real.log x = L at *
  have e2 : (L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) = L ^ (K + 1 / 2) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  have e3 : L ^ (1 / 2 : ℝ) = L ^ (-K) * L ^ (K + 1 / 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hP : 0 ≤ L ^ (-K) := (Real.rpow_pos_of_pos hL _).le
  rw [e1]
  calc L ^ (1 / 2 : ℝ) * Real.exp (-1 * L ^ (1 / 2 : ℝ))
      = L ^ (-K) * ((L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) * Real.exp (-1 * L ^ (1 / 2 : ℝ))) := by
        rw [e2]
        nth_rewrite 1 [e3]
        ring
    _ ≤ L ^ (-K) * 1 := mul_le_mul_of_nonneg_left hb hP
    _ = L ^ (-K) := mul_one _
theorem norm_psi1_le (A K : ℝ) (hA : 0 < A) (hK : 0 < K) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * x ^ 2 / Real.log x ^ K := by
  obtain ⟨x₁, hx₁, hreg⟩ := logDeriv_bound_in_range A (K + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hcont⟩ := eventually_contour_ineq K hK
  obtain ⟨C, hC, hK4⟩ := norm_psi1_le_of_logDeriv_bound
  refine ⟨3 * C, max (max x₁ x₂) (Real.exp 4), by positivity,
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 4 ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hL4 : 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hxe
    rwa [Real.log_exp] at this
  have hreg' := hreg x hxx₁ q hq χ hχ
  have hcont' := hcont x hxx₂
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hW : L ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    calc L ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hL4 (by norm_num)
      _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num), h4]; norm_num
  have hT : 1 ≤ L ^ (K + 1) := Real.one_le_rpow hL1 (by linarith)
  have hM : 0 ≤ L ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hL0 _).le
  have h := hK4 q χ hχ x (L ^ (-(1 / 2 : ℝ))) (L ^ (K + 1)) (L ^ (1 / 2 : ℝ)) (by linarith) hW0
    hW hT hM hreg'
  have hLK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
  have t1 : L / L ^ (K + 1) = L ^ (-K) := by
    rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
    field_simp
  have t2 : L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2 ≤ L ^ (-K) := by
    rw [← Real.rpow_natCast (L ^ (K + 1)) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_sub hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hx2 : 0 ≤ C * x ^ 2 := by positivity
  calc ‖psi1 χ x‖ ≤ C * x ^ 2 * (L / L ^ (K + 1) + L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2
        + L ^ (1 / 2 : ℝ) * x ^ (-(L ^ (-(1 / 2 : ℝ))))) := h
    _ ≤ C * x ^ 2 * (L ^ (-K) + L ^ (-K) + L ^ (-K)) := by
        rw [t1]
        gcongr
    _ = 3 * C * x ^ 2 / L ^ K := by
        rw [Real.rpow_neg hL0.le]
        field_simp
        ring
end BHB.SW
end
end Src_BHB_SW_Range
section Src_BHB_SW_Main
open Complex
open ArithmeticFunction (vonMangoldt)
noncomputable section
namespace BHB.SW
theorem psi_mul_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    psi χ x * h = psi1 χ (x + h) - psi1 χ x
      - ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) := by
  unfold psi psi1
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have e1 : ∀ M : ℕ, Finset.Icc 1 M = Finset.Ioc 0 M := fun M => by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e1, e1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have h1 : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n)
        + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) * h := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [h1]
  ring
theorem norm_short_sum_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 ≤ h) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ h * (h + 1) * Real.log (x + h) := by
  have hxh : 0 ≤ x + h := by linarith
  have hlog : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ ≤ Real.log (x + h) * h := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : x < n := Nat.lt_of_floor_lt hn.1
    have hn2 : (n : ℝ) ≤ x + h := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hxh)
    have hnpos : (0 : ℝ) < n := by linarith
    have hΛ : ‖(vonMangoldt n : ℂ)‖ ≤ Real.log (x + h) := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hn2)
    have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
    have hd : ‖(((x + h : ℝ) : ℂ) - n)‖ ≤ h := by
      have : (((x + h : ℝ) : ℂ) - n) = ((x + h - n : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
        = ‖(vonMangoldt n : ℂ)‖ * ‖χ n‖ * ‖(((x + h : ℝ) : ℂ) - n)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Real.log (x + h) * 1 * h := by gcongr
      _ = Real.log (x + h) * h := by ring
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc]
    have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le hxh
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
          ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Real.log (x + h) * h := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card * (Real.log (x + h) * h) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (Real.log (x + h) * h) := by gcongr
    _ = h * (h + 1) * Real.log (x + h) := by ring
theorem norm_psi_le_of_psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 < h) :
    ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := by
  have h1 := psi_mul_eq χ x hh.le
  have h2 := norm_short_sum_le χ hx hh.le
  set S : ℂ := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
    (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) with hS
  have h3 : ‖psi χ x‖ * h = ‖psi χ x * h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have h4 : ‖psi χ x‖ * h ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) := by
    rw [h3, h1]
    calc ‖psi1 χ (x + h) - psi1 χ x - S‖ ≤ ‖psi1 χ (x + h) - psi1 χ x‖ + ‖S‖ := norm_sub_le _ _
      _ ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) :=
        add_le_add (norm_sub_le _ _) h2
  rw [show (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h)
      = (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h)) / h by
    field_simp]
  rw [le_div_iff₀ hh]
  exact h4
theorem norm_psi_le_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖psi χ x‖ ≤ (Real.log 4 + 4) * x := by
  unfold psi
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ ≤ ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi x := (Chebyshev.psi_eq_sum_Icc x).symm
    _ ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx
theorem eventually_log_rpow_le (a : ℝ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → 2 * Real.log x ^ a ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := ⌈a⌉₊)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  have hle : Real.log x ^ a ≤ Real.log x ^ (⌈a⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil a)
  simp only [id, Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hb
  linarith
theorem siegelWalfisz_large (A : ℝ) (hA : 0 < A) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi χ x‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, x₁, hC, hx₁, hpsi1⟩ := norm_psi1_le A (2 * A + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hbig⟩ := eventually_log_rpow_le (A + 1)
  refine ⟨5 * C + 3, max x₁ x₂, by positivity, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hbig' := hbig x hxx₂
  have e1 := hpsi1 x hxx₁ q hq χ hχ
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL0 _
  have hLA1' : 1 ≤ L ^ (A + 1) := Real.one_le_rpow hL1 (by linarith)
  have hsplit : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hsplit2 : L ^ (2 * A + 1) = L ^ A * (L ^ A * L) := by
    rw [show (2 * A + 1) = A + (A + 1) by ring, Real.rpow_add hL0, hsplit]
  set h : ℝ := x / L ^ (A + 1) with hh
  have hh0 : 0 < h := by positivity
  have hhx : h ≤ x := by
    rw [hh]
    exact div_le_self hx0.le hLA1'
  have hlogmono : L ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
  have hq' : (q : ℝ) ≤ Real.log (x + h) ^ A :=
    le_trans hq (Real.rpow_le_rpow hL0.le hlogmono hA.le)
  have e2 := hpsi1 (x + h) (by linarith) q hq' χ hχ
  have hK : 0 < L ^ (2 * A + 1) := Real.rpow_pos_of_pos hL0 _
  have hKmono : L ^ (2 * A + 1) ≤ Real.log (x + h) ^ (2 * A + 1) :=
    Real.rpow_le_rpow hL0.le hlogmono (by linarith)
  have e2' : ‖psi1 χ (x + h)‖ ≤ 4 * C * x ^ 2 / L ^ (2 * A + 1) := by
    calc ‖psi1 χ (x + h)‖ ≤ C * (x + h) ^ 2 / Real.log (x + h) ^ (2 * A + 1) := e2
      _ ≤ C * (2 * x) ^ 2 / L ^ (2 * A + 1) := by
          gcongr
          linarith
      _ = 4 * C * x ^ 2 / L ^ (2 * A + 1) := by ring
  have e3 := norm_psi_le_of_psi1 χ (by linarith : (1 : ℝ) ≤ x) hh0
  have hlog2x : Real.log (x + h) ≤ 2 * L := by
    calc Real.log (x + h) ≤ Real.log (x * x) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * L := by
          rw [Real.log_mul hx0.ne' hx0.ne']
          ring
  have key1 : (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h ≤ 5 * C * x / L ^ A := by
    calc (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h
        ≤ (4 * C * x ^ 2 / L ^ (2 * A + 1) + C * x ^ 2 / L ^ (2 * A + 1)) / h := by
          gcongr
      _ = 5 * C * x / L ^ A := by
          rw [hh, hsplit2, hsplit]
          field_simp
          ring
  have key2 : (h + 1) * Real.log (x + h) ≤ 3 * x / L ^ A := by
    have hhL : h * L = x / L ^ A := by
      rw [hh, hsplit]
      field_simp
    have h2L : 2 * L ≤ x / L ^ A := by
      rw [le_div_iff₀ hLA]
      calc 2 * L * L ^ A = 2 * L ^ (A + 1) := by rw [hsplit]; ring
        _ ≤ x := hbig'
    calc (h + 1) * Real.log (x + h) ≤ (h + 1) * (2 * L) := by gcongr
      _ = 2 * (h * L) + 2 * L := by ring
      _ = 2 * (x / L ^ A) + 2 * L := by rw [hhL]
      _ ≤ 2 * (x / L ^ A) + x / L ^ A := by linarith
      _ = 3 * x / L ^ A := by ring
  calc ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := e3
    _ ≤ 5 * C * x / L ^ A + 3 * x / L ^ A := add_le_add key1 key2
    _ = (5 * C + 3) * x / L ^ A := by ring
end BHB.SW
theorem BHB.siegelWalfisz (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, x₀, hC₁, hx₀, hlarge⟩ := BHB.SW.siegelWalfisz_large A hA
  have hlogx₀ : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have hC₂ : 0 < (Real.log 4 + 4) * Real.log x₀ ^ A := by
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have := Real.rpow_pos_of_pos hlogx₀ A
    positivity
  refine ⟨max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A), lt_max_of_lt_left hC₁, ?_⟩
  intro x hx q hq hqx χ hχ
  have : NeZero q := ⟨hq.ne'⟩
  change ‖BHB.SW.psi χ x‖ ≤ _
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlogx A
  rcases le_or_gt x₀ x with h | h
  · calc ‖BHB.SW.psi χ x‖ ≤ C₁ * x / Real.log x ^ A := hlarge x h q hqx χ hχ
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_left _ _
  · have h1 := BHB.SW.norm_psi_le_trivial χ hx0.le
    have h2 : Real.log x ^ A ≤ Real.log x₀ ^ A :=
      Real.rpow_le_rpow hlogx.le (Real.log_le_log hx0 h.le) hA.le
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    calc ‖BHB.SW.psi χ x‖ ≤ (Real.log 4 + 4) * x := h1
      _ = (Real.log 4 + 4) * x * Real.log x ^ A / Real.log x ^ A := by
        field_simp
      _ ≤ (Real.log 4 + 4) * x * Real.log x₀ ^ A / Real.log x ^ A := by
        gcongr
      _ = (Real.log 4 + 4) * Real.log x₀ ^ A * x / Real.log x ^ A := by ring
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_right _ _
end
end Src_BHB_SW_Main
section Src_BHB_Arith_Basic
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
def eps (θ : ℝ) : ℝ := (1 - 2 * θ) / 40
def A0 (θ T : ℝ) : ℝ := T ^ (1 - 3 * eps θ)
def zcut (θ T : ℝ) : ℝ := T ^ (1 - θ - 8 * eps θ)
def c0 (θ T : ℝ) : ℝ := T ^ (θ + 5 * eps θ)
def X0 (θ T : ℝ) : ℝ := T ^ (1 + θ + 2 * eps θ)
def Wsc (θ T : ℝ) : ℝ := T ^ ((1 - θ) / 2 - eps θ)
def X1 (θ T : ℝ) : ℝ := T ^ (1 - 2 * eps θ)
def delta (n : ℕ) : ℝ := if n = 1 then 1 else 0
def lg (i n : ℕ) : ℝ := if n = 0 then 0 else Real.log n ^ i
def vm (i n : ℕ) : ℝ := Λ n * Real.log n ^ i
def cut (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ X then a n else 0
def cutgt (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if X < (n : ℝ) then a n else 0
def dconv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2
def convL : List (ℕ → ℝ) → ℕ → ℝ
  | [] => delta
  | f :: l => dconv f (convL l)
def rd (a : ℕ → ℝ) (g r : ℕ) (m : ℕ) : ℝ := if Nat.Coprime m r then a (g * m) else 0
def sml (i g D : ℕ) (x : ℕ) : ℝ :=
  if x ≠ 0 ∧ Nat.Coprime x D then Real.log ((g : ℝ) * x) ^ i else 0
def smoothConv (is : List ℕ) : ℕ → ℝ := convL (is.map lg)
def seqA (F : ℕ → ℝ) (is : List ℕ) (i : ℕ) : ℕ → ℝ := dconv (dconv F (smoothConv is)) (vm i)
def bT (θ T : ℝ) (k : ℕ) : ℝ := if k ∈ Krange θ T then bcoef θ T k else 0
def bTlog (θ T : ℝ) (k : ℕ) : ℝ := bT θ T k * Real.log k
def dtau : ℕ → ℕ → ℝ
  | 0, n => if n = 1 then 1 else 0
  | s + 1, n => ∑ d ∈ n.divisors, dtau s d
def DB (s : ℕ) (B : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n
def SuppLe (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, X < (n : ℝ) → a n = 0
def SuppGt (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0
def IsRough (θ T B : ℝ) (f : ℕ → ℝ) : Prop := DB 2 B f ∧ SuppLe (zcut θ T) f
def IsSmooth (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ i g D : ℕ, i ≤ 2 ∧ 1 ≤ g ∧ 1 ≤ D ∧ f = sml i g D ∧ (1 + Real.log g) ^ 2 * dtau 2 D ≤ B
def wt (g r : ℕ) : ℝ := dtau 2 g ^ 16 * dtau 2 r ^ 8
structure Adm (H : ℝ → ℝ) : Prop where
  zero : H 0 = 0
  decay : ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H x| ≤ C / (1 + x) ^ K
  deriv : ∃ H' : ℝ → ℝ, (∀ x, HasDerivAt H (H' x) x) ∧ Continuous H' ∧
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C / (1 + x) ^ K
  mellin0 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    (H x : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)
  mellin2 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    ((x ^ 2 * H x : ℝ) : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)
def hside (h : ℝ → ℝ) (s : ℤ) (x : ℝ) : ℝ := h ((s : ℝ) * x)
def TW0 (H : ℝ → ℝ) (b : ℕ → ℝ) (c : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑' m : ℕ, (b m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ)
open scoped Classical in
def P0 (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc Q (2 * Q), ((q : ℝ) / (Nat.totient q : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖
def LCB (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ r Q : ℕ, 1 ≤ r → 1 ≤ Q → ((g₀ * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H b r T Q ≤ K * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))
def SCB (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ r → 2 ≤ q → (q : ℝ) ≤ Real.log T ^ A →
    ((g₀ * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ K * (q * r * T)
def LCU (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ g r Q : ℕ, 1 ≤ g → 1 ≤ r → 1 ≤ Q → ((g * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H (rd a g r) r T Q
      ≤ K * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))
def SCU (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (g r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ g → 1 ≤ r → 2 ≤ q →
    (q : ℝ) ≤ Real.log T ^ A → ((g * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖ ≤ K * wt g r * (q * r * T)
def cdev (k : ℕ) (s : ℤ) (u : ℕ) : ℂ := e ((s : ℝ) * u / k) - ((rmean k u : ℝ) : ℂ)
def Dev (h : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : ℤ) : ℂ :=
  ∑' u : ℕ, (a u : ℂ) * (cdev k s u * (h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))
def DevSum (h : ℝ → ℝ) (θ T : ℝ) (a : ℕ → ℝ) (s : ℤ) : ℝ :=
  ∑ k ∈ Krange θ T, (1 / (k : ℝ)) * ‖Dev h T a k s‖
end BHB.Arith
end
end Src_BHB_Arith_Basic
section Src_BHB_Arith_Divisor
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem dtau_zero_right (s : ℕ) : dtau s 0 = 0 := by
  cases s with
  | zero => simp [dtau]
  | succ s => simp [dtau]
theorem dtau_nonneg (s n : ℕ) : 0 ≤ dtau s n := by
  induction s generalizing n with
  | zero => unfold dtau; split_ifs <;> norm_num
  | succ s ih => unfold dtau; exact Finset.sum_nonneg fun d _ => ih d
theorem dtau_one_right (s : ℕ) : dtau s 1 = 1 := by
  induction s with
  | zero => simp [dtau]
  | succ s ih => simp [dtau, ih]
theorem dtau_succ (s n : ℕ) : dtau (s + 1) n = ∑ d ∈ n.divisors, dtau s d := by
  rw [dtau]
theorem dtau_zero_left (n : ℕ) : dtau 0 n = if n = 1 then 1 else 0 := by
  rw [dtau]
theorem dtau_eq_zeta_pow (s n : ℕ) :
    dtau s n
      = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) ^ s) n := by
  induction s generalizing n with
  | zero => rw [dtau_zero_left, pow_zero, ArithmeticFunction.one_apply]
  | succ s ih =>
    rw [dtau_succ, pow_succ, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d _ => ih d
theorem dtau_one {n : ℕ} (hn : n ≠ 0) : dtau 1 n = 1 := by
  rw [dtau_succ]
  simp only [dtau_zero_left]
  rw [Finset.sum_ite_eq' n.divisors 1 (fun _ => (1 : ℝ))]
  simp [hn]
theorem dtau_two (n : ℕ) : dtau 2 n = n.divisors.card := by
  rw [dtau_succ,
    Finset.sum_congr rfl fun d hd => dtau_one (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  simp
theorem dtau_le_succ (s n : ℕ) : dtau s n ≤ dtau (s + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dtau_zero_right, dtau_zero_right]
  · rw [dtau_succ]
    exact Finset.single_le_sum (f := fun d => dtau s d) (fun d _ => dtau_nonneg s d)
      (Nat.mem_divisors_self n hn.ne')
theorem dtau_mono {s t : ℕ} (h : s ≤ t) (n : ℕ) : dtau s n ≤ dtau t n := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (dtau_le_succ t n)
theorem one_le_dtau {s : ℕ} (hs : 1 ≤ s) {n : ℕ} (hn : n ≠ 0) : 1 ≤ dtau s n := by
  rw [← dtau_one hn]
  exact dtau_mono hs n
theorem dtau_add (s t n : ℕ) :
    dtau (s + t) n = ∑ d ∈ n.divisorsAntidiagonal, dtau s d.1 * dtau t d.2 := by
  rw [dtau_eq_zeta_pow, pow_add, ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [dtau_eq_zeta_pow, dtau_eq_zeta_pow]
theorem dtau_mul_le (s a b : ℕ) : dtau s (a * b) ≤ dtau s a * dtau s b := by
  induction s generalizing a b with
  | zero =>
    simp only [dtau_zero_left]
    by_cases ha : a = 1
    · subst ha; simp
    · have : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, this]
  | succ s ih =>
    rw [dtau_succ, dtau_succ, dtau_succ, Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine (Finset.sum_image_le_of_nonneg fun u _ => dtau_nonneg s u).trans ?_
    exact Finset.sum_le_sum fun p _ => ih p.1 p.2
theorem dtau_dvd_le {s : ℕ} (hs : 1 ≤ s) {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) :
    dtau s d ≤ dtau s n := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [dtau_succ, dtau_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn h)
    fun i _ _ => dtau_nonneg s i
theorem dtau_mul_dtau_le (s t n : ℕ) : dtau s n * dtau t n ≤ dtau (s * t) n := by
  induction t generalizing n with
  | zero =>
    rw [Nat.mul_zero, dtau_zero_left]
    split_ifs with h
    · subst h; rw [dtau_one_right, mul_one]
    · rw [mul_zero]
  | succ t ih =>
    rw [Nat.mul_succ, dtau_add (s * t) s, dtau_succ t n,
      ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau t i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    calc dtau s n * dtau t p.1 ≤ (dtau s p.1 * dtau s p.2) * dtau t p.1 := by
          rw [← hpn]
          exact mul_le_mul_of_nonneg_right (dtau_mul_le s p.1 p.2) (dtau_nonneg t p.1)
      _ = (dtau s p.1 * dtau t p.1) * dtau s p.2 := by ring
      _ ≤ dtau (s * t) p.1 * dtau s p.2 :=
          mul_le_mul_of_nonneg_right (ih p.1) (dtau_nonneg s p.2)
theorem dtau_succ_le_pow (s n : ℕ) : dtau (s + 1) n ≤ dtau 2 n ^ s := by
  induction s generalizing n with
  | zero =>
    rw [pow_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact zero_le_one
    · rw [dtau_one hn.ne']
  | succ s ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact pow_nonneg (dtau_nonneg 2 0) _
    · rw [dtau_succ]
      calc ∑ d ∈ n.divisors, dtau (s + 1) d ≤ ∑ _d ∈ n.divisors, dtau 2 n ^ s := by
            refine Finset.sum_le_sum fun d hd => (ih d).trans ?_
            exact pow_le_pow_left₀ (dtau_nonneg 2 d)
              (dtau_dvd_le (by norm_num) (Nat.dvd_of_mem_divisors hd) hn.ne') s
        _ = dtau 2 n ^ (s + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two, pow_succ, mul_comm]
theorem dtau_pow_le (s e : ℕ) {n : ℕ} (hn : n ≠ 0) : dtau s n ^ e ≤ dtau (s ^ e) n := by
  induction e with
  | zero => rw [pow_zero, pow_zero, dtau_one hn]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (dtau_nonneg s n)).trans (dtau_mul_dtau_le (s ^ e) s n)
theorem sum_Icc_sum_antidiag_le (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ d e, 0 ≤ F d e) :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2
      ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F d e := by
  have h : ∀ (n : ℕ) (p : ℕ × ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.divisorsAntidiagonal ↔
      n ∈ ({p.1 * p.2} : Finset ℕ) ∧
        p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 * p.2 ≤ N := by
    intro n p
    simp only [Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      subst h3
      have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
      have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
      exact ⟨rfl, ⟨⟨hp1, (Nat.le_mul_of_pos_right _ hp2).trans h2⟩,
        ⟨hp2, (Nat.le_mul_of_pos_left _ hp1).trans h2⟩⟩, h2⟩
    · rintro ⟨rfl, ⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩
      exact ⟨⟨Nat.mul_pos h1 h2, h3⟩, rfl, (Nat.mul_pos h1 h2).ne'⟩
  rw [Finset.sum_comm' h]
  simp only [Finset.sum_singleton]
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hF p.1 p.2
theorem sum_Icc_one_div_le_one_add_log (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h
theorem one_add_log_natCast_nonneg (n : ℕ) : 0 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith
theorem one_le_one_add_log_natCast (n : ℕ) : 1 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith
theorem sum_dtau_div_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n / n ≤ (1 + Real.log N) ^ s := by
  induction s with
  | zero =>
    rw [pow_zero]
    calc ∑ n ∈ Finset.Icc 1 N, dtau 0 n / n
        ≤ ∑ n ∈ Finset.Icc 1 N, if n = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [dtau_zero_left]
          split_ifs with h
          · subst h; simp
          · simp
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℝ))]
          split_ifs <;> norm_num
  | succ s ih =>
    calc ∑ n ∈ Finset.Icc 1 N, dtau (s + 1) n / n
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            (dtau s p.1 / p.1) * (1 / p.2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dtau_succ, ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau s i), Finset.sum_div]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          rw [← hpn, Nat.cast_mul, div_mul_div_comm, mul_one]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, (dtau s d / d) * (1 / e) :=
          sum_Icc_sum_antidiag_le N (fun d e => (dtau s d / d) * (1 / e)) fun d e =>
            mul_nonneg (div_nonneg (dtau_nonneg s d) (Nat.cast_nonneg d))
              (div_nonneg zero_le_one (Nat.cast_nonneg e))
      _ = (∑ d ∈ Finset.Icc 1 N, dtau s d / d) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e := by
          rw [Finset.sum_mul_sum]
      _ ≤ (1 + Real.log N) ^ s * (1 + Real.log N) :=
          mul_le_mul ih (sum_Icc_one_div_le_one_add_log N)
            (Finset.sum_nonneg fun e _ => div_nonneg zero_le_one (Nat.cast_nonneg e))
            (pow_nonneg (one_add_log_natCast_nonneg N) s)
      _ = (1 + Real.log N) ^ (s + 1) := (pow_succ _ _).symm
theorem sum_dtau_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ N * (1 + Real.log N) ^ s := by
  calc ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ ∑ n ∈ Finset.Icc 1 N, N * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast h2
        rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
        exact mul_le_mul_of_nonneg_right hnN (dtau_nonneg s n)
    _ = N * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ N * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (Nat.cast_nonneg N)
theorem sum_dtau_pow_div_le (s e N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ^ e / n ≤ (1 + Real.log N) ^ (s ^ e) := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_dtau_div_le (s ^ e) N)
  have h1 := (Finset.mem_Icc.mp hn).1
  exact div_le_div_of_nonneg_right (dtau_pow_le s e (by omega)) (Nat.cast_nonneg n)
theorem div_totient_le {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) / (Nat.totient r : ℝ) ≤ dtau 2 r := by
  have hφ : 0 < Nat.totient r := Nat.totient_pos.mpr hr
  have h : r ≤ r.divisors.card * Nat.totient r := by
    calc r = ∑ d ∈ r.divisors, Nat.totient d := (Nat.sum_totient r).symm
      _ ≤ ∑ _d ∈ r.divisors, Nat.totient r :=
          Finset.sum_le_sum fun d hd =>
            Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = r.divisors.card * Nat.totient r := by rw [Finset.sum_const, smul_eq_mul]
  rw [dtau_two, div_le_iff₀ (by exact_mod_cast hφ)]
  exact_mod_cast h
theorem DB.zero {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : a 0 = 0 := by
  have h0 := h 0
  rw [dtau_zero_right, mul_zero] at h0
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
theorem DB.nonneg {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : 0 ≤ B := by
  have h1 := h 1
  rw [dtau_one_right, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one, mul_one] at h1
  exact (abs_nonneg _).trans h1
theorem DB.abs_le_of_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {n N : ℕ}
    (hnN : n ≤ N) : |a n| ≤ B * (1 + Real.log N) ^ s * dtau s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.zero, abs_zero, dtau_zero_right, mul_zero]
  · refine (h n).trans ?_
    have hl : 1 + Real.log n ≤ 1 + Real.log N := by
      have := Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n)
        (by exact_mod_cast hnN : (n : ℝ) ≤ N)
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add_log_natCast_nonneg n) hl s) hB)
      (dtau_nonneg s n)
theorem DB.mono {s t : ℕ} {B B' : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hst : s ≤ t) (hB : B ≤ B')
    (hB0 : 0 ≤ B) : DB t B' a := by
  intro n
  have h0 := one_add_log_natCast_nonneg n
  have h1 := one_le_one_add_log_natCast n
  calc |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n := h n
    _ ≤ B' * (1 + Real.log n) ^ t * dtau t n :=
        mul_le_mul (mul_le_mul hB (pow_le_pow_right₀ h1 hst) (pow_nonneg h0 s) (hB0.trans hB))
          (dtau_mono hst n) (dtau_nonneg s n) (mul_nonneg (hB0.trans hB) (pow_nonneg h0 t))
theorem DB.add {s : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB s B' b) :
    DB s (B + B') (fun n => a n + b n) := by
  intro n
  have := abs_add_le (a n) (b n)
  have h1 := ha n
  have h2 := hb n
  have e : (B + B') * (1 + Real.log n) ^ s * dtau s n
      = B * (1 + Real.log n) ^ s * dtau s n + B' * (1 + Real.log n) ^ s * dtau s n := by ring
  rw [e]
  linarith
theorem DB.smul {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (c : ℝ) :
    DB s (|c| * B) (fun n => c * a n) := by
  intro n
  rw [abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using ha n) (abs_nonneg c)
theorem DB.cut {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cut X a) := by
  intro n
  unfold BHB.Arith.cut
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1
theorem DB.cutgt {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cutgt X a) := by
  intro n
  unfold BHB.Arith.cutgt
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1
theorem DB.dconv {s t : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB t B' b)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') : DB (s + t) (B * B') (dconv a b) := by
  intro n
  unfold BHB.Arith.dconv
  have hL := one_add_log_natCast_nonneg n
  calc |∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |a p.1 * b p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
          (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpn, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hpn ▸ hn0))
        have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hpn ▸ hn0))
        have h1 : p.1 ≤ n := hpn ▸ Nat.le_mul_of_pos_right _ hp2
        have h2 : p.2 ≤ n := hpn ▸ Nat.le_mul_of_pos_left _ hp1
        rw [abs_mul]
        calc |a p.1| * |b p.2|
            ≤ (B * (1 + Real.log n) ^ s * dtau s p.1)
                * (B' * (1 + Real.log n) ^ t * dtau t p.2) :=
              mul_le_mul (ha.abs_le_of_le hB h1) (hb.abs_le_of_le hB' h2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hB (pow_nonneg hL s)) (dtau_nonneg s p.1))
          _ = (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
              rw [pow_add]; ring
    _ = B * B' * (1 + Real.log n) ^ (s + t) * dtau (s + t) n := by
        rw [← Finset.mul_sum, dtau_add]
theorem DB.rd {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {g : ℕ} (hg : 1 ≤ g)
    (r : ℕ) : DB s (B * ((1 + Real.log g) ^ s * dtau s g)) (rd a g r) := by
  intro m
  unfold BHB.Arith.rd
  have hg0 := Real.log_natCast_nonneg g
  have hm0 := Real.log_natCast_nonneg m
  have hRHS : 0 ≤ B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (mul_nonneg (pow_nonneg (one_add_log_natCast_nonneg g) s)
      (dtau_nonneg s g))) (pow_nonneg (one_add_log_natCast_nonneg m) s)) (dtau_nonneg s m)
  split_ifs with hc
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.mul_zero, h.zero, abs_zero]; exact hRHS
    · have hlog : Real.log ((g * m : ℕ) : ℝ) = Real.log g + Real.log m := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : g ≠ 0))
          (by exact_mod_cast hm.ne')]
      have h1 : 1 + Real.log ((g * m : ℕ) : ℝ) ≤ (1 + Real.log g) * (1 + Real.log m) := by
        rw [hlog]; nlinarith [mul_nonneg hg0 hm0]
      calc |a (g * m)| ≤ B * (1 + Real.log ((g * m : ℕ) : ℝ)) ^ s * dtau s (g * m) := h _
        _ ≤ B * ((1 + Real.log g) * (1 + Real.log m)) ^ s * (dtau s g * dtau s m) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (one_add_log_natCast_nonneg _) h1 s) hB)
              (dtau_mul_le s g m) (dtau_nonneg _ _)
              (mul_nonneg hB (pow_nonneg (mul_nonneg (one_add_log_natCast_nonneg g)
                (one_add_log_natCast_nonneg m)) s))
        _ = B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m := by
            rw [mul_pow]; ring
  · rw [abs_zero]; exact hRHS
theorem DB_lg {i : ℕ} (hi : i ≤ 2) : DB 2 1 (lg i) := by
  intro n
  unfold lg
  split_ifs with h
  · subst h; simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) h
    rw [abs_of_nonneg (pow_nonneg h0 i), one_mul]
    calc Real.log n ^ i ≤ (1 + Real.log n) ^ i := pow_le_pow_left₀ h0 (by linarith) i
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) hi
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1
theorem DB_vm {i : ℕ} (hi : i ≤ 1) : DB 2 1 (vm i) := by
  intro n
  unfold vm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    rw [abs_of_nonneg (mul_nonneg hΛ0 (pow_nonneg h0 i)), one_mul]
    calc Λ n * Real.log n ^ i ≤ (1 + Real.log n) * (1 + Real.log n) ^ i :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ h0 (by linarith) i) (pow_nonneg h0 i)
            (by linarith)
      _ = (1 + Real.log n) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1
theorem DB_sml {i g : ℕ} (hi : i ≤ 2) (hg : 1 ≤ g) (D : ℕ) :
    DB 2 ((1 + Real.log g) ^ 2) (sml i g D) := by
  intro x
  unfold sml
  have hg0 := Real.log_natCast_nonneg g
  have hx0 := Real.log_natCast_nonneg x
  split_ifs with h
  · obtain ⟨hx, -⟩ := h
    have hlog : Real.log ((g : ℝ) * x) = Real.log g + Real.log x :=
      Real.log_mul (by exact_mod_cast (by omega : g ≠ 0)) (by exact_mod_cast hx)
    have hb0 : 0 ≤ Real.log ((g : ℝ) * x) := by rw [hlog]; linarith
    have hb1 : Real.log ((g : ℝ) * x) ≤ (1 + Real.log g) * (1 + Real.log x) := by
      rw [hlog]; nlinarith [mul_nonneg hg0 hx0]
    have hone : 1 ≤ (1 + Real.log g) * (1 + Real.log x) := by nlinarith [mul_nonneg hg0 hx0]
    have h1 : 1 ≤ dtau 2 x := one_le_dtau (by norm_num) hx
    rw [abs_of_nonneg (pow_nonneg hb0 i)]
    calc Real.log ((g : ℝ) * x) ^ i ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ i :=
          pow_le_pow_left₀ hb0 hb1 i
      _ ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ 2 := pow_le_pow_right₀ hone hi
      _ = (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 * dtau 2 x :=
          le_mul_of_one_le_right (by positivity) h1
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (dtau_nonneg 2 x)
theorem DB_zero_delta : DB 0 1 delta := by
  intro n
  unfold delta
  rw [dtau_zero_left]
  split_ifs <;> simp
theorem DB_convL {B : ℝ} (hB : 1 ≤ B) (l : List (ℕ → ℝ)) (h : ∀ f ∈ l, DB 2 B f) :
    DB (2 * l.length) (B ^ l.length) (convL l) := by
  induction l with
  | nil => simpa [convL] using DB_zero_delta
  | cons f l ih =>
    have h1 := DB.dconv (h f List.mem_cons_self)
      (ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) (by linarith)
      (pow_nonneg (by linarith) _)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, pow_succ']
    exact h1
theorem DB.sum_abs_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| ≤ B * N * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n|
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * dtau s n :=
        Finset.sum_le_sum fun n hn => h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (N * (1 + Real.log N) ^ s) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * N * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring
theorem DB.sum_abs_div_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| / n ≤ B * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n| / n
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2)
          (Nat.cast_nonneg n)
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring
theorem DB.sum_sq_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n ^ 2 ≤ B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, a n ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 := h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
        calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
          _ ≤ (B * (1 + Real.log N) ^ s * dtau s n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * (dtau s n * dtau s n) := by
              rw [two_mul, pow_add]; ring
          _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n :=
              mul_le_mul_of_nonneg_left (dtau_mul_dtau_le s s n)
                (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * ∑ n ∈ Finset.Icc 1 N, dtau (s * s) n := by
        rw [Finset.mul_sum]
    _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * (N * (1 + Real.log N) ^ (s * s)) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le (s * s) N)
          (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
        rw [pow_add (1 + Real.log N) (2 * s) (s * s)]; ring
theorem decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (n J : ℕ) (hn : (n : ℝ) ≤ 2 ^ J * X) :
    1 / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) else 0 := by
  have hnX : 0 ≤ (n : ℝ) / X := div_nonneg (Nat.cast_nonneg n) hX.le
  induction J with
  | zero =>
    rw [Finset.sum_range_one, if_pos hn, Nat.zero_mul, pow_zero, div_one]
    have h1 : 1 ≤ (1 + (n : ℝ) / X) ^ K := one_le_pow₀ (by linarith)
    calc 1 / (1 + (n : ℝ) / X) ^ K ≤ 1 := by
          rw [div_le_one (by positivity)]; exact h1
      _ ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (n : ℝ) ≤ 2 ^ J * X
    · refine (ih h).trans (le_add_of_nonneg_right ?_)
      rw [if_pos hn]
      positivity
    · rw [not_le] at h
      rw [if_pos hn]
      refine le_trans ?_ (le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
      have h2 : (2 : ℝ) ^ J ≤ 1 + n / X := by
        have : (2 : ℝ) ^ J < n / X := by rw [lt_div_iff₀ hX]; exact h
        linarith
      have e : (2 : ℝ) ^ K / 2 ^ ((J + 1) * K) = 1 / (2 ^ J) ^ K := by
        rw [Nat.succ_mul, pow_add, ← pow_mul]
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 K)
theorem sum_decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hf0 : f 0 = 0) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
  calc ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ n ∈ Finset.range M, ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnJ : (n : ℝ) ≤ 2 ^ J * X :=
          le_trans (by exact_mod_cast (Finset.mem_range.mp hn).le) hJ
        have h1 := mul_le_mul_of_nonneg_left (decay_le_dyadic K hX n J hnJ) (hf n)
        rw [Finset.mul_sum, mul_one_div] at h1
        refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        split_ifs
        · ring
        · ring
    _ = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.range M,
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc : (0 : ℝ) ≤ 2 ^ K / 2 ^ (j * K) := by positivity
        rw [Finset.mul_sum, ← Finset.sum_filter,
          ← Finset.sum_erase _ (a := 0) (by rw [hf0, mul_zero])]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => mul_nonneg hc (hf n)
        obtain ⟨hn0, hn1⟩ := Finset.mem_erase.mp hn
        have hn2 := (Finset.mem_filter.mp hn1).2
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, Nat.le_floor hn2⟩
theorem log_floor_two_pow_mul_le {X : ℝ} (hX : 0 < X) (j : ℕ) :
    Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ j + |Real.log X| := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases Nat.eq_zero_or_pos ⌊(2 : ℝ) ^ j * X⌋₊ with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact add_nonneg hj (abs_nonneg _)
  · have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
    have h1 : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
    have h2 : Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ Real.log (2 ^ j * X) :=
      Real.log_le_log (by exact_mod_cast h) h1
    have h3 : Real.log ((2 : ℝ) ^ j * X) = j * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by positivity) hX.ne', Real.log_pow]
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h5 : (j : ℝ) * Real.log 2 ≤ j := by nlinarith
    have h6 := le_abs_self (Real.log X)
    linarith
theorem DB.sum_range_decay_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (K : ℕ)
    {X : ℝ} (hX : 0 < X) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, |a n| / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K / 2 ^ (j * K) *
          (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s)) := by
  refine (sum_decay_le_dyadic K hX (fun n => |a n|) (fun n => abs_nonneg _)
    (by simp [h.zero]) M J hJ).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
  have hN : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
  have hlog := log_floor_two_pow_mul_le hX j
  have hL0 := one_add_log_natCast_nonneg ⌊(2 : ℝ) ^ j * X⌋₊
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog' : 1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ (1 + (j : ℝ)) * (1 + |Real.log X|) := by
    nlinarith [mul_nonneg hj (abs_nonneg (Real.log X))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, |a n|
      ≤ B * (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) * (1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ)) ^ (2 * s) :=
        h.sum_abs_le hB _
    _ ≤ B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN hB) (pow_le_pow_left₀ hL0 hlog' _)
          (pow_nonneg hL0 _) (mul_nonneg hB hpos.le)
theorem DB.summable_decay {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => |a n| / (1 + c * n) ^ 2 := by
  have hB : 0 ≤ B := h.nonneg
  have hX : 0 < 1 / c := by positivity
  have hS : Summable fun j : ℕ => (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * s) (r := 1 / 2)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num)
    have h2 := ((summable_nat_add_iff 1).mpr h1).mul_left 2
    refine h2.congr fun j => ?_
    rw [pow_succ]
    push_cast
    ring
  have e : (fun n : ℕ => |a n| / (1 + c * n) ^ 2)
      = fun n : ℕ => |a n| / (1 + (n : ℝ) / (1 / c)) ^ 2 := by
    funext n
    rw [div_div_eq_mul_div, div_one, mul_comm (n : ℝ) c]
  rw [e]
  refine summable_of_sum_range_le
    (c := 4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s)
      * ∑' j : ℕ, (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j)
    (fun n => by positivity) fun M => ?_
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((M : ℝ) / (1 / c)) one_lt_two
  have hJ' : (M : ℝ) ≤ 2 ^ J * (1 / c) := by
    rw [div_lt_iff₀ hX] at hJ
    exact hJ.le
  refine (h.sum_range_decay_le hB 2 hX M J hJ').trans ?_
  calc ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ 2 / 2 ^ (j * 2) *
        (B * (2 ^ j * (1 / c)) * ((1 + (j : ℝ)) * (1 + |Real.log (1 / c)|)) ^ (2 * s))
      = (4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s))
          * ∑ j ∈ Finset.range (J + 1), (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, pow_mul, one_div, one_div, inv_pow]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (hS.sum_le_tsum _ fun j _ => by positivity) (by positivity)
theorem DB.tsum_decay_le (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB s B a →
    ∀ X : ℝ, 1 ≤ X → ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * s + 2)
      ≤ C * B * X * (1 + Real.log X) ^ (2 * s) := by
  refine ⟨2 ^ (2 * s + 3), by positivity, fun B a hB h X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
  have hJ : (M : ℝ) ≤ 2 ^ M * X := by
    have h1 : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h2 : (0 : ℝ) ≤ 2 ^ M := by positivity
    nlinarith
  refine (h.sum_range_decay_le hB (2 * s + 2) hX0 M M hJ).trans ?_
  rw [abs_of_nonneg hlogX]
  have hLX : 0 ≤ 1 + Real.log X := by linarith
  calc ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
        (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
      ≤ ∑ j ∈ Finset.range (M + 1),
          (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : 1 + (j : ℝ) ≤ 2 ^ j := by
          have := Nat.lt_two_pow_self (n := j)
          exact_mod_cast (by omega : 1 + j ≤ 2 ^ j)
        have hj0 : (0 : ℝ) ≤ 1 + (j : ℝ) := by positivity
        have hpow : ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s)
            ≤ ((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj0 hj _) (pow_nonneg hLX _)
        have e : (2 : ℝ) ^ (j * (2 * s + 2)) = ((2 : ℝ) ^ j) ^ (2 * s) * 2 ^ j * 2 ^ j := by
          have e' : j * (2 * s + 2) = j * (2 * s) + j + j := by ring
          rw [e', pow_add, pow_add, pow_mul]
        calc (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
            ≤ (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * (((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB (by positivity))) (by positivity)
          _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
              rw [e, one_div, inv_pow]
              field_simp
    _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s))
          * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 ^ (2 * s + 3) * B * X * (1 + Real.log X) ^ (2 * s) := by ring
end BHB.Arith
end
end Src_BHB_Arith_Divisor
section Src_BHB_Arith_Weight
open MeasureTheory Complex
open scoped BigOperators Real FourierTransform SchwartzMap
noncomputable section
namespace BHB.Arith
namespace WeightAux
theorem abs_sign_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (x : ℝ) : |(s : ℝ) * x| = |x| := by
  rcases hs with rfl | rfl
  · simp
  · simp
theorem schwartz_decay (F : 𝓢(ℝ, ℂ)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖F x‖ ≤ C / (1 + |x|) ^ K := by
  refine ⟨2 ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((K, 0) : ℕ × ℕ))
    (k := K) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h
theorem schwartz_re_hasDerivAt (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (F x).re) ((SchwartzMap.derivCLM ℝ ℂ F) x).re x := by
  have h1 : HasDerivAt (⇑F) (deriv (⇑F) x) x := F.differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
theorem weight_eq_re (w : Weight) : ∃ H : 𝓢(ℝ, ℂ), w.h = fun x : ℝ => (H x).re := by
  obtain ⟨H, hH⟩ := w.exists_schwartz
  refine ⟨H, funext fun x => ?_⟩
  rw [hH, Complex.ofReal_re]
theorem weight_contDiff (w : Weight) (n : ℕ) : ContDiff ℝ n w.h := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  rw [hH]
  exact Complex.reCLM.contDiff.comp (H.smooth n)
end WeightAux
open WeightAux
theorem hside_decay (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |hside w.h s x| ≤ C / (1 + x) ^ K := by
  intro K
  obtain ⟨C, hC⟩ := w.h_decay K
  refine ⟨C, fun x hx => ?_⟩
  have h := hC ((s : ℝ) * x)
  rw [abs_sign_mul hs, abs_of_nonneg hx] at h
  exact h
theorem weight_hasDerivAt (w : Weight) :
    ∃ h' : ℝ → ℝ, (∀ x, HasDerivAt w.h (h' x) x) ∧ Continuous h' ∧
      ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, |h' x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1
  refine ⟨fun x => (H1 x).re, fun x => ?_, ?_, fun K => ?_⟩
  · rw [hH]
    exact schwartz_re_hasDerivAt H x
  · exact Complex.continuous_re.comp H1.continuous
  · obtain ⟨C, -, hC⟩ := schwartz_decay H1 K
    exact ⟨C, fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩
theorem weight_hasDerivAt_two (w : Weight) :
    ∃ h' h'' : ℝ → ℝ, (∀ x, HasDerivAt w.h (h' x) x) ∧ (∀ x, HasDerivAt h' (h'' x) x) ∧
      Continuous h'' ∧ ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, |h' x| + |h'' x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1
  set H2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H1 with hH2
  refine ⟨fun x => (H1 x).re, fun x => (H2 x).re, fun x => ?_, fun x => ?_, ?_, fun K => ?_⟩
  · rw [hH]
    exact schwartz_re_hasDerivAt H x
  · exact schwartz_re_hasDerivAt H1 x
  · exact Complex.continuous_re.comp H2.continuous
  · obtain ⟨C1, -, hC1⟩ := schwartz_decay H1 K
    obtain ⟨C2, -, hC2⟩ := schwartz_decay H2 K
    refine ⟨C1 + C2, fun x => ?_⟩
    rw [add_div]
    exact add_le_add ((Complex.abs_re_le_norm _).trans (hC1 x))
      ((Complex.abs_re_le_norm _).trans (hC2 x))
namespace WeightAux
theorem fourier_continuous_of_integrable {g : ℝ → ℂ} (h0 : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h0
theorem norm_fourier_le_integral_norm (g : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 g ξ‖ ≤ ∫ v, ‖g v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
theorem fourier_integrable_of_contDiff_two {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (h0 : Integrable g)
    (h1 : Integrable (deriv g)) (h2 : Integrable (deriv (deriv g))) : Integrable (𝓕 g) := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (deriv g) := by
    have h : ContDiff ℝ (1 + 1) g := by
      norm_num
      exact hg
    exact h.deriv'
  have hd1 : Differentiable ℝ (deriv g) := hg1.differentiable (by norm_num)
  have e1 := Real.fourier_deriv h0 hd h1
  have e2 := Real.fourier_deriv h1 hd1 h2
  set A : ℝ := ∫ v, ‖g v‖ with hA
  set B : ℝ := ∫ v, ‖deriv (deriv g) v‖ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ (A + B) * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have b1 : ‖𝓕 g ξ‖ ≤ A := norm_fourier_le_integral_norm g ξ
    have b2 : ‖𝓕 (deriv (deriv g)) ξ‖ ≤ B := norm_fourier_le_integral_norm _ ξ
    have e3 : 𝓕 (deriv (deriv g)) ξ = (2 * π * I * ξ) • ((2 * π * I * ξ) • 𝓕 g ξ) := by
      rw [e2, e1]
    rw [e3, norm_smul, norm_smul] at b2
    have n1 : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [n1] at b2
    have h4 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hx : ξ ^ 2 * ‖𝓕 g ξ‖ ≤ B := by
      have h5 : 2 * π * |ξ| * (2 * π * |ξ| * ‖𝓕 g ξ‖) = (2 * π) ^ 2 * (ξ ^ 2 * ‖𝓕 g ξ‖) := by
        rw [← sq_abs ξ]
        ring
      rw [h5] at b2
      exact (le_mul_of_one_le_left (by positivity) h4).trans b2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul (A + B))
    (fourier_continuous_of_integrable h0).aestronglyMeasurable (Filter.Eventually.of_forall hbound)
end WeightAux
theorem fourier_rep {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (h0 : Integrable g)
    (h1 : Integrable (deriv g)) (h2 : Integrable (deriv (deriv g))) :
    ∃ G : ℝ → ℂ, Integrable G ∧ ∀ v : ℝ, g v = ∫ t : ℝ, G t * Complex.exp (I * t * v) := by
  have hF : Integrable (𝓕 g) := fourier_integrable_of_contDiff_two hg h0 h1 h2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun t => (1 / (2 * π) : ℂ) * 𝓕 g (t / (2 * π)), ?_, fun v => ?_⟩
  · exact (hF.comp_div hpi.ne').const_mul _
  · have h3 := h0.fourierInv_fourier_eq hF (hg.continuous.continuousAt (x := v))
    rw [← h3, Real.fourierInv_eq']
    have h4 := MeasureTheory.Measure.integral_comp_div
      (fun ξ : ℝ => Complex.exp ((↑(2 * π * inner ℝ ξ v) * Complex.I)) • 𝓕 g ξ) (2 * π)
    rw [abs_of_pos hpi] at h4
    have h5 : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * inner ℝ ξ v) * Complex.I)) • 𝓕 g ξ)
        = (1 / (2 * π) : ℂ) * ∫ t : ℝ, Complex.exp ((↑(2 * π * inner ℝ (t / (2 * π)) v) * Complex.I))
          • 𝓕 g (t / (2 * π)) := by
      rw [h4, Complex.real_smul, ← mul_assoc]
      have h7 : (1 / (2 * π) : ℂ) * ((2 * π : ℝ) : ℂ) = 1 := by
        have : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
        push_cast
        field_simp
      rw [h7, one_mul]
    rw [h5, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [smul_eq_mul, Real.inner_apply]
    have h6 : (↑(2 * π * (t / (2 * π) * v)) : ℂ) * Complex.I = I * t * v := by
      push_cast
      field_simp
    rw [h6]
    ring
namespace WeightAux
def expAtom (s : ℝ) (m : ℕ) (φ : ℝ → ℝ) (v : ℝ) : ℝ := Real.exp v ^ m * φ (s * Real.exp v)
theorem expAtom_hasDerivAt (s : ℝ) (m : ℕ) {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (v : ℝ) :
    HasDerivAt (expAtom s m φ) (m * expAtom s m φ v + s * expAtom s (m + 1) φ' v) v := by
  have h1 : HasDerivAt (fun v => Real.exp v ^ m) (m * Real.exp v ^ m) v := by
    have h : HasDerivAt (fun v => Real.exp v ^ m) (m * Real.exp v ^ (m - 1) * Real.exp v) v :=
      (Real.hasDerivAt_exp v).pow m
    have hv : (m : ℝ) * Real.exp v ^ m = m * Real.exp v ^ (m - 1) * Real.exp v := by
      cases m with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel]
        ring
    rw [hv]
    exact h
  have h2 : HasDerivAt (fun v => φ (s * Real.exp v)) (φ' (s * Real.exp v) * (s * Real.exp v)) v :=
    (hφ _).comp v ((Real.hasDerivAt_exp v).const_mul s)
  have h3 : HasDerivAt (expAtom s m φ) (m * Real.exp v ^ m * φ (s * Real.exp v)
      + Real.exp v ^ m * (φ' (s * Real.exp v) * (s * Real.exp v))) v := h1.mul h2
  have hv : (m : ℝ) * expAtom s m φ v + s * expAtom s (m + 1) φ' v
      = m * Real.exp v ^ m * φ (s * Real.exp v)
        + Real.exp v ^ m * (φ' (s * Real.exp v) * (s * Real.exp v)) := by
    unfold expAtom
    ring
  rw [hv]
  exact h3
theorem expAtom_continuous (s : ℝ) (m : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (expAtom s m φ) := by
  unfold expAtom
  fun_prop
theorem integrable_exp_neg_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
  have hb : ∀ v : ℝ, ‖Real.exp (-|v|)‖ ≤ 2 * (1 + v ^ 2)⁻¹ := by
    intro v
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg v)
    rw [sq_abs] at h1
    have h2 : (1 + v ^ 2) / 2 ≤ 1 + |v| + v ^ 2 / 2 := by
      linarith [abs_nonneg v]
    exact h2.trans h1
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-|v|)).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
theorem expAtom_integrable {s : ℝ} {m : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hb : ∀ v, |expAtom s m φ v| ≤ C * Real.exp (-|v|)) : Integrable (expAtom s m φ) :=
  Integrable.mono' (integrable_exp_neg_abs.const_mul C)
    (expAtom_continuous s m hφ).aestronglyMeasurable (Filter.Eventually.of_forall hb)
theorem pow_div_le_inv {X : ℝ} (hX : 0 < X) (m : ℕ) : X ^ m / (1 + X) ^ (m + 1) ≤ X⁻¹ := by
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hX, ← pow_succ]
  exact pow_le_pow_left₀ hX.le (by linarith) _
theorem expAtom_le_of_nonneg {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℕ} {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C / (1 + |x|) ^ (m + 1)) {v : ℝ} (hv : 0 ≤ v) :
    |expAtom (s : ℝ) m φ v| ≤ C * Real.exp (-|v|) := by
  have hX : 0 < Real.exp v := Real.exp_pos v
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hφ 0)
    rw [abs_zero, add_zero, one_pow, div_one] at h
    exact h
  have h1 := hφ ((s : ℝ) * Real.exp v)
  rw [abs_sign_mul hs, abs_of_pos hX] at h1
  unfold expAtom
  rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonneg hv, Real.exp_neg]
  calc Real.exp v ^ m * |φ ((s : ℝ) * Real.exp v)|
      ≤ Real.exp v ^ m * (C / (1 + Real.exp v) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left h1 (pow_pos hX m).le
    _ = C * (Real.exp v ^ m / (1 + Real.exp v) ^ (m + 1)) := by ring
    _ ≤ C * (Real.exp v)⁻¹ := mul_le_mul_of_nonneg_left (pow_div_le_inv hX m) hC
theorem expAtom_le_of_nonpos {s : ℝ} {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C) {v : ℝ} (hv : v ≤ 0) :
    |expAtom s m φ v| ≤ C * Real.exp (-|v|) := by
  have hX : 0 < Real.exp v := Real.exp_pos v
  have hX1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  unfold expAtom
  rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonpos hv, neg_neg, mul_comm]
  exact mul_le_mul (hφ _) (pow_le_of_le_one hX.le hX1 (by omega)) (pow_pos hX m).le hC
theorem expAtom_integrable_of_decay {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hφ : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |φ x| ≤ C / (1 + |x|) ^ K) :
    Integrable (expAtom (s : ℝ) m φ) := by
  obtain ⟨C1, hC1⟩ := hφ 0
  obtain ⟨C2, hC2⟩ := hφ (m + 1)
  have hC1' : ∀ x, |φ x| ≤ C1 := fun x => by
    have h := hC1 x
    rwa [pow_zero, div_one] at h
  refine expAtom_integrable hc (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · exact (expAtom_le_of_nonpos hm hC1' hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
theorem weight_abs_le_mul (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |w.h x| ≤ C * |x| := by
  obtain ⟨h', hd, -, hdec⟩ := weight_hasDerivAt w
  obtain ⟨C, hC⟩ := hdec 0
  have hC' : ∀ x, |h' x| ≤ C := fun x => by
    have h := hC x
    rwa [pow_zero, div_one] at h
  refine ⟨C, (abs_nonneg _).trans (hC' 0), fun x => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w.h) (f' := h') (s := Set.univ)
    (C := C) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hC' t) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
  rw [w.h_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h
theorem expAtom_weight_integrable (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    Integrable (expAtom (s : ℝ) m w.h) := by
  obtain ⟨C1, hC10, hC1⟩ := weight_abs_le_mul w
  obtain ⟨C2, hC2⟩ := w.h_decay (m + 1)
  have hc : Continuous w.h := (weight_contDiff w 0).continuous
  refine expAtom_integrable hc (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    have hX : 0 < Real.exp v := Real.exp_pos v
    have hX1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    have h1 := hC1 ((s : ℝ) * Real.exp v)
    rw [abs_sign_mul hs, abs_of_pos hX] at h1
    unfold expAtom
    rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonpos hv, neg_neg]
    calc Real.exp v ^ m * |w.h ((s : ℝ) * Real.exp v)|
        ≤ 1 * (C1 * Real.exp v) :=
          mul_le_mul (pow_le_one₀ hX.le hX1) h1 (abs_nonneg _) zero_le_one
      _ = C1 * Real.exp v := one_mul _
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
end WeightAux
theorem hside_exp_regular (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j ≤ 2) :
    let g : ℝ → ℂ := fun v => ((Real.exp v ^ j * hside w.h s (Real.exp v) : ℝ) : ℂ)
    ContDiff ℝ 2 g ∧ Integrable g ∧ Integrable (deriv g) ∧ Integrable (deriv (deriv g)) := by
  intro g
  obtain ⟨h', h'', hd1, hd2, hc2, hdec⟩ := weight_hasDerivAt_two w
  have hc1 : Continuous h' := continuous_iff_continuousAt.2 fun x => (hd2 x).continuousAt
  have hdec1 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC x)⟩
  have hdec2 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h'' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC x)⟩
  have i0 : Integrable (expAtom (s : ℝ) j w.h) := expAtom_weight_integrable w hs j
  have i1 : Integrable (expAtom (s : ℝ) (j + 1) h') :=
    expAtom_integrable_of_decay hs (by omega) hc1 hdec1
  have i2 : Integrable (expAtom (s : ℝ) (j + 1 + 1) h'') :=
    expAtom_integrable_of_decay hs (by omega) hc2 hdec2
  have hg : g = fun v => ((expAtom (s : ℝ) j w.h v : ℝ) : ℂ) := rfl
  set g1 : ℝ → ℝ := fun v => (j : ℝ) * expAtom (s : ℝ) j w.h v + (s : ℝ) * expAtom (s : ℝ) (j + 1) h' v
    with hg1
  set g2 : ℝ → ℝ := fun v => (j : ℝ) * g1 v + (s : ℝ) * (((j + 1 : ℕ) : ℝ) *
    expAtom (s : ℝ) (j + 1) h' v + (s : ℝ) * expAtom (s : ℝ) (j + 1 + 1) h'' v) with hg2
  have hD1 : ∀ v, HasDerivAt (expAtom (s : ℝ) j w.h) (g1 v) v := fun v => expAtom_hasDerivAt _ _ hd1 v
  have hD2 : ∀ v, HasDerivAt g1 (g2 v) v := fun v =>
    ((expAtom_hasDerivAt _ _ hd1 v).const_mul (j : ℝ)).add
      ((expAtom_hasDerivAt _ _ hd2 v).const_mul (s : ℝ))
  have e1 : deriv g = fun v => ((g1 v : ℝ) : ℂ) := by
    funext v
    rw [hg]
    exact (hD1 v).ofReal_comp.deriv
  have e2 : deriv (deriv g) = fun v => ((g2 v : ℝ) : ℂ) := by
    funext v
    rw [e1]
    exact (hD2 v).ofReal_comp.deriv
  have ig1 : Integrable g1 := (i0.const_mul _).add (i1.const_mul _)
  have ig2 : Integrable g2 := (ig1.const_mul _).add (((i1.const_mul _).add (i2.const_mul _)).const_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : ContDiff ℝ 2 w.h := weight_contDiff w 2
    have h3 : ContDiff ℝ 2 (expAtom (s : ℝ) j w.h) := by
      unfold expAtom
      exact (Real.contDiff_exp.pow j).mul (hh.comp (contDiff_const.mul Real.contDiff_exp))
    rw [hg]
    exact Complex.ofRealCLM.contDiff.comp h3
  · rw [hg]
    exact i0.ofReal
  · rw [e1]
    exact ig1.ofReal
  · rw [e2]
    exact ig2.ofReal
theorem adm_hside (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) : Adm (hside w.h s) := by
  refine ⟨?_, hside_decay w hs, ?_, ?_, ?_⟩
  · unfold hside
    rw [mul_zero]
    exact w.h_zero
  · obtain ⟨h', hd, hc, hdec⟩ := weight_hasDerivAt w
    refine ⟨fun x => h' ((s : ℝ) * x) * (s : ℝ), fun x => ?_, by fun_prop, fun K => ?_⟩
    · have h1 : HasDerivAt (fun x : ℝ => (s : ℝ) * x) (s : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (s : ℝ)
      exact (hd _).comp x h1
    · obtain ⟨C, hC⟩ := hdec K
      refine ⟨C, fun x hx => ?_⟩
      have h := hC ((s : ℝ) * x)
      rw [abs_sign_mul hs, abs_of_nonneg hx] at h
      have h1 : |(s : ℝ)| = 1 := by
        have := abs_sign_mul hs 1
        simpa using this
      rw [abs_mul, h1, mul_one]
      exact h
  · obtain ⟨hcd, hi0, hi1, hi2⟩ := hside_exp_regular w hs (j := 0) (by norm_num)
    obtain ⟨G, hG, hrep⟩ := fourier_rep hcd hi0 hi1 hi2
    refine ⟨G, hG, fun x hx => ?_⟩
    rw [← hrep (Real.log x), Real.exp_log hx, pow_zero, one_mul]
  · obtain ⟨hcd, hi0, hi1, hi2⟩ := hside_exp_regular w hs (j := 2) le_rfl
    obtain ⟨G, hG, hrep⟩ := fourier_rep hcd hi0 hi1 hi2
    refine ⟨G, hG, fun x hx => ?_⟩
    rw [← hrep (Real.log x), Real.exp_log hx]
theorem Adm.abs_le_mul {H : ℝ → ℝ} (hH : Adm H) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |H x| ≤ C * x := by
  obtain ⟨H', hd, -, hdec⟩ := hH.deriv
  obtain ⟨C, hC⟩ := hdec 0
  have hC' : ∀ x ∈ Set.Ici (0 : ℝ), ‖H' x‖ ≤ C := fun x hx => by
    have h := hC x hx
    rwa [pow_zero, div_one] at h
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := H')
    (s := Set.Ici (0 : ℝ)) (C := C) (fun t _ => (hd t).hasDerivWithinAt) hC' (convex_Ici 0)
    (Set.self_mem_Ici) (Set.mem_Ici.mpr hx)
  rw [hH.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
theorem Adm.decay' {H : ℝ → ℝ} (hH : Adm H) (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |H x| ≤ C / (1 + x) ^ K := by
  obtain ⟨C, hC⟩ := hH.decay K
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h1 : (0 : ℝ) < (1 + x) ^ K := by positivity
  exact le_trans (hC x hx) (div_le_div_of_nonneg_right (le_max_left _ _) h1.le)
end BHB.Arith
end
end Src_BHB_Arith_Weight
section Src_BHB_Arith_Gauss
open Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
namespace Gauss
lemma changeLevel_natCast {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n) (b : ℕ) :
    DirichletCharacter.changeLevel hm χ (b : ZMod m)
      = if Nat.Coprime b m then χ (b : ZMod n) else 0 := by
  split_ifs with h
  · have h' : IsCoprime (b : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hm h'
    simpa using h2
  · apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact h
lemma sum_divisors_moebius (n : ℕ) :
    ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b =>
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) a *
      ArithmeticFunction.moebius b)] at h
  have h2 : ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℤ) = if n = 1 then 1 else 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδ' := Nat.mem_divisors.mp hδ
    have hne : n / δ ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hδ'.2) hδ'.1)
        (Nat.pos_of_dvd_of_pos hδ'.1 (Nat.pos_of_ne_zero hδ'.2))
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
  have h3 := congrArg (fun z : ℤ => (z : ℂ)) h2
  simp only [Int.cast_sum] at h3
  rw [h3]
  split_ifs <;> simp
lemma sum_cast_mul_stdAddChar_eq_zero {M t : ℕ} [NeZero M] [NeZero (M * t)] (ht : 2 ≤ t)
    (f : ZMod M → ℂ) :
    ∑ c : ZMod (M * t), f (ZMod.cast c) * ZMod.stdAddChar c = 0 := by
  set S := ∑ c : ZMod (M * t), f (ZMod.cast c) * ZMod.stdAddChar c with hS
  set ω : ℂ := ZMod.stdAddChar ((M : ℕ) : ZMod (M * t)) with hω
  have hdvd : M ∣ M * t := Dvd.intro t rfl
  have h1 : S = ω * S := by
    have h := Equiv.sum_comp (Equiv.addRight ((M : ℕ) : ZMod (M * t)))
      (fun c : ZMod (M * t) => f (ZMod.cast c) * ZMod.stdAddChar c)
    calc S = ∑ c : ZMod (M * t), f (ZMod.cast (Equiv.addRight ((M : ℕ) : ZMod (M * t)) c))
          * ZMod.stdAddChar (Equiv.addRight ((M : ℕ) : ZMod (M * t)) c) := h.symm
      _ = ∑ c : ZMod (M * t), ω * (f (ZMod.cast c) * ZMod.stdAddChar c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [Equiv.coe_addRight]
          rw [ZMod.cast_add hdvd, ZMod.cast_natCast hdvd, ZMod.natCast_self, add_zero,
            AddChar.map_add_eq_mul]
          ring
      _ = ω * S := by rw [Finset.mul_sum]
  have hω1 : ω ≠ 1 := by
    intro h
    rw [hω, ← (ZMod.stdAddChar (N := M * t)).map_zero_eq_one] at h
    have h0 := ZMod.injective_stdAddChar h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have := Nat.le_of_dvd hM h0
    nlinarith
  have h2 : (1 - ω) * S = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hω1
  · exact h
lemma sum_range_char_e (M t : ℕ) [NeZero M] (ht : 1 ≤ t) (χ : DirichletCharacter ℂ M) :
    ∑ c ∈ Finset.range (M * t), χ (c : ZMod M) * e ((c : ℝ) / ((M * t : ℕ) : ℝ))
      = if t = 1 then gaussSum χ ZMod.stdAddChar else 0 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (M * t) := ⟨by positivity⟩
  have hdvd : M ∣ M * t := Dvd.intro t rfl
  have h1 : ∑ c ∈ Finset.range (M * t), χ (c : ZMod M) * e ((c : ℝ) / ((M * t : ℕ) : ℝ))
      = ∑ c : ZMod (M * t), χ (ZMod.cast c) * ZMod.stdAddChar c := by
    rw [sum_zmod_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ZMod.cast_natCast hdvd]
    have h := stdAddChar_intCast (q := M * t) (c : ℤ)
    simp only [Int.cast_natCast] at h
    rw [h]
  split_ifs with h
  · subst h
    rw [gaussSum_stdAddChar_eq, sum_zmod_eq_sum_range]
    simp only [mul_one]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hc)]
  · rw [h1]
    exact sum_cast_mul_stdAddChar_eq_zero (by omega) (fun x => χ x)
lemma sum_range_dvd (M d δ : ℕ) [NeZero M] (hd : d ≠ 0) (hδ : δ ∣ d)
    (χ : DirichletCharacter ℂ M) :
    ∑ b ∈ Finset.range (M * d),
        (if δ ∣ b then χ (b : ZMod M) * e ((b : ℝ) / ((M * d : ℕ) : ℝ)) else 0)
      = χ (δ : ZMod M) * ∑ c ∈ Finset.range (M * (d / δ)),
          χ (c : ZMod M) * e ((c : ℝ) / ((M * (d / δ) : ℕ) : ℝ)) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hδ0 : 0 < δ := Nat.pos_of_dvd_of_pos hδ (Nat.pos_of_ne_zero hd)
  have hdt : δ * (d / δ) = d := Nat.mul_div_cancel' hδ
  have ht0 : 0 < d / δ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hδ) hδ0
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun c => δ * c) (fun b => b / δ) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_range] at hc
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Dvd.intro c rfl⟩
    calc δ * c < δ * (M * (d / δ)) := Nat.mul_lt_mul_of_pos_left hc hδ0
      _ = M * d := by rw [← hdt]; ring_nf; rw [hdt]
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    rw [Finset.mem_range]
    apply Nat.div_lt_of_lt_mul
    calc b < M * d := hb.1
      _ = δ * (M * (d / δ)) := by rw [← hdt]; ring_nf; rw [hdt]
  · intro c _
    exact Nat.mul_div_cancel_left c hδ0
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact Nat.mul_div_cancel' hb.2
  · intro c _
    have h1 : ((δ * c : ℕ) : ZMod M) = (δ : ZMod M) * (c : ZMod M) := by push_cast; ring
    have h2 : (((δ * c : ℕ) : ℝ)) / ((M * d : ℕ) : ℝ) = (c : ℝ) / ((M * (d / δ) : ℕ) : ℝ) := by
      have hd' : (d : ℝ) = (δ : ℝ) * ((d / δ : ℕ) : ℝ) := by exact_mod_cast hdt.symm
      have h3 : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ0.ne'
      have h4 : ((d / δ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h5 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      push_cast
      rw [hd']
      field_simp
    rw [h1, h2, map_mul]
    ring
theorem gaussSum_changeLevel_mul (M d : ℕ) [NeZero M] [NeZero (M * d)]
    (χ : DirichletCharacter ℂ M) :
    gaussSum (DirichletCharacter.changeLevel (Dvd.intro d rfl : M ∣ M * d) χ) ZMod.stdAddChar
      = (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod M) * gaussSum χ ZMod.stdAddChar := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hd : d ≠ 0 := by
    intro h
    exact (NeZero.ne (M * d)) (by rw [h, mul_zero])
  have hdvd : M ∣ M * d := Dvd.intro d rfl
  have hpt : ∀ b : ℕ, DirichletCharacter.changeLevel hdvd χ (b : ZMod (M * d))
      = ∑ δ ∈ d.divisors, if δ ∣ b then (ArithmeticFunction.moebius δ : ℂ) * χ (b : ZMod M)
          else 0 := by
    intro b
    rw [changeLevel_natCast]
    have hsum : ∑ δ ∈ d.divisors, (if δ ∣ b then (ArithmeticFunction.moebius δ : ℂ) *
        χ (b : ZMod M) else 0)
        = (if Nat.gcd b d = 1 then 1 else 0) * χ (b : ZMod M) := by
      rw [← sum_divisors_moebius, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext δ
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨Nat.dvd_gcd h2 h1, Nat.gcd_ne_zero_right hd⟩
      · rintro ⟨h1, _⟩
        exact ⟨⟨h1.trans (Nat.gcd_dvd_right b d), hd⟩, h1.trans (Nat.gcd_dvd_left b d)⟩
    rw [hsum]
    by_cases hbM : Nat.Coprime b M
    · have hiff : Nat.Coprime b (M * d) ↔ Nat.gcd b d = 1 := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨fun h => h.2, fun h => ⟨hbM, h⟩⟩
      by_cases h : Nat.gcd b d = 1
      · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]
    · have h0 : χ (b : ZMod M) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact hbM
      rw [h0, mul_zero]
      split_ifs <;> rfl
  have hstd : ∀ b : ℕ, ZMod.stdAddChar ((b : ℕ) : ZMod (M * d))
      = e ((b : ℝ) / ((M * d : ℕ) : ℝ)) := by
    intro b
    have h := stdAddChar_intCast (q := M * d) (b : ℤ)
    simp only [Int.cast_natCast] at h
    exact h
  rw [gaussSum, sum_zmod_eq_sum_range]
  have hstep : ∑ b ∈ Finset.range (M * d),
      DirichletCharacter.changeLevel hdvd χ (b : ZMod (M * d)) *
        ZMod.stdAddChar ((b : ℕ) : ZMod (M * d))
      = ∑ δ ∈ d.divisors, (ArithmeticFunction.moebius δ : ℂ) *
          ∑ b ∈ Finset.range (M * d),
            (if δ ∣ b then χ (b : ZMod M) * e ((b : ℝ) / ((M * d : ℕ) : ℝ)) else 0) := by
    simp_rw [hpt, hstd, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · ring
    · simp
  rw [hstep]
  rw [Finset.sum_eq_single d]
  · rw [sum_range_dvd M d d hd dvd_rfl, Nat.div_self (Nat.pos_of_ne_zero hd),
      sum_range_char_e M 1 le_rfl, if_pos rfl]
    ring
  · intro δ hδ hne
    have hδ' := Nat.mem_divisors.mp hδ
    have hδ0 : 0 < δ := Nat.pos_of_dvd_of_pos hδ'.1 (Nat.pos_of_ne_zero hd)
    have ht0 : 0 < d / δ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hδ'.1) hδ0
    have ht1 : d / δ ≠ 1 := by
      intro h
      have := Nat.mul_div_cancel' hδ'.1
      rw [h, mul_one] at this
      exact hne this
    rw [sum_range_dvd M d δ hd hδ'.1, sum_range_char_e M (d / δ) ht0, if_neg ht1]
    ring
  · intro h
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, hd⟩) h
theorem gaussSum_changeLevel {q K : ℕ} [NeZero q] [NeZero K] (h : q ∣ K)
    (ψ : DirichletCharacter ℂ q) :
    gaussSum (DirichletCharacter.changeLevel h ψ) ZMod.stdAddChar
      = (ArithmeticFunction.moebius (K / q) : ℂ) * ψ ((K / q : ℕ) : ZMod q)
          * gaussSum ψ ZMod.stdAddChar := by
  obtain ⟨d, rfl⟩ := h
  rw [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (NeZero.ne q))]
  exact gaussSum_changeLevel_mul q d ψ
theorem norm_gaussSum_changeLevel_le {q K : ℕ} [NeZero q] [NeZero K] (h : q ∣ K)
    (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum (DirichletCharacter.changeLevel h ψ) ZMod.stdAddChar‖
      ≤ ‖gaussSum ψ ZMod.stdAddChar‖ := by
  rw [gaussSum_changeLevel h ψ, norm_mul, norm_mul]
  have h1 : ‖(ArithmeticFunction.moebius (K / q) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖ψ ((K / q : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  calc ‖(ArithmeticFunction.moebius (K / q) : ℂ)‖ * ‖ψ ((K / q : ℕ) : ZMod q)‖
        * ‖gaussSum ψ ZMod.stdAddChar‖
      ≤ 1 * 1 * ‖gaussSum ψ ZMod.stdAddChar‖ := by gcongr
    _ = ‖gaussSum ψ ZMod.stdAddChar‖ := by ring
lemma changeLevel_congr {K q₁ q₂ : ℕ} (h₁ : q₁ ∣ K) (h₂ : q₂ ∣ K)
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (hq : q₁ = q₂)
    (hψ : HEq ψ₁ ψ₂) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  subst hq
  rw [eq_of_heq hψ]
lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
lemma norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (π * t)| := by
  unfold e
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * π * t)
  have h2 : Complex.exp (2 * π * I * t) = Complex.exp (I * ((2 * π * t : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [h2, h, Real.norm_eq_abs, abs_mul, abs_two, show 2 * π * t / 2 = π * t by ring]
lemma two_mul_min_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (π * t) := by
  have hπ := Real.pi_pos
  rcases le_total t (1 / 2) with h | h
  · have h3 := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith)
    have h2 : 2 / π * (π * t) = 2 * t := by field_simp
    rw [h2] at h3
    calc 2 * min t (1 - t) ≤ 2 * t := by gcongr; exact min_le_left _ _
      _ ≤ _ := h3
  · have h3 := Real.mul_le_sin (x := π * (1 - t)) (by nlinarith) (by nlinarith)
    have h2 : 2 / π * (π * (1 - t)) = 2 * (1 - t) := by field_simp
    have h4 : Real.sin (π * (1 - t)) = Real.sin (π * t) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h2, h4] at h3
    calc 2 * min t (1 - t) ≤ 2 * (1 - t) := by gcongr; exact min_le_right _ _
      _ ≤ _ := h3
lemma sum_div_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / (2 * min (j : ℝ) ((q : ℝ) - j))
      ≤ q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hH : ∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / j ≤ 1 + Real.log q := by
    have h1 := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    refine le_trans ?_ h1
    have hsub : Finset.Ico 1 q ⊆ Finset.Icc 1 q := fun x hx => by
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_Icc]
      omega
    calc ∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / j = ∑ j ∈ Finset.Ico 1 q, ((j : ℝ))⁻¹ := by
          simp only [one_div]
      _ ≤ ∑ j ∈ Finset.Icc 1 q, ((j : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hH2 : ∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / ((q : ℝ) - j) = ∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / j := by
    refine Finset.sum_nbij' (fun j => q - j) (fun j => q - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Nat.cast_sub (by omega)]
  calc ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / (2 * min (j : ℝ) ((q : ℝ) - j))
      ≤ ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / 2 * (1 / j + 1 / ((q : ℝ) - j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
        have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj.2
        have hp1 : 0 ≤ 1 / (j : ℝ) := by positivity
        have hp2 : 0 ≤ 1 / ((q : ℝ) - j) := div_nonneg zero_le_one (by linarith)
        rcases le_total (j : ℝ) ((q : ℝ) - j) with h | h
        · rw [min_eq_left h]
          calc (q : ℝ) / (2 * j) = q / 2 * (1 / j) := by field_simp
            _ ≤ q / 2 * (1 / j + 1 / ((q : ℝ) - j)) := by gcongr; linarith
        · rw [min_eq_right h]
          have hne : (q : ℝ) - j ≠ 0 := by linarith
          calc (q : ℝ) / (2 * ((q : ℝ) - j)) = q / 2 * (1 / ((q : ℝ) - j)) := by field_simp
            _ ≤ q / 2 * (1 / j + 1 / ((q : ℝ) - j)) := by gcongr; linarith
    _ = (q : ℝ) / 2 * (∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / j
          + ∑ j ∈ Finset.Ico 1 q, (1 : ℝ) / ((q : ℝ) - j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (q : ℝ) / 2 * ((1 + Real.log q) + (1 + Real.log q)) := by
        rw [hH2]
        gcongr
    _ = q * (1 + Real.log q) := by ring
end Gauss
open Gauss
open scoped Classical in
theorem gaussSum_one_eq_moebius (K : ℕ) [NeZero K] :
    gaussSum (1 : DirichletCharacter ℂ K) ZMod.stdAddChar = (ArithmeticFunction.moebius K : ℂ) := by
  have h := gaussSum_changeLevel (one_dvd K) (1 : DirichletCharacter ℂ 1)
  rw [map_one, Nat.div_one] at h
  have h1 : (1 : DirichletCharacter ℂ 1) ((K : ℕ) : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  have h2 : gaussSum (1 : DirichletCharacter ℂ 1) ZMod.stdAddChar = 1 := by
    rw [gaussSum, Fintype.sum_unique, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (AddChar.map_zero_eq_one _)
  rw [h, h1, h2]
  ring
open scoped Classical in
theorem e_eq_sum_char (K : ℕ) [NeZero K] {n : ℤ} (hn : IsUnit (n : ZMod K)) :
    e ((n : ℝ) / K) = (1 / (Nat.totient K : ℂ)) *
      ∑ χ : DirichletCharacter ℂ K, gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod K) := by
  have hφ : (Nat.totient K : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))).ne'
  have hsum : ∑ χ : DirichletCharacter ℂ K, gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod K)
      = (Nat.totient K : ℂ) * ZMod.stdAddChar (n : ZMod K) := by
    simp_rw [gaussSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ b : ZMod K,
        ∑ χ : DirichletCharacter ℂ K, χ⁻¹ b * ZMod.stdAddChar b * χ (n : ZMod K)
        = if b = (n : ZMod K) then (Nat.totient K : ℂ) * ZMod.stdAddChar b else 0 := by
      intro b
      by_cases hb : IsUnit b
      · have h2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb (n : ZMod K)
        simp_rw [← inv_apply_zmod _ hb] at h2
        calc ∑ χ : DirichletCharacter ℂ K, χ⁻¹ b * ZMod.stdAddChar b * χ (n : ZMod K)
            = (∑ χ : DirichletCharacter ℂ K, χ⁻¹ b * χ (n : ZMod K)) * ZMod.stdAddChar b := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun χ _ => by ring
          _ = _ := by
              rw [h2]
              split_ifs <;> simp
      · have hne : b ≠ (n : ZMod K) := fun h => hb (h ▸ hn)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun χ _ => ?_
        rw [MulChar.map_nonunit _ hb]
        ring
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (n : ZMod K)
      (fun b => (Nat.totient K : ℂ) * ZMod.stdAddChar b), if_pos (Finset.mem_univ _)]
  rw [hsum, ← stdAddChar_intCast]
  field_simp
open scoped Classical in
theorem cdev_eq_sum_char {k g K : ℕ} [NeZero K] (hk : g * K = k) (hg : 1 ≤ g) {m : ℕ}
    (hm : Nat.Coprime m K) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    cdev k s (g * m) = (1 / (Nat.totient K : ℂ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
        gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s * m : ℤ) : ZMod K) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hφ : (Nat.totient K : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hK).ne'
  have hunit : IsUnit (((s * m : ℤ)) : ZMod K) := by
    have hm' : IsUnit ((m : ℕ) : ZMod K) := (ZMod.isUnit_iff_coprime m K).mpr hm
    have hs' : IsUnit ((s : ℤ) : ZMod K) := by
      rcases hs with rfl | rfl <;> simp
    push_cast
    exact hs'.mul hm'
  have he := e_eq_sum_char K hunit
  have hfil : (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1)
      = Finset.univ.erase 1 := by
    ext χ
    simp
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ K =>
      gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s * m : ℤ) : ZMod K)) (Finset.mem_univ 1)
  have hgcd : Nat.gcd k (g * m) = g := by
    rw [← hk, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hm.symm, mul_one]
  have hdiv : k / g = K := by
    rw [← hk]
    exact Nat.mul_div_cancel_left K hg
  have hr : rmean k (g * m)
      = (ArithmeticFunction.moebius K : ℝ) / (Nat.totient K : ℝ) := by
    unfold rmean
    rw [hgcd, hdiv]
  have harg : (s : ℝ) * ((g * m : ℕ) : ℝ) / (k : ℝ) = ((s * m : ℤ) : ℝ) / (K : ℝ) := by
    have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [← hk]
    push_cast
    field_simp
  unfold cdev
  rw [harg, he, hr, hfil, ← hsplit]
  simp only [inv_one, gaussSum_one_eq_moebius, MulChar.one_apply hunit]
  push_cast
  field_simp
  ring
theorem norm_gaussSum_le_sqrt_conductor (K : ℕ) [NeZero K] (χ : DirichletCharacter ℂ K) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have h1 := norm_gaussSum_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h1
  have h2 := norm_sq_gaussSum_of_isPrimitive
    (DirichletCharacter.primitiveCharacter_isPrimitive χ)
  have h3 : ‖gaussSum χ.primitiveCharacter ZMod.stdAddChar‖ = Real.sqrt χ.conductor := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [← h3]
  exact h1
theorem char_eq_primitive (K : ℕ) [NeZero K] (χ : DirichletCharacter ℂ K) (m : ℕ) :
    χ (m : ZMod K)
      = if Nat.Coprime m K then χ.primitiveCharacter (m : ZMod χ.conductor) else 0 := by
  have h := changeLevel_natCast χ.conductor_dvd_level χ.primitiveCharacter m
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  exact h
theorem one_lt_conductor (K : ℕ) [NeZero K] {χ : DirichletCharacter ℂ K} (hχ : χ ≠ 1) :
    1 < χ.conductor := by
  have h0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have h1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  omega
open scoped Classical in
theorem sum_char_le_sum_primitive (K : ℕ) [NeZero K]
    (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) (hF : ∀ q ψ, 0 ≤ F q ψ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
        F χ.conductor χ.primitiveCharacter
      ≤ ∑ q ∈ K.divisors.filter (fun q => 1 < q),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
            F q ψ := by
  rw [Finset.sum_sigma']
  have hinj : ∀ χ₁ χ₂ : DirichletCharacter ℂ K,
      (⟨χ₁.conductor, χ₁.primitiveCharacter⟩ : Σ q : ℕ, DirichletCharacter ℂ q)
        = ⟨χ₂.conductor, χ₂.primitiveCharacter⟩ → χ₁ = χ₂ := by
    intro χ₁ χ₂ h
    have h' := Sigma.mk.inj_iff.mp h
    calc χ₁ = DirichletCharacter.changeLevel χ₁.conductor_dvd_level χ₁.primitiveCharacter :=
          (DirichletCharacter.changeLevel_primitiveCharacter χ₁).symm
      _ = DirichletCharacter.changeLevel χ₂.conductor_dvd_level χ₂.primitiveCharacter :=
          changeLevel_congr _ _ _ _ h'.1 h'.2
      _ = χ₂ := DirichletCharacter.changeLevel_primitiveCharacter χ₂
  rw [← Finset.sum_image
    (g := fun χ : DirichletCharacter ℂ K =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ q : ℕ, DirichletCharacter ℂ q))
    (f := fun x : (Σ q : ℕ, DirichletCharacter ℂ q) => F x.1 x.2)
    (fun a _ b _ h => hinj a b h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hF _ _)
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨χ, hχ, rfl⟩ := hx
  rw [Finset.mem_filter] at hχ
  rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨⟨χ.conductor_dvd_level, NeZero.ne K⟩, one_lt_conductor K hχ.2⟩, Finset.mem_univ _,
    DirichletCharacter.primitiveCharacter_isPrimitive χ⟩
theorem norm_sum_e_le {q : ℕ} (hq : 2 ≤ q) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < q) (a b : ℕ) :
    ‖∑ x ∈ Finset.Ioc a b, e ((x : ℝ) * j / q)‖ ≤ (q : ℝ) / (2 * min (j : ℝ) ((q : ℝ) - j)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj2
  have hmpos : 0 < min (j : ℝ) ((q : ℝ) - j) := lt_min (by linarith) (by linarith)
  set t : ℝ := (j : ℝ) / q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hq0]
    linarith
  have hmin : min t (1 - t) = min (j : ℝ) ((q : ℝ) - j) / q := by
    rw [← min_div_div_right hq0.le, ht]
    congr 1
    field_simp
  set z : ℂ := e t with hz
  have hz1 : 4 * min (j : ℝ) ((q : ℝ) - j) / q ≤ ‖z - 1‖ := by
    rw [hz, norm_e_sub_one]
    have h1 := two_mul_min_le_sin ht0 ht1
    rw [hmin] at h1
    have h2 : 0 ≤ Real.sin (π * t) := le_trans (by positivity) h1
    rw [abs_of_nonneg h2]
    calc 4 * min (j : ℝ) ((q : ℝ) - j) / q = 2 * (2 * (min (j : ℝ) ((q : ℝ) - j) / q)) := by ring
      _ ≤ 2 * Real.sin (π * t) := by gcongr
  have hden : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hz1
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hden
    exact lt_irrefl _ hden
  have hterm : ∀ x : ℕ, e ((x : ℝ) * j / q) = z ^ x := by
    intro x
    rw [hz, ← e_nat_mul, ht]
    congr 1
    ring
  simp_rw [hterm]
  rcases le_or_gt a b with hab | hab
  · rw [← Finset.Ico_add_one_add_one_eq_Ioc, geom_sum_Ico hzne (by omega), norm_div]
    have hnum : ‖z ^ (b + 1) - z ^ (a + 1)‖ ≤ 2 := by
      calc ‖z ^ (b + 1) - z ^ (a + 1)‖ ≤ ‖z ^ (b + 1)‖ + ‖z ^ (a + 1)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [norm_pow, norm_pow, hz, norm_e]
          norm_num
    rw [div_le_div_iff₀ hden (by positivity)]
    calc ‖z ^ (b + 1) - z ^ (a + 1)‖ * (2 * min (j : ℝ) ((q : ℝ) - j))
        ≤ 2 * (2 * min (j : ℝ) ((q : ℝ) - j)) := by gcongr
      _ = q * (4 * min (j : ℝ) ((q : ℝ) - j) / q) := by field_simp; ring
      _ ≤ q * ‖z - 1‖ := by gcongr
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
theorem polya_vinogradov {q : ℕ} (hq : 2 ≤ q) {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive)
    (a b : ℕ) :
    ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ ≤ 2 * (Real.sqrt q * (1 + Real.log q)) := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hτ : ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← norm_sq_gaussSum_of_isPrimitive (isPrimitive_inv hψ), Real.sqrt_sq (norm_nonneg _)]
  have hid : (∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)) * gaussSum ψ⁻¹ ZMod.stdAddChar
      = ∑ j ∈ Finset.range q,
          ψ⁻¹ (j : ZMod q) * ∑ x ∈ Finset.Ioc a b, e ((x : ℝ) * j / q) := by
    rw [Finset.sum_mul]
    simp_rw [char_mul_gaussSum_inv_nat hψ, sum_zmod_eq_sum_range]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
    congr 2
    ring
  have hbound : ‖(∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)) * gaussSum ψ⁻¹ ZMod.stdAddChar‖
      ≤ q * (1 + Real.log q) := by
    rw [hid]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q)]
    have h0 : ‖ψ⁻¹ ((0 : ℕ) : ZMod q) * ∑ x ∈ Finset.Ioc a b, e ((x : ℝ) * (0 : ℕ) / q)‖ = 0 := by
      rw [Nat.cast_zero, DirichletCharacter.map_zero' _ (by omega : q ≠ 1), zero_mul, norm_zero]
    rw [h0, zero_add]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_div_min_le hq)
    rw [Finset.mem_Ico] at hj
    rw [norm_mul]
    calc ‖ψ⁻¹ (j : ZMod q)‖ * ‖∑ x ∈ Finset.Ioc a b, e ((x : ℝ) * j / q)‖
        ≤ 1 * ((q : ℝ) / (2 * min (j : ℝ) ((q : ℝ) - j))) :=
          mul_le_mul (DirichletCharacter.norm_le_one _ _) (norm_sum_e_le hq hj.1 hj.2 a b)
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hlog : 0 ≤ 1 + Real.log q := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)
    linarith
  rw [norm_mul, hτ] at hbound
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have h3 : ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ ≤ Real.sqrt q * (1 + Real.log q) := by
    have h4 : ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ * Real.sqrt q
        ≤ (Real.sqrt q * (1 + Real.log q)) * Real.sqrt q := by
      calc ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ * Real.sqrt q ≤ q * (1 + Real.log q) := hbound
        _ = (Real.sqrt q * (1 + Real.log q)) * Real.sqrt q := by
          have := Real.mul_self_sqrt hq0.le
          nlinarith
    exact le_of_mul_le_mul_right h4 hs
  have h5 := mul_nonneg hs.le hlog
  linarith
open scoped Classical in
theorem card_primitive_le (q : ℕ) (hq : 1 ≤ q) :
    (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive)).card : ℝ)
      ≤ Nat.totient q := by
  have : NeZero q := ⟨by omega⟩
  have h1 := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h1
  have h2 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun ψ => ψ.IsPrimitive)
  rw [Finset.card_univ] at h2
  exact_mod_cast h2.trans h1.le
end BHB.Arith
end
end Src_BHB_Arith_Gauss
section Src_BHB_Arith_Conv
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
theorem dconv_zero_right (a b : ℕ → ℝ) : dconv a b 0 = 0 := by
  simp [dconv]
theorem dconv_comm (a b : ℕ → ℝ) : dconv a b = dconv b a := by
  funext n
  unfold dconv
  have h := Finset.sum_map n.divisorsAntidiagonal (Equiv.prodComm ℕ ℕ).toEmbedding
    (fun d => b d.1 * a d.2)
  rw [Nat.map_swap_divisorsAntidiagonal] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [mul_comm]
namespace ConvAux
theorem dconv_eq_coe_mul (a b : ℕ → ℝ) :
    dconv a b = ⇑(toArithmeticFunction a * toArithmeticFunction b) :=
  (LSeries.convolution_def a b).symm
end ConvAux
theorem dconv_assoc (a b c : ℕ → ℝ) : dconv (dconv a b) c = dconv a (dconv b c) := by
  rw [ConvAux.dconv_eq_coe_mul (dconv a b) c, ConvAux.dconv_eq_coe_mul a (dconv b c),
    ConvAux.dconv_eq_coe_mul a b, ConvAux.dconv_eq_coe_mul b c,
    ArithmeticFunction.toArithmeticFunction_eq_self,
    ArithmeticFunction.toArithmeticFunction_eq_self, mul_assoc]
theorem dconv_delta {a : ℕ → ℝ} (ha : a 0 = 0) : dconv a delta = a := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dconv_zero_right, ha]
  · unfold dconv
    rw [Finset.sum_eq_single (n, 1)]
    · simp [delta]
    · rintro ⟨d, e⟩ hd hne
      have h := (Nat.mem_divisorsAntidiagonal.mp hd).1
      simp only at h ⊢
      unfold delta
      rw [if_neg, mul_zero]
      rintro rfl
      apply hne
      rw [mul_one] at h
      rw [h]
    · intro h
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn.ne'⟩) h
namespace ConvAux
theorem delta_dconv {a : ℕ → ℝ} (ha : a 0 = 0) : dconv delta a = a := by
  rw [dconv_comm, dconv_delta ha]
theorem convL_zero_right (l : List (ℕ → ℝ)) : convL l 0 = 0 := by
  cases l with
  | nil => simp [convL, delta]
  | cons f l => exact dconv_zero_right _ _
end ConvAux
theorem convL_append (l₁ l₂ : List (ℕ → ℝ)) :
    convL (l₁ ++ l₂) = dconv (convL l₁) (convL l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, convL]
    exact (ConvAux.delta_dconv (ConvAux.convL_zero_right l₂)).symm
  | cons f l ih =>
    simp only [List.cons_append, convL]
    rw [ih, dconv_assoc]
theorem dconv_add_left (a a' b : ℕ → ℝ) :
    dconv (fun n => a n + a' n) b = fun n => dconv a b n + dconv a' b n := by
  funext n
  simp only [dconv, add_mul, Finset.sum_add_distrib]
theorem dconv_add_right (a b b' : ℕ → ℝ) :
    dconv a (fun n => b n + b' n) = fun n => dconv a b n + dconv a b' n := by
  funext n
  simp only [dconv, mul_add, Finset.sum_add_distrib]
theorem dconv_sum_right {ι : Type*} (S : Finset ι) (a : ℕ → ℝ) (b : ι → ℕ → ℝ) :
    dconv a (fun n => ∑ i ∈ S, b i n) = fun n => ∑ i ∈ S, dconv a (b i) n := by
  funext n
  simp only [dconv, Finset.mul_sum]
  exact Finset.sum_comm
theorem dconv_smul_right (a b : ℕ → ℝ) (c : ℝ) :
    dconv a (fun n => c * b n) = fun n => c * dconv a b n := by
  funext n
  simp only [dconv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring
theorem cut_add_cutgt (X : ℝ) (a : ℕ → ℝ) : (fun n => cut X a n + cutgt X a n) = a := by
  funext n
  unfold cut cutgt
  by_cases h : (n : ℝ) ≤ X
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (not_le.mp h), zero_add]
theorem SuppLe_cut (X : ℝ) (a : ℕ → ℝ) : SuppLe X (cut X a) := by
  intro n hn
  unfold cut
  rw [if_neg (not_le.mpr hn)]
theorem SuppGt_cutgt (X : ℝ) (a : ℕ → ℝ) : SuppGt X (cutgt X a) := by
  intro n hn
  unfold cutgt
  rw [if_neg (not_lt.mpr hn)]
theorem SuppLe.dconv {X Y : ℝ} {a b : ℕ → ℝ} (ha : SuppLe X a) (hb : SuppLe Y b) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) : SuppLe (X * Y) (dconv a b) := by
  intro n hn
  unfold BHB.Arith.dconv
  apply Finset.sum_eq_zero
  rintro ⟨d, e⟩ hd
  have h := (Nat.mem_divisorsAntidiagonal.mp hd).1
  simp only at h ⊢
  by_cases hdX : X < (d : ℝ)
  · rw [ha d hdX, zero_mul]
  · by_cases heY : Y < (e : ℝ)
    · rw [hb e heY, mul_zero]
    · exfalso
      rw [not_lt] at hdX heY
      have h' : (n : ℝ) ≤ X * Y := by
        rw [← h]
        push_cast
        exact mul_le_mul hdX heY (Nat.cast_nonneg _) hX
      linarith
theorem SuppGt.dconv {X Y : ℝ} {a b : ℕ → ℝ} (ha : SuppGt X a) (hb : SuppGt Y b) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) : SuppGt (X * Y) (dconv a b) := by
  intro n hn
  unfold BHB.Arith.dconv
  apply Finset.sum_eq_zero
  rintro ⟨d, e⟩ hd
  have h := (Nat.mem_divisorsAntidiagonal.mp hd).1
  simp only at h ⊢
  by_cases hdX : (d : ℝ) ≤ X
  · rw [ha d hdX, zero_mul]
  · by_cases heY : (e : ℝ) ≤ Y
    · rw [hb e heY, mul_zero]
    · exfalso
      rw [not_le] at hdX heY
      have h' : X * Y < (n : ℝ) := by
        rw [← h]
        push_cast
        exact mul_lt_mul'' hdX heY hX hY
      linarith
theorem suppGt_dconv_left {X : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) (b : ℕ → ℝ) :
    SuppGt X (dconv a b) := by
  intro n hn
  unfold dconv
  apply Finset.sum_eq_zero
  rintro ⟨d, e⟩ hd
  obtain ⟨h, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  simp only at h ⊢
  have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨e, h.symm⟩
  rw [ha d (le_trans (by exact_mod_cast hdn) hn), zero_mul]
namespace ConvAux
theorem sum_divisorsAntidiagonal_gcd (F : ℕ → ℕ → ℝ) {g₁ g₂ m : ℕ} (h1 : 0 < g₁) (h2 : 0 < g₂)
    (hm : 0 < m) :
    ∑ p ∈ ((g₁ * g₂ * m).divisorsAntidiagonal).filter (fun p => Nat.gcd p.1 (g₁ * g₂) = g₁),
        F p.1 p.2
      = ∑ p ∈ (m.divisorsAntidiagonal).filter (fun p => Nat.Coprime p.1 g₂),
          F (g₁ * p.1) (g₂ * p.2) := by
  symm
  refine Finset.sum_nbij' (fun p => (g₁ * p.1, g₂ * p.2)) (fun p => (p.1 / g₁, p.2 / g₂))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨v, x⟩ hp
    obtain ⟨hp1, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hvx, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp1
    simp only at hvx hc
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only
      rw [← hvx]
      ring
    · exact Nat.mul_ne_zero (Nat.mul_ne_zero h1.ne' h2.ne') hm.ne'
    · simp only
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hc, mul_one]
  · rintro ⟨d, e⟩ hp
    obtain ⟨hp1, hgcd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hde, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp1
    simp only at hde hgcd
    have hg₁d : g₁ ∣ d := hgcd ▸ Nat.gcd_dvd_left d (g₁ * g₂)
    obtain ⟨v, rfl⟩ := hg₁d
    have hc : Nat.Coprime v g₂ := by
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left h1 (hgcd.trans (mul_one g₁).symm)
    have hve : v * e = g₂ * m := by
      apply Nat.eq_of_mul_eq_mul_left h1
      rw [← mul_assoc, hde, mul_assoc]
    have hg₂e : g₂ ∣ e := (Nat.Coprime.dvd_mul_left hc.symm).mp ⟨m, hve⟩
    obtain ⟨x, rfl⟩ := hg₂e
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hm.ne'⟩, ?_⟩
    · simp only
      rw [Nat.mul_div_cancel_left _ h1, Nat.mul_div_cancel_left _ h2]
      apply Nat.eq_of_mul_eq_mul_left h2
      rw [← hve]
      ring
    · simp only
      rw [Nat.mul_div_cancel_left _ h1]
      exact hc
  · rintro ⟨v, x⟩ _
    simp only
    rw [Nat.mul_div_cancel_left _ h1, Nat.mul_div_cancel_left _ h2]
  · rintro ⟨d, e⟩ hp
    obtain ⟨hp1, hgcd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hde, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp1
    simp only at hde hgcd
    have hg₁d : g₁ ∣ d := hgcd ▸ Nat.gcd_dvd_left d (g₁ * g₂)
    obtain ⟨v, rfl⟩ := hg₁d
    have hc : Nat.Coprime v g₂ := by
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left h1 (hgcd.trans (mul_one g₁).symm)
    have hve : v * e = g₂ * m := by
      apply Nat.eq_of_mul_eq_mul_left h1
      rw [← mul_assoc, hde, mul_assoc]
    have hg₂e : g₂ ∣ e := (Nat.Coprime.dvd_mul_left hc.symm).mp ⟨m, hve⟩
    obtain ⟨x, rfl⟩ := hg₂e
    simp only
    rw [Nat.mul_div_cancel_left _ h1, Nat.mul_div_cancel_left _ h2]
  · rintro ⟨v, x⟩ _
    rfl
end ConvAux
theorem rd_dconv (a b : ℕ → ℝ) {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    rd (dconv a b) g r
      = fun m => ∑ g₁ ∈ g.divisors, dconv (rd a g₁ (r * (g / g₁))) (rd b (g / g₁) r) m := by
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dconv_zero_right, Finset.sum_const_zero]
    unfold rd
    rw [mul_zero, dconv_zero_right, ite_self]
  by_cases hmr : Nat.Coprime m r
  swap
  · have hL : rd (dconv a b) g r m = 0 := by
      unfold rd
      rw [if_neg hmr]
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro g₁ _
    unfold dconv
    apply Finset.sum_eq_zero
    rintro ⟨v, x⟩ hvx
    have h := (Nat.mem_divisorsAntidiagonal.mp hvx).1
    simp only at h ⊢
    unfold rd
    by_cases h1 : Nat.Coprime v (r * (g / g₁))
    · by_cases h2 : Nat.Coprime x r
      · exfalso
        apply hmr
        rw [← h]
        exact Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right_right h1) h2
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · have hL : rd (dconv a b) g r m = ∑ p ∈ (g * m).divisorsAntidiagonal, a p.1 * b p.2 := by
      unfold rd dconv
      rw [if_pos hmr]
    have hmaps : ∀ p ∈ (g * m).divisorsAntidiagonal,
        (fun p : ℕ × ℕ => Nat.gcd p.1 g) p ∈ g.divisors := by
      intro p _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩
    rw [hL, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
    obtain ⟨g₂, rfl⟩ := (Nat.mem_divisors.mp hg₁).1
    have hg₁pos : 0 < g₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hg; omega
    have hg₂pos : 0 < g₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg; omega
    rw [Nat.mul_div_cancel_left g₂ hg₁pos,
      ConvAux.sum_divisorsAntidiagonal_gcd (fun d e => a d * b e) hg₁pos hg₂pos hm]
    unfold dconv
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hvx, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hv : Nat.Coprime p.1 r := Nat.Coprime.coprime_dvd_left ⟨p.2, hvx.symm⟩ hmr
    have hx : Nat.Coprime p.2 r :=
      Nat.Coprime.coprime_dvd_left ⟨p.1, by rw [mul_comm]; exact hvx.symm⟩ hmr
    have hiff : Nat.Coprime p.1 (r * g₂) ↔ Nat.Coprime p.1 g₂ := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    unfold rd
    rw [if_pos hx]
    by_cases hc : Nat.Coprime p.1 g₂
    · rw [if_pos hc, if_pos (hiff.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h)), zero_mul]
theorem rd_delta {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    rd delta g r = fun m => if g = 1 then delta m else 0 := by
  funext m
  unfold rd delta
  by_cases hg1 : g = 1
  · subst hg1
    by_cases hm : m = 1
    · subst hm
      simp
    · simp [hm]
  · have h : g * m ≠ 1 := fun h => hg1 (Nat.eq_one_of_mul_eq_one_right h)
    simp [hg1, h]
theorem rd_lg {g : ℕ} (hg : 1 ≤ g) (i D : ℕ) : rd (lg i) g D = sml i g D := by
  funext m
  unfold rd lg sml
  by_cases hm : m = 0
  · subst hm
    simp
  · have hgm : g * m ≠ 0 := Nat.mul_ne_zero (by omega) hm
    by_cases hc : Nat.Coprime m D
    · rw [if_pos hc, if_neg hgm, if_pos ⟨hm, hc⟩, Nat.cast_mul]
    · rw [if_neg hc, if_neg (fun h => hc h.2)]
theorem SuppLe.rd {X : ℝ} {a : ℕ → ℝ} (ha : SuppLe X a) {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    SuppLe (X / g) (rd a g r) := by
  intro m hm
  unfold BHB.Arith.rd
  split_ifs
  · apply ha
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    rw [div_lt_iff₀ hg'] at hm
    push_cast
    linarith [mul_comm (m : ℝ) g]
  · rfl
theorem SuppGt.rd {X : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    SuppGt (X / g) (rd a g r) := by
  intro m hm
  unfold BHB.Arith.rd
  split_ifs
  · apply ha
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    rw [le_div_iff₀ hg'] at hm
    push_cast
    linarith [mul_comm (m : ℝ) g]
  · rfl
theorem IsRough.rd {θ T B : ℝ} {f : ℕ → ℝ} (hf : IsRough θ T B f) (hB : 0 ≤ B) (hT : 1 ≤ T)
    {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    IsRough θ T (B * ((1 + Real.log g) ^ 2 * dtau 2 g)) (rd f g r) := by
  refine ⟨DB.rd hf.1 hB hg r, ?_⟩
  intro m hm
  unfold BHB.Arith.rd
  split_ifs
  · apply hf.2
    have h : (m : ℝ) ≤ ((g * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hg
    linarith
  · rfl
namespace ConvAux
theorem summable_abs_mul_abs {H : ℝ → ℝ} (hH : Adm H) {s : ℕ} {B : ℝ} {b : ℕ → ℝ} (hb : DB s B b)
    {c : ℝ} (hc : 0 < c) : Summable fun m : ℕ => |b m| * |H (c * m)| := by
  obtain ⟨C, hC⟩ := hH.decay 2
  have h1 := (hb.summable_decay hc).mul_left |C|
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
  have hcm : 0 ≤ c * (m : ℝ) := by positivity
  have hpos : (0 : ℝ) < (1 + c * m) ^ 2 := by positivity
  have hH' : |H (c * m)| ≤ |C| / (1 + c * m) ^ 2 :=
    (hC (c * m) hcm).trans (div_le_div_of_nonneg_right (le_abs_self C) hpos.le)
  calc |b m| * |H (c * m)| ≤ |b m| * (|C| / (1 + c * m) ^ 2) :=
        mul_le_mul_of_nonneg_left hH' (abs_nonneg _)
    _ = |C| * (|b m| / (1 + c * m) ^ 2) := by ring
theorem norm_TW0_term_le (H : ℝ → ℝ) (b : ℕ → ℝ) (c : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (m : ℕ) : ‖(b m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ)‖ ≤ |b m| * |H (c * m)| := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hψ : ‖ψ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  calc |b m| * ‖ψ (m : ZMod q)‖ * |H (c * m)| ≤ |b m| * 1 * |H (c * m)| := by gcongr
    _ = |b m| * |H (c * m)| := by ring
theorem hasSum_fiber_finset {α γ : Type*} {f : α → ℂ} (hf : Summable f) (φ : α → γ)
    (s : γ → Finset α) (h1 : ∀ a, f a ≠ 0 → a ∈ s (φ a)) (h2 : ∀ c, ∀ a ∈ s c, φ a = c) :
    HasSum (fun c => ∑ a ∈ s c, f a) (∑' a, f a) := by
  have h := hf.hasSum.tsum_fiberwise φ
  have heq : (fun c : γ => ∑' b : (φ ⁻¹' {c} : Set α), f b) = fun c => ∑ a ∈ s c, f a := by
    funext c
    rw [tsum_subtype (φ ⁻¹' {c}) f, tsum_eq_sum (s := s c)]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Set.indicator_of_mem]
      exact h2 c a ha
    · intro a ha
      by_cases hfa : f a = 0
      · by_cases hm : a ∈ φ ⁻¹' {c}
        · rw [Set.indicator_of_mem hm, hfa]
        · rw [Set.indicator_of_notMem hm]
      · have hne : φ a ≠ c := fun hc => ha (hc ▸ h1 a hfa)
        rw [Set.indicator_of_notMem]
        exact hne
  rw [heq] at h
  exact h
end ConvAux
theorem summable_TW0 {H : ℝ → ℝ} (hH : Adm H) {s : ℕ} {B : ℝ} {b : ℕ → ℝ} (hb : DB s B b)
    {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    Summable fun m : ℕ => ‖(b m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ConvAux.norm_TW0_term_le H b c ψ m)
    (ConvAux.summable_abs_mul_abs hH hb hc)
theorem norm_TW0_le {H : ℝ → ℝ} (hH : Adm H) {s : ℕ} {B : ℝ} {b : ℕ → ℝ} (hb : DB s B b)
    {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ‖TW0 H b c ψ‖ ≤ ∑' m : ℕ, |b m| * |H (c * m)| := by
  unfold TW0
  have hs := summable_TW0 hH hb hc ψ
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (fun m => ConvAux.norm_TW0_term_le H b c ψ m) hs
      (ConvAux.summable_abs_mul_abs hH hb hc))
theorem TW0_sum {H : ℝ → ℝ} (hH : Adm H) {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ)
    (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) {c : ℝ} (hc : 0 < c) {q : ℕ}
    (ψ : DirichletCharacter ℂ q) :
    TW0 H (fun m => ∑ i ∈ S, b i m) c ψ = ∑ i ∈ S, TW0 H (b i) c ψ := by
  unfold TW0
  have hs : ∀ i ∈ S, Summable fun m : ℕ => (b i m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ) := by
    intro i hi
    obtain ⟨s, B, hB⟩ := hb i hi
    exact (summable_TW0 hH hB hc ψ).of_norm
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun m => ?_
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
theorem TW0_smul (H : ℝ → ℝ) (b : ℕ → ℝ) (x : ℝ) (c : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    TW0 H (fun m => x * b m) c ψ = (x : ℂ) * TW0 H b c ψ := by
  unfold TW0
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  push_cast
  ring
theorem TW0_dconv {H : ℝ → ℝ} (hH : Adm H) {s t : ℕ} {B B' : ℝ} {α β : ℕ → ℝ} (hα : DB s B α)
    (hβ : DB t B' β) {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    Summable (fun p : ℕ × ℕ => |α p.1| * |β p.2| * |H (c * p.1 * p.2)|) ∧
    TW0 H (dconv α β) c ψ = ∑' p : ℕ × ℕ,
      (α p.1 : ℂ) * (β p.2 : ℂ) * ψ (p.1 : ZMod q) * ψ (p.2 : ZMod q) * (H (c * p.1 * p.2) : ℂ) := by
  have hα0 : α 0 = 0 := hα.zero
  have hβ0 : β 0 = 0 := hβ.zero
  obtain ⟨C, hC⟩ := hH.decay 2
  have sα := hα.summable_decay (c := 1) one_pos
  have sβ := hβ.summable_decay (c := 1) one_pos
  have sprod := (sα.mul_of_nonneg sβ (fun n => by positivity) (fun n => by positivity)).mul_left
    (16 * |C| / c ^ 2)
  have hsum : Summable (fun p : ℕ × ℕ => |α p.1| * |β p.2| * |H (c * p.1 * p.2)|) := by
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) sprod
    obtain ⟨d, e⟩ := p
    simp only
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hα0, abs_zero, zero_mul, zero_mul]
      positivity
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [hβ0, abs_zero, mul_zero, zero_mul]
      positivity
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hx : 0 ≤ c * d * e := by positivity
    have hu : (0 : ℝ) < (1 + c * d * e) ^ 2 := by positivity
    have hv : (0 : ℝ) < c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2) := by positivity
    have h5 : (1 + 1 * (d : ℝ)) * (1 + 1 * (e : ℝ)) ≤ 4 * ((d : ℝ) * e) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr he1)]
    have h4 : c * ((1 + 1 * (d : ℝ)) * (1 + 1 * (e : ℝ))) ≤ 4 * (1 + c * d * e) := by
      have h6 := mul_le_mul_of_nonneg_left h5 hc.le
      have h7 : c * (4 * ((d : ℝ) * e)) = 4 * (c * d * e) := by ring
      linarith
    have hvu : c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2)
        ≤ 16 * (1 + c * d * e) ^ 2 := by
      have h8 := pow_le_pow_left₀ (by positivity) h4 2
      calc c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2)
          = (c * ((1 + 1 * (d : ℝ)) * (1 + 1 * (e : ℝ)))) ^ 2 := by ring
        _ ≤ (4 * (1 + c * d * e)) ^ 2 := h8
        _ = 16 * (1 + c * d * e) ^ 2 := by ring
    have hH' : |H (c * d * e)|
        ≤ 16 * |C| / (c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2)) := by
      refine (hC _ hx).trans ((div_le_div_of_nonneg_right (le_abs_self C) hu.le).trans ?_)
      rw [div_le_div_iff₀ hu hv]
      calc |C| * (c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2))
          ≤ |C| * (16 * (1 + c * d * e) ^ 2) := mul_le_mul_of_nonneg_left hvu (abs_nonneg C)
        _ = 16 * |C| * (1 + c * d * e) ^ 2 := by ring
    calc |α d| * |β e| * |H (c * d * e)|
        ≤ |α d| * |β e|
            * (16 * |C| / (c ^ 2 * ((1 + 1 * (d : ℝ)) ^ 2 * (1 + 1 * (e : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left hH' (by positivity)
      _ = 16 * |C| / c ^ 2 * (|α d| / (1 + 1 * (d : ℝ)) ^ 2 * (|β e| / (1 + 1 * (e : ℝ)) ^ 2)) := by
          field_simp
  refine ⟨hsum, ?_⟩
  set G : ℕ × ℕ → ℂ := fun p =>
    (α p.1 : ℂ) * (β p.2 : ℂ) * ψ (p.1 : ZMod q) * ψ (p.2 : ZMod q) * (H (c * p.1 * p.2) : ℂ)
    with hG
  have hGs : Summable G := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hsum
    rw [hG]
    simp only
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : ‖ψ (p.1 : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have h2 : ‖ψ (p.2 : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    calc |α p.1| * |β p.2| * ‖ψ (p.1 : ZMod q)‖ * ‖ψ (p.2 : ZMod q)‖ * |H (c * p.1 * p.2)|
        ≤ |α p.1| * |β p.2| * 1 * 1 * |H (c * p.1 * p.2)| := by gcongr
      _ = |α p.1| * |β p.2| * |H (c * p.1 * p.2)| := by ring
  have hfib := ConvAux.hasSum_fiber_finset hGs (fun p : ℕ × ℕ => p.1 * p.2)
    (fun n => n.divisorsAntidiagonal)
    (by
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal]
      refine ⟨rfl, fun h0 => hp ?_⟩
      rw [hG]
      simp only
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · rw [h, hα0]
        simp
      · rw [h, hβ0]
        simp)
    (fun n p hp => (Nat.mem_divisorsAntidiagonal.mp hp).1)
  rw [← hfib.tsum_eq]
  unfold TW0
  refine tsum_congr fun n => ?_
  unfold dconv
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  subst hpn
  have hcast : c * ((p.1 * p.2 : ℕ) : ℝ) = c * p.1 * p.2 := by
    push_cast
    ring
  have hψ : ψ ((p.1 * p.2 : ℕ) : ZMod q) = ψ (p.1 : ZMod q) * ψ (p.2 : ZMod q) := by
    rw [Nat.cast_mul, map_mul]
  rw [hG]
  simp only
  rw [hcast, hψ]
  ring
theorem P0_le_of_forall (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q ∈ Finset.Ioc Q (2 * Q), ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ M) :
    P0 H b r T Q ≤ 2 * (Q : ℝ) ^ 2 * M := by
  classical
  unfold P0
  have h2 : ∑ _q ∈ Finset.Ioc Q (2 * Q), 2 * (Q : ℝ) * M = 2 * (Q : ℝ) ^ 2 * M := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have h3 : 2 * Q - Q = Q := by omega
    rw [h3]
    ring
  rw [← h2]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hq
  have hqpos : 0 < q := by omega
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hcard := card_primitive_le q hqpos
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ψ hψ => h q hq ψ (Finset.mem_filter.mp hψ).2) (by positivity)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM)
    (by positivity)) ?_
  have h4 : (q : ℝ) / (Nat.totient q : ℝ) * ((Nat.totient q : ℝ) * M) = q * M := by
    field_simp
  rw [h4]
  have h5 : (q : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq2
  exact mul_le_mul_of_nonneg_right h5 hM
namespace ConvAux
theorem P0_sum_le {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {ι : Type*} (S : Finset ι)
    (b : ι → ℕ → ℝ) (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) {r : ℕ} (hr : 1 ≤ r)
    (Q : ℕ) : P0 H (fun m => ∑ i ∈ S, b i m) r T Q ≤ ∑ i ∈ S, P0 H (b i) r T Q := by
  unfold P0
  refine le_trans ?_ (le_of_eq Finset.sum_comm)
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (le_of_eq Finset.sum_comm)
  refine Finset.sum_le_sum fun ψ _ => ?_
  have hq0 : (0 : ℝ) < q := by
    have h1 := (Finset.mem_Ioc.mp hq).1
    exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : 0 < 2 * π / (q * r * T) := by positivity
  rw [TW0_sum hH S b hb hc ψ]
  exact norm_sum_le _ _
theorem P0_smul (H : ℝ → ℝ) (b : ℕ → ℝ) (x : ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) :
    P0 H (fun m => x * b m) r T Q = |x| * P0 H b r T Q := by
  unfold P0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : ∀ ψ : DirichletCharacter ℂ q,
      ‖TW0 H (fun m => x * b m) (2 * π / (q * r * T)) ψ‖
        = |x| * ‖TW0 H b (2 * π / (q * r * T)) ψ‖ := by
    intro ψ
    rw [TW0_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [h1]
  rw [← Finset.mul_sum]
  ring
end ConvAux
theorem LCB.mono {θ : ℝ} {H : ℝ → ℝ} {T : ℝ} {g₀ : ℕ} {b : ℕ → ℝ} {K K' : ℝ}
    (h : LCB θ H T g₀ b K) (hK : K ≤ K') (hT : 0 < T) : LCB θ H T g₀ b K' := by
  intro r Q hr hQ hgrQ
  refine le_trans (h r Q hr hQ hgrQ) (mul_le_mul_of_nonneg_right hK ?_)
  have : (0 : ℝ) ≤ (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by positivity
  positivity
theorem LCB.sum {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {g₀ : ℕ} {ι : Type*}
    (S : Finset ι) (b : ι → ℕ → ℝ) (K : ι → ℝ) (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i))
    (h : ∀ i ∈ S, LCB θ H T g₀ (b i) (K i)) :
    LCB θ H T g₀ (fun m => ∑ i ∈ S, b i m) (∑ i ∈ S, K i) := by
  intro r Q hr hQ hgrQ
  refine (ConvAux.P0_sum_le hH hT S b hb hr Q).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => h i hi r Q hr hQ hgrQ
theorem LCB.smul {θ : ℝ} {H : ℝ → ℝ} {T : ℝ} {g₀ : ℕ} {b : ℕ → ℝ} {K : ℝ}
    (h : LCB θ H T g₀ b K) (x : ℝ) : LCB θ H T g₀ (fun m => x * b m) (|x| * K) := by
  intro r Q hr hQ hgrQ
  rw [ConvAux.P0_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r Q hr hQ hgrQ) (abs_nonneg x)
theorem SCB.mono {θ : ℝ} {H : ℝ → ℝ} {T A : ℝ} {g₀ : ℕ} {b : ℕ → ℝ} {K K' : ℝ}
    (h : SCB θ H T A g₀ b K) (hK : K ≤ K') (hT : 0 < T) : SCB θ H T A g₀ b K' := by
  intro r q ψ hr hq hqA hg hψ
  refine le_trans (h r q ψ hr hq hqA hg hψ) (mul_le_mul_of_nonneg_right hK ?_)
  positivity
theorem SCB.sum {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T A : ℝ} (hT : 0 < T) {g₀ : ℕ} {ι : Type*}
    (S : Finset ι) (b : ι → ℕ → ℝ) (K : ι → ℝ) (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i))
    (h : ∀ i ∈ S, SCB θ H T A g₀ (b i) (K i)) :
    SCB θ H T A g₀ (fun m => ∑ i ∈ S, b i m) (∑ i ∈ S, K i) := by
  intro r q ψ hr hq hqA hg hψ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : 0 < 2 * π / (q * r * T) := by positivity
  rw [TW0_sum hH S b hb hc ψ, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i hi r q ψ hr hq hqA hg hψ)
end BHB.Arith
end
end Src_BHB_Arith_Conv
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
