/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part28
section Src_BHB_MainT1_Main
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MT
theorem weight_mul_Xk (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k = (μ k : ℝ) ^ 2 / φ k * (T / (2 * π)) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have hφ : (φ k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk
    exact this.ne'
  unfold Xk
  field_simp
theorem log_two_pi_mem : 0 ≤ Real.log (2 * π) ∧ Real.log (2 * π) ≤ 2 := by
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  constructor
  · exact Real.log_nonneg (by linarith)
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith
theorem lead_diff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (7 / 12)) - c1 θ * Real.log T ^ 2|
      ≤ 8 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  obtain ⟨hc0, hc2⟩ := log_two_pi_mem
  rw [log_ymol hT0, L0_eq hT0]
  set L := Real.log T with hLdef
  set c := Real.log (2 * π) with hcdef
  unfold c1
  have e : (L - c) ^ 2 / 2 + θ * L * (L - c) * (7 / 12) - (1 / 2 + 7 * θ / 12) * L ^ 2
      = c ^ 2 / 2 - c * L * (1 + 7 * θ / 12) := by ring
  rw [e, abs_le]
  have h1 : 0 ≤ c * L := mul_nonneg hc0 (by linarith)
  have h2 : c * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
  have h3 : c ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ c ^ 2 := sq_nonneg c
  have h5 : c * L * (1 + 7 * θ / 12) ≤ 2 * L * 2 := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  have h6 : 0 ≤ c * L * (1 + 7 * θ / 12) := mul_nonneg h1 (by positivity)
  constructor <;> nlinarith
theorem Main1_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨C₁, T₁, h1⟩ := Ik_asymp w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := sum_rho_le hθ hθ1
  obtain ⟨C₃, T₃, h3⟩ := sum_Wmain hθ hθ1
  refine ⟨(|C₁| * |C₂| + |w.kap1| * |C₃| + |w.kap1| * 8) / (2 * π),
    max (max T₁ T₂) (max T₃ (Real.exp 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp zero_le_one) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hTπ : 0 ≤ T / (2 * π) := by positivity
  rw [Main1_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ := w.kap1 with hκ
  set ly := Real.log (ymol θ T) with hly
  set L := Real.log T with hLdef
  set I0 := L0 T ^ 2 / 2 + ly * L0 T * (7 / 12) with hI0
  have hA : ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
    have hw := weight_mul_Xk T hk1
    have e1 : (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k
        = (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
          + κ * Wmain (L0 T) ly (Real.log k) * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by
      ring
    rw [e1, hw]
    ring
  have hsplit : (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k)
        - c1 θ * κ * T * L ^ 2 / (2 * π)
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0)
        + κ * (T / (2 * π)) * (I0 - c1 θ * L ^ 2) := by
    rw [hA]
    ring
  rw [hsplit]
  have hB1 : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
        * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
      ≤ |C₁| * |C₂| * (T / (2 * π)) * L := by
    have hterm : ∀ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
          * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
        ≤ |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
      have hw := weight_mul_Xk T hk1
      have ha0 : 0 ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) := by positivity
      have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
      have hρ : 0 ≤ rho θ T k := le_trans zero_le_one (one_le_rho hTone hk1)
      have hb := h1 T hT1 k hk
      have hb' : |Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k)|
          ≤ |C₁| * Xk T k * rho θ T k :=
        le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hρ)
      rw [abs_mul, abs_of_nonneg ha0]
      calc (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * |Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k)|
          ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * (|C₁| * Xk T k * rho θ T k) :=
            mul_le_mul_of_nonneg_left hb' ha0
        _ = |C₁| * rho θ T k * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by ring
        _ = |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
            rw [hw]
            ring
    have hsum := h2 T hT2
    have hC₁ : 0 ≤ |C₁| * (T / (2 * π)) := by positivity
    calc |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
        ≤ ∑ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange θ T, |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) :=
          Finset.sum_le_sum hterm
      _ = |C₁| * (T / (2 * π)) * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k := by
          rw [Finset.mul_sum]
      _ ≤ |C₁| * (T / (2 * π)) * (C₂ * L) := mul_le_mul_of_nonneg_left hsum hC₁
      _ ≤ |C₁| * (T / (2 * π)) * (|C₂| * L) := by
          apply mul_le_mul_of_nonneg_left _ hC₁
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ = |C₁| * |C₂| * (T / (2 * π)) * L := by ring
  have hB2 : |κ * (T / (2 * π))
        * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0)|
      ≤ |κ| * |C₃| * (T / (2 * π)) * L := by
    have hb := h3 T hT3
    have hb' : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |C₃| * L := le_trans hb (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π))
          * |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |κ| * (T / (2 * π)) * (|C₃| * L) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = |κ| * |C₃| * (T / (2 * π)) * L := by ring
  have hB3 : |κ * (T / (2 * π)) * (I0 - c1 θ * L ^ 2)| ≤ |κ| * 8 * (T / (2 * π)) * L := by
    have hb := lead_diff hθ hθ1 hTe
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π)) * |I0 - c1 θ * L ^ 2|
        ≤ |κ| * (T / (2 * π)) * (8 * L) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |κ| * 8 * (T / (2 * π)) * L := by ring
  have tri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by
          have := abs_add_le a b
          linarith
  refine le_trans (tri _ _ _) ?_
  have hfin : (|C₁| * |C₂| + |κ| * |C₃| + |κ| * 8) / (2 * π) * T * L
      = |C₁| * |C₂| * (T / (2 * π)) * L + |κ| * |C₃| * (T / (2 * π)) * L
        + |κ| * 8 * (T / (2 * π)) * L := by
    field_simp
  rw [hfin]
  exact add_le_add (add_le_add hB1 hB2) hB3
end BHB.MT
open BHB.MT in
theorem BHB.Main1_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ δ * T * Real.log T ^ 2 := by
  intro δ hδ
  obtain ⟨C₀, hM⟩ := mobiusHyp_of_RH hRH
  obtain ⟨C, T₁, hC⟩ := Main1_asymp_O w hθ (by linarith) hM
  refine ⟨max T₁ (Real.exp (max 1 (|C| / δ))), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (max 1 (|C| / δ)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : max 1 (|C| / δ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hL
  have hL2 : |C| ≤ δ * Real.log T := by
    have := le_trans (le_max_right _ _) hL
    rw [div_le_iff₀ hδ] at this
    linarith
  refine le_trans (hC T hT1) ?_
  have hTL : 0 ≤ T * Real.log T := mul_nonneg hT0.le (by linarith)
  calc C * T * Real.log T = C * (T * Real.log T) := by ring
    _ ≤ |C| * (T * Real.log T) := mul_le_mul_of_nonneg_right (le_abs_self C) hTL
    _ ≤ δ * Real.log T * (T * Real.log T) := mul_le_mul_of_nonneg_right hL2 hTL
    _ = δ * T * Real.log T ^ 2 := by ring
end
end Src_BHB_MainT1_Main
section Src_BHB_Partial2
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace BHB
structure Remaining2 : Prop where
  mM : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3
  mP : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(MainP w.h θ T).re - cP θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3
theorem remaining_of_remaining2 (hRH : RiemannHypothesis) (R : Remaining2) : Remaining where
  m1 := fun w _ hθ hθ' => Main1_asymp hRH w hθ hθ'
  m2 := fun w _ hθ hθ' => m2_of_parts (ne_of_gt hθ) (R.mM w hθ hθ') (R.mP w hθ hθ')
end BHB
end
end Src_BHB_Partial2
section Src_BHB_MainT2_Defs
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.Red
def Om0 (t : ℝ) : ℝ := (1 / 2) * Real.log (t ^ 2 + 1) - Real.log (2 * π)
theorem gammaBracket_eq (r : ℝ) : Zeta23.EF.gammaBracket r = Om0 r + TMA.Kernel.rho r := by
  unfold Om0 TMA.Kernel.rho
  ring
def H0 (w : Weight) (T t : ℝ) : ℝ := w.h (t / T) * Om0 t / (2 * π)
def Phi (w : Weight) (T s : ℝ) : ℝ :=
  w.h s * (Real.log (T / (2 * π)) + TMA.omegaT T s) / (2 * π)
def G0 (w : Weight) (T lam : ℝ) : ℂ :=
  ∫ t : ℝ, (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))
def dG0 (w : Weight) (T lam : ℝ) : ℂ :=
  ∫ t : ℝ, (-(I * (t : ℂ))) * (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))
structure HypW (F : ℝ → ℝ) (T K : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  bound_sq : ∀ t : ℝ, 0 ≤ t → |F t| ≤ K * (t / T) ^ 2
  bound : ∀ t : ℝ, 0 ≤ t → |F t| ≤ K / (1 + t / T) ^ 5
  dbound : ∀ t : ℝ, 0 ≤ t → |deriv F t| ≤ K / T / (1 + t / T) ^ 5
structure PairOK (T : ℝ) (a₁ q : ℕ) : Prop where
  ha : 1 ≤ a₁
  haT : (a₁ : ℝ) ≤ T
  hq : 1 ≤ q
  hqT : (q : ℝ) ≤ T
  cop : Nat.Coprime a₁ q
def stj (i : ℕ) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))
def Br (l a b : ℝ) : ℝ :=
  (a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0) - (l - a - b) ^ 3 / 6
    - 2 * stj 1 * (l - a - b) + 2 * stj 2
theorem Br_expand (l a b : ℝ) :
    Br l a b = l ^ 3 / 3 - (a + b) * l ^ 2 / 2 + a * b * l
      + (a ^ 3 / 6 + b ^ 3 / 6 - a ^ 2 * b / 2 - a * b ^ 2 / 2)
      + stj 0 * (l ^ 2 - l * (a + b) + 2 * a * b) - 2 * stj 1 * (l - a - b) + 2 * stj 2 := by
  unfold Br
  ring
def aOf (k₁ k₂ : ℕ) : ℕ := k₁ / Nat.gcd k₁ k₂
def qOf (k₁ k₂ : ℕ) : ℕ := k₂ / Nat.gcd k₁ k₂
def Jint (w : Weight) (T : ℝ) (a₁ q : ℕ) : ℝ :=
  ∫ t : ℝ, H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)
def Jp (F : ℝ → ℝ) (a₁ q : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)
def M2pred (w : Weight) (θ T : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Jint w T (aOf k₁ k₂) (qOf k₁ k₂)
def BrSum (θ T l : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Br l (Real.log (qOf k₁ k₂)) (Real.log (aOf k₁ k₂))
def M2tr0 (w : Weight) (θ T : ℝ) : ℝ :=
  ∫ r : ℝ, H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
def Am (k₁ k₂ m : ℕ) : ℝ := (m : ℝ) * k₁ / k₂
def T1 (w : Weight) (T : ℝ) (k₁ k₂ m n : ℕ) : ℂ :=
  ((dco (Xtr T) m * dco (Xtr T) n / Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂)) : ℝ) : ℂ)
    * G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))
def MM0 (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) : ℂ :=
  ∑ m ∈ Mrange (Xtr T), ∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n
def T2 (w : Weight) (T : ℝ) (k₁ k₂ m : ℕ) (n : ℤ) : ℂ :=
  ((dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      / ((k₂ : ℝ) * Am k₁ k₂ m) : ℝ) : ℂ)
    * G0 w T ((Am k₁ k₂ m - (n : ℝ)) / Am k₁ k₂ m)
def Ut (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) : ℂ :=
  ∑ m ∈ Mrange (Xtr T), ∑' n : ℤ, T2 w T k₁ k₂ m n
def al (c x : ℝ) : ℝ := Real.log x * (Real.log x + c)
def Vsum (w : Weight) (T β : ℝ) : ℂ :=
  ∑' m : ℕ, ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
    * (H0 w T (2 * π * β * m * j) : ℂ)
def vterm (F : ℝ → ℝ) (β c : ℝ) (m j : ℕ) : ℂ :=
  (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (F (2 * π * β * m * j) : ℂ)
def Vp (F : ℝ → ℝ) (β c : ℝ) : ℂ := ∑' m : ℕ, ∑' j : ℕ, vterm F β c m j
def rowS (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) : ℂ := ∑' i : ℕ, vterm F β c m (m + 1 + i)
def colS (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) : ℂ := ∑' i : ℕ, vterm F β c (j + 1 + i) j
def diagS (F : ℝ → ℝ) (β c : ℝ) : ℂ := ∑' m : ℕ, vterm F β c m m
def wfun (W β T x : ℝ) : ℝ := W / (1 + β * x ^ 2 / T)
def I1 (F : ℝ → ℝ) (a₁ q : ℕ) (c : ℝ) : ℝ :=
  ∑' n : ℕ, al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)
def I2 (F : ℝ → ℝ) (a₁ q : ℕ) (c : ℝ) : ℝ :=
  ∑' n : ℕ, ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)
def Qsum (a₁ q : ℕ) (c t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
    (1 / (n : ℝ)) * (al c ((q : ℝ) * n) + al c (t / (2 * π * a₁ * n)))
theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith
end BHB.M2
end
end Src_BHB_MainT2_Defs
section Src_BHB_MainT2_WeightReg
open MeasureTheory Complex Filter
open scoped BigOperators Real SchwartzMap
noncomputable section
namespace BHB.M2
theorem weight_contDiff (w : Weight) (n : ℕ) : ContDiff ℝ n w.h :=
  BHB.Arith.WeightAux.weight_contDiff w n
namespace WR
theorem iteratedDeriv_re_schwartz (n : ℕ) : ∀ F : 𝓢(ℝ, ℂ),
    iteratedDeriv n (fun x : ℝ => (F x).re)
      = fun x : ℝ => (((SchwartzMap.derivCLM ℝ ℂ)^[n] F) x).re := by
  induction n with
  | zero =>
    intro F
    rw [iteratedDeriv_zero]
    rfl
  | succ n ih =>
    intro F
    rw [iteratedDeriv_succ']
    have e : deriv (fun x : ℝ => (F x).re)
        = fun x : ℝ => ((SchwartzMap.derivCLM ℝ ℂ F) x).re :=
      funext fun x => (BHB.Arith.WeightAux.schwartz_re_hasDerivAt F x).deriv
    rw [e, ih (SchwartzMap.derivCLM ℝ ℂ F), Function.iterate_succ_apply]
end WR
theorem weight_iteratedDeriv_decay (w : Weight) (n K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n w.h x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := BHB.Arith.WeightAux.weight_eq_re w
  obtain ⟨C, hC0, hC⟩ :=
    BHB.Arith.WeightAux.schwartz_decay ((SchwartzMap.derivCLM ℝ ℂ)^[n] H) K
  refine ⟨C, hC0, fun x => ?_⟩
  rw [hH, WR.iteratedDeriv_re_schwartz n H]
  exact (Complex.abs_re_le_norm _).trans (hC x)
theorem deriv_weight_zero (w : Weight) : deriv w.h 0 = 0 := by
  have hmin : IsLocalMin w.h 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [w.h_zero]
    exact w.h_nonneg x
  exact hmin.deriv_eq_zero
theorem weight_taylor (w : Weight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |w.h s| ≤ M * s ^ 2 ∧ |deriv w.h s| ≤ M * |s| := by
  obtain ⟨M, hM0, hM⟩ := weight_iteratedDeriv_decay w 2 0
  have hM' : ∀ x, |deriv (deriv w.h) x| ≤ M := fun x => by
    have h := hM x
    rwa [pow_zero, div_one, iteratedDeriv_succ, iteratedDeriv_one] at h
  have hc : ContDiff ℝ 2 w.h := weight_contDiff w 2
  have hd0 : Differentiable ℝ w.h := hc.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv w.h) := by
    have h : ContDiff ℝ (1 + 1) w.h := by
      norm_num
      exact hc
    exact h.deriv'
  have hd1 : Differentiable ℝ (deriv w.h) := hc1.differentiable (by norm_num)
  have hb1 : ∀ s : ℝ, |deriv w.h s| ≤ M * |s| := by
    intro s
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv w.h)
      (f' := deriv (deriv w.h)) (s := Set.univ) (C := M)
      (fun t _ => (hd1 t).hasDerivAt.hasDerivWithinAt) (fun t _ => hM' t) convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    rw [deriv_weight_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  refine ⟨M, hM0, fun s => ⟨?_, hb1 s⟩⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w.h)
    (f' := deriv w.h) (s := Metric.closedBall (0 : ℝ) |s|) (C := M * |s|)
    (fun t _ => (hd0 t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
      exact (hb1 t).trans (mul_le_mul_of_nonneg_left ht hM0))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg s))
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  rw [w.h_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have e : M * |s| * |s| = M * s ^ 2 := by
    rw [mul_assoc, ← pow_two, sq_abs]
  rw [e] at h
  exact h
theorem weight_bounds (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
    |w.h s| ≤ M * min (s ^ 2) (1 / (1 + |s|) ^ 6) ∧
    |deriv w.h s| ≤ M * min |s| (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 2 w.h s| ≤ M / (1 + |s|) ^ 6 ∧
    |iteratedDeriv 3 w.h s| ≤ M / (1 + |s|) ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := weight_taylor w
  obtain ⟨C0, hC00, hC0⟩ := weight_iteratedDeriv_decay w 0 6
  obtain ⟨C1, hC10, hC1⟩ := weight_iteratedDeriv_decay w 1 6
  obtain ⟨C2, hC20, hC2⟩ := weight_iteratedDeriv_decay w 2 6
  obtain ⟨C3, hC30, hC3⟩ := weight_iteratedDeriv_decay w 3 6
  have hN0 : 0 ≤ M + C0 + C1 + C2 + C3 := by positivity
  refine ⟨M + C0 + C1 + C2 + C3, hN0, fun s => ?_⟩
  have hu : (0 : ℝ) < (1 + |s|) ^ 6 := by positivity
  have h0 := hC0 s
  rw [iteratedDeriv_zero] at h0
  have h1 := hC1 s
  rw [iteratedDeriv_one] at h1
  have hMN : M ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h0N : C0 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h1N : C1 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h2N : C2 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h3N : C3 ≤ M + C0 + C1 + C2 + C3 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hN0, mul_one_div]
    exact le_min ((hM s).1.trans (mul_le_mul_of_nonneg_right hMN (sq_nonneg s)))
      (h0.trans (div_le_div_of_nonneg_right h0N hu.le))
  · rw [mul_min_of_nonneg _ _ hN0, mul_one_div]
    exact le_min ((hM s).2.trans (mul_le_mul_of_nonneg_right hMN (abs_nonneg s)))
      (h1.trans (div_le_div_of_nonneg_right h1N hu.le))
  · exact (hC2 s).trans (div_le_div_of_nonneg_right h2N hu.le)
  · exact (hC3 s).trans (div_le_div_of_nonneg_right h3N hu.le)
end BHB.M2
end
end Src_BHB_MainT2_WeightReg
section Src_BHB_MainT2_H0Bounds
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
theorem H0_zero (w : Weight) (T : ℝ) : H0 w T 0 = 0 := by
  unfold H0
  rw [zero_div, w.h_zero]
  ring
theorem contDiff_Om0 (n : ℕ) : ContDiff ℝ n Om0 := by
  have h1 : ContDiff ℝ n (fun t : ℝ => t ^ 2 + 1) := by fun_prop
  have h2 : ContDiff ℝ n (fun t : ℝ => Real.log (t ^ 2 + 1)) :=
    h1.log (fun t => by positivity)
  exact (contDiff_const.mul h2).sub contDiff_const
theorem hasDerivAt_Om0 (t : ℝ) : HasDerivAt Om0 (t / (t ^ 2 + 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const 1)
  have h2 := h1.log (by positivity : t ^ 2 + 1 ≠ 0)
  have h3 := (h2.const_mul (1 / 2 : ℝ)).sub_const (Real.log (2 * π))
  refine h3.congr_deriv ?_
  field_simp
theorem contDiff_H0 (w : Weight) (T : ℝ) (n : ℕ) : ContDiff ℝ n (H0 w T) := by
  have h1 : ContDiff ℝ n (fun t : ℝ => w.h (t / T)) :=
    (weight_contDiff w n).comp (contDiff_id.div_const T)
  exact (h1.mul (contDiff_Om0 n)).div_const (2 * π)
theorem continuous_H0 (w : Weight) (T : ℝ) : Continuous (H0 w T) :=
  (contDiff_H0 w T 0).continuous
theorem abs_Om0_le {T : ℝ} (hT : 4 ≤ T) (t : ℝ) :
    |Om0 t| ≤ Real.log T + Real.log (2 + |t| / T) := by
  have hT0 : 0 < T := by linarith
  have h2pi : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hsum : Real.log T + Real.log (2 + |t| / T) = Real.log (2 * T + |t|) := by
    rw [← Real.log_mul hT0.ne' (by positivity)]
    congr 1
    field_simp
  rw [hsum]
  have hlog0 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have hup : (1 / 2) * Real.log (t ^ 2 + 1) ≤ Real.log (1 + |t|) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < t ^ 2 + 1)
      (by nlinarith [abs_nonneg t, sq_abs t] : t ^ 2 + 1 ≤ (1 + |t|) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h1 : Real.log (1 + |t|) ≤ Real.log (2 * T + |t|) :=
    Real.log_le_log (by positivity) (by linarith)
  have h8 : Real.log (2 * π) ≤ Real.log (2 * T + |t|) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four, abs_nonneg t])
  unfold Om0
  rw [abs_le]
  constructor <;> linarith
namespace HB
theorem abs_Om0_le_mul {T : ℝ} (hT : 4 ≤ T) (t : ℝ) :
    |Om0 t| ≤ 2 * Real.log T * (1 + |t| / T) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have h1 := abs_Om0_le hT t
  have h2 : Real.log (2 + |t| / T) ≤ 1 + |t| / T := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + |t| / T)
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hL) hx0]
theorem hasDerivAt_H0 (w : Weight) (T t : ℝ) :
    HasDerivAt (H0 w T)
      ((deriv w.h (t / T) * (1 / T) * Om0 t + w.h (t / T) * (t / (t ^ 2 + 1))) / (2 * π)) t := by
  have hh : HasDerivAt w.h (deriv w.h (t / T)) (t / T) :=
    ((weight_contDiff w 1).differentiable (by norm_num) (t / T)).hasDerivAt
  have hd : HasDerivAt (fun x : ℝ => x / T) (1 / T) t := (hasDerivAt_id t).div_const T
  have hc : HasDerivAt (fun x : ℝ => w.h (x / T)) (deriv w.h (t / T) * (1 / T)) t :=
    hh.comp t hd
  exact (hc.mul (hasDerivAt_Om0 t)).div_const (2 * π)
theorem h_mul_le {M T : ℝ} (hT : 0 < T) (hM : 0 ≤ M) {v t : ℝ}
    (h1 : |v| ≤ M * (t / T) ^ 2) (h2 : |v| ≤ M / (1 + |t| / T) ^ 6) :
    |v| * (|t| / (t ^ 2 + 1)) ≤ 32 * M / T / (1 + |t| / T) ^ 5 := by
  have hx0 : 0 ≤ |t| / T := by positivity
  rcases le_total (|t| / T) 1 with hx1 | hx1
  · have e1 : |v| * (|t| / (t ^ 2 + 1)) ≤ M / T := by
      have e3 : t ^ 2 / (t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc |v| * (|t| / (t ^ 2 + 1)) ≤ M * (t / T) ^ 2 * (|t| / (t ^ 2 + 1)) := by gcongr
        _ = M / T * (t ^ 2 / (t ^ 2 + 1)) * (|t| / T) := by field_simp
        _ ≤ M / T * 1 * 1 := by gcongr
        _ = M / T := by ring
    have e2 : (1 + |t| / T) ^ 5 ≤ 32 := by
      calc (1 + |t| / T) ^ 5 ≤ (1 + 1) ^ 5 := by gcongr
        _ = 32 := by norm_num
    rw [le_div_iff₀ (by positivity)]
    have hMT : 0 ≤ M / T := by positivity
    calc |v| * (|t| / (t ^ 2 + 1)) * (1 + |t| / T) ^ 5 ≤ M / T * 32 := by gcongr
      _ = 32 * M / T := by ring
  · have ht : T ≤ |t| := by rwa [le_div_iff₀ hT, one_mul] at hx1
    have ht0 : 0 < |t| := lt_of_lt_of_le hT ht
    have e1 : |t| / (t ^ 2 + 1) ≤ 1 / T := by
      rw [div_le_div_iff₀ (by positivity) hT]
      nlinarith [sq_abs t]
    have e2 : M / (1 + |t| / T) ^ 6 ≤ M / (1 + |t| / T) ^ 5 := by
      gcongr
      · linarith
      · norm_num
    calc |v| * (|t| / (t ^ 2 + 1)) ≤ M / (1 + |t| / T) ^ 5 * (1 / T) := by
          gcongr
          exact h2.trans e2
      _ = 1 * M / T / (1 + |t| / T) ^ 5 := by ring
      _ ≤ 32 * M / T / (1 + |t| / T) ^ 5 := by gcongr; norm_num
end HB
theorem H0_decay (w : Weight) (N : ℕ) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |H0 w T t| ≤ C * Real.log T / (1 + |t| / T) ^ N := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (N + 1)
  refine ⟨C, 4, hC0, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have h1 := hC (t / T)
  rw [habs] at h1
  have h2 := HB.abs_Om0_le_mul hT t
  unfold H0
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |w.h (t / T)| * |Om0 t| * (1 + |t| / T) ^ N
      ≤ C / (1 + |t| / T) ^ (N + 1) * (2 * Real.log T * (1 + |t| / T)) * (1 + |t| / T) ^ N := by
        gcongr
    _ = C * Real.log T * 2 := by
        rw [pow_succ]
        field_simp
    _ ≤ C * Real.log T * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]
theorem H0_le_sq (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |H0 w T t| ≤ C * Real.log T * (t / T) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨M, 4, hM0, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have hsq : (t / T) ^ 2 = (|t| / T) ^ 2 := by rw [← habs, sq_abs]
  have h1 : |w.h (t / T)| ≤ M * (|t| / T) ^ 2 := by
    rw [← hsq]
    exact (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
  have h1' : |w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h2 := HB.abs_Om0_le_mul hT t
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  unfold H0
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_iff₀ (by positivity), hsq]
  rcases le_total (|t| / T) 1 with hx1 | hx1
  · have h2' : |Om0 t| ≤ 2 * Real.log T * (1 + 1) := h2.trans (by gcongr)
    calc |w.h (t / T)| * |Om0 t|
        ≤ M * (|t| / T) ^ 2 * (2 * Real.log T * (1 + 1)) := by
          gcongr
      _ = M * Real.log T * (|t| / T) ^ 2 * 4 := by ring
      _ ≤ M * Real.log T * (|t| / T) ^ 2 * (2 * π) := by
          gcongr
          linarith
  · have e5 : (1 : ℝ) ≤ (1 + |t| / T) ^ 5 := one_le_pow₀ (by linarith)
    have e6 : (1 : ℝ) ≤ (|t| / T) ^ 2 := one_le_pow₀ hx1
    calc |w.h (t / T)| * |Om0 t|
        ≤ M / (1 + |t| / T) ^ 6 * (2 * Real.log T * (1 + |t| / T)) := by
          gcongr
      _ = M * Real.log T * 2 / (1 + |t| / T) ^ 5 := by
          field_simp
      _ ≤ M * Real.log T * 2 / 1 := by
          gcongr
      _ = M * Real.log T * 1 * 2 := by ring
      _ ≤ M * Real.log T * (|t| / T) ^ 2 * (2 * π) := by
          gcongr
          linarith
theorem deriv_H0_le (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |deriv (H0 w T) t| ≤ C * Real.log T / T / (1 + |t| / T) ^ 5 := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨6 * M, 4, by positivity, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have hsq : (t / T) ^ 2 = (|t| / T) ^ 2 := by rw [← habs, sq_abs]
  have h1 : |w.h (t / T)| ≤ M * (t / T) ^ 2 :=
    (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
  have h1' : |w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h3 : |deriv w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h2 := HB.abs_Om0_le_mul hT t
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsecond := HB.h_mul_le hT0 hM0 h1 h1'
  rw [(HB.hasDerivAt_H0 w T t).deriv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_iff₀ (by positivity)]
  have hfirst : |deriv w.h (t / T) * (1 / T) * Om0 t|
      ≤ 2 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    calc |deriv w.h (t / T)| * (1 / T) * |Om0 t|
        ≤ M / (1 + |t| / T) ^ 6 * (1 / T) * (2 * Real.log T * (1 + |t| / T)) := by
          gcongr
      _ = 2 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
          field_simp
  have hsecond' : |w.h (t / T) * (t / (t ^ 2 + 1))| ≤ 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 + 1)]
    refine hsecond.trans ?_
    have : 32 * M / T / (1 + |t| / T) ^ 5 * 1 ≤ 32 * M / T / (1 + |t| / T) ^ 5 * Real.log T := by
      gcongr
    calc 32 * M / T / (1 + |t| / T) ^ 5 = 32 * M / T / (1 + |t| / T) ^ 5 * 1 := by ring
      _ ≤ 32 * M / T / (1 + |t| / T) ^ 5 * Real.log T := this
      _ = 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by ring
  calc |deriv w.h (t / T) * (1 / T) * Om0 t + w.h (t / T) * (t / (t ^ 2 + 1))|
      ≤ 2 * M * Real.log T / T / (1 + |t| / T) ^ 5
        + 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := (abs_add_le _ _).trans (add_le_add hfirst hsecond')
    _ = M * Real.log T / T / (1 + |t| / T) ^ 5 * 34 := by ring
    _ ≤ M * Real.log T / T / (1 + |t| / T) ^ 5 * (6 * (2 * π)) := by
        gcongr
        linarith
    _ = 6 * M * Real.log T / T / (1 + |t| / T) ^ 5 * (2 * π) := by ring
theorem hypW_H0 (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
    HypW (H0 w T) T (C * Real.log T) ∧ HypW (fun t : ℝ => H0 w T (-t)) T (C * Real.log T) := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_le_sq w
  obtain ⟨C₂, T₂, hC₂, h₂⟩ := H0_decay w 5
  obtain ⟨C₃, T₃, hC₃, h₃⟩ := deriv_H0_le w
  refine ⟨C₁ + C₂ + C₃, max 4 (max T₁ (max T₂ T₃)), by positivity, fun T hT => ?_⟩
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT2 : T₂ ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
  have hT3 : T₃ ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log (by linarith))
  have b1 : ∀ t : ℝ, |H0 w T t| ≤ (C₁ + C₂ + C₃) * Real.log T * (t / T) ^ 2 := fun t =>
    (h₁ T hT1 t).trans (by gcongr; linarith)
  have b2 : ∀ t : ℝ, |H0 w T t| ≤ (C₁ + C₂ + C₃) * Real.log T / (1 + |t| / T) ^ 5 := fun t =>
    (h₂ T hT2 t).trans (by gcongr; linarith)
  have b3 : ∀ t : ℝ, |deriv (H0 w T) t|
      ≤ (C₁ + C₂ + C₃) * Real.log T / T / (1 + |t| / T) ^ 5 := fun t =>
    (h₃ T hT3 t).trans (by gcongr; linarith)
  constructor
  · refine ⟨contDiff_H0 w T 1, fun t _ => b1 t, fun t ht => ?_, fun t ht => ?_⟩
    · have := b2 t
      rwa [abs_of_nonneg ht] at this
    · have := b3 t
      rwa [abs_of_nonneg ht] at this
  · have hd : ∀ t : ℝ, deriv (fun t : ℝ => H0 w T (-t)) t = -deriv (H0 w T) (-t) := fun t => by
      have h := (HB.hasDerivAt_H0 w T (-t)).comp t (hasDerivAt_neg t)
      have h' : HasDerivAt (fun t : ℝ => H0 w T (-t)) (-deriv (H0 w T) (-t)) t := by
        rw [(HB.hasDerivAt_H0 w T (-t)).deriv]
        refine h.congr_deriv ?_
        ring
      exact h'.deriv
    refine ⟨(contDiff_H0 w T 1).comp contDiff_neg, fun t _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := b1 (-t)
      rwa [neg_div, neg_sq] at this
    · have := b2 (-t)
      rwa [abs_neg, abs_of_nonneg ht] at this
    · have := b3 (-t)
      rw [abs_neg, abs_of_nonneg ht] at this
      rwa [hd, abs_neg]
namespace HB
theorem log_two_pi_pos : 0 < Real.log (2 * π) :=
  Real.log_pos (by linarith [Real.pi_gt_three])
theorem log_two_pi_le : Real.log (2 * π) ≤ 7 := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * π)
  linarith [Real.pi_le_four]
theorem abs_le_exp_abs_log {s : ℝ} (hs : s ≠ 0) : |s| ≤ Real.exp |Real.log s| := by
  calc |s| = Real.exp (Real.log |s|) := (Real.exp_log (abs_pos.2 hs)).symm
    _ ≤ Real.exp |Real.log s| := Real.exp_le_exp.2 (by rw [Real.log_abs]; exact le_abs_self _)
theorem one_add_abs_log_pow_le (p : ℕ) {s : ℝ} (hs : s ≠ 0) :
    (1 + |Real.log s|) ^ p ≤ (p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹) := by
  have hpos : 0 < |s| := abs_pos.2 hs
  have h0 : (0 : ℝ) ≤ 1 + |Real.log s| := by positivity
  have h1 := Real.pow_div_factorial_le_exp (1 + |Real.log s|) h0 p
  have h2 : Real.exp |Real.log s| ≤ |s| + |s|⁻¹ := by
    rcases abs_choice (Real.log s) with h | h
    · rw [h, ← Real.log_abs, Real.exp_log hpos]
      linarith [inv_pos.2 hpos]
    · rw [h, ← Real.log_abs, Real.exp_neg, Real.exp_log hpos]
      linarith
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hf, Real.exp_add] at h1
  calc (1 + |Real.log s|) ^ p ≤ Real.exp 1 * Real.exp |Real.log s| * p.factorial := h1
    _ ≤ Real.exp 1 * (|s| + |s|⁻¹) * p.factorial := by gcongr
    _ = (p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹) := by ring
theorem h_log_le (w : Weight) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, w.h s * (1 + |Real.log s|) ^ p ≤ C * (1 + s ^ 2)⁻¹ := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨4 * M * ((p.factorial : ℝ) * Real.exp 1), by positivity, fun s => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · rw [w.h_zero, zero_mul]
    positivity
  have hpos : 0 < |s| := abs_pos.2 hs
  have hh0 := w.h_nonneg s
  have h1 : w.h s ≤ M * |s| ^ 2 := by
    have := (hM s).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
    rwa [abs_of_nonneg hh0, ← sq_abs] at this
  have h2 : w.h s ≤ M / (1 + |s|) ^ 6 := by
    have := (hM s).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [abs_of_nonneg hh0, mul_one_div] at this
  have hkey : w.h s * (|s| + |s|⁻¹) ≤ 4 * M * (1 + s ^ 2)⁻¹ := by
    rw [← sq_abs s]
    rcases le_total |s| 1 with hx1 | hx1
    · have e1 : w.h s * (|s| + |s|⁻¹) ≤ 2 * M := by
        have e3 : |s| ^ 3 ≤ 1 := pow_le_one₀ hpos.le hx1
        calc w.h s * (|s| + |s|⁻¹) ≤ M * |s| ^ 2 * (|s| + |s|⁻¹) := by gcongr
          _ = M * (|s| ^ 3 + |s|) := by field_simp
          _ ≤ M * (1 + 1) := by gcongr
          _ = 2 * M := by ring
      have e2 : (2 : ℝ)⁻¹ ≤ (1 + |s| ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith
      calc w.h s * (|s| + |s|⁻¹) ≤ 2 * M := e1
        _ = 4 * M * 2⁻¹ := by ring
        _ ≤ 4 * M * (1 + |s| ^ 2)⁻¹ := by gcongr
    · have e0 : |s|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have e1 : w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 5 := by
        calc w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 6 * (|s| + 1) := by gcongr
          _ = M / (1 + |s|) ^ 5 := by
              field_simp
              ring
      have e2 : 1 + |s| ^ 2 ≤ (1 + |s|) ^ 5 := by
        calc 1 + |s| ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith
          _ ≤ (1 + |s|) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 5 := e1
        _ ≤ M / (1 + |s| ^ 2) := by gcongr
        _ = 1 * M * (1 + |s| ^ 2)⁻¹ := by ring
        _ ≤ 4 * M * (1 + |s| ^ 2)⁻¹ := by gcongr; norm_num
  calc w.h s * (1 + |Real.log s|) ^ p
      ≤ w.h s * ((p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹)) := by
        gcongr
        exact one_add_abs_log_pow_le p hs
    _ = (p.factorial : ℝ) * Real.exp 1 * (w.h s * (|s| + |s|⁻¹)) := by ring
    _ ≤ (p.factorial : ℝ) * Real.exp 1 * (4 * M * (1 + s ^ 2)⁻¹) := by gcongr
    _ = 4 * M * ((p.factorial : ℝ) * Real.exp 1) * (1 + s ^ 2)⁻¹ := by ring
end HB
theorem integrable_h_log (w : Weight) (p : ℕ) :
    Integrable (fun s : ℝ => w.h s * (1 + |Real.log s|) ^ p) := by
  obtain ⟨C, hC0, hC⟩ := HB.h_log_le w p
  have hm : Measurable (fun s : ℝ => w.h s * (1 + |Real.log s|) ^ p) :=
    w.h_cont.measurable.mul
      ((measurable_const.add (continuous_abs.measurable.comp Real.measurable_log)).pow_const p)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w.h_nonneg s) (by positivity))]
  exact hC s
theorem abs_omegaT_le_log {T : ℝ} (hT : 1 ≤ T) {s : ℝ} (hs : s ≠ 0) :
    |TMA.omegaT T s| ≤ 1 + |Real.log s| := by
  have hpos : 0 < |s| := abs_pos.2 hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hT2 : 1 / T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hT2' : 0 < 1 / T ^ 2 := by positivity
  have hlow : 2 * Real.log s ≤ Real.log (s ^ 2 + 1 / T ^ 2) := by
    have := Real.log_le_log hs2 (by linarith : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hup : Real.log (s ^ 2 + 1 / T ^ 2) ≤ 2 + 2 * |Real.log s| := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have ha := HB.abs_le_exp_abs_log hs
    have hb : 1 ≤ Real.exp |Real.log s| := Real.one_le_exp (abs_nonneg _)
    have he : 2 ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hexp : Real.exp (2 + 2 * |Real.log s|) = Real.exp 2 * Real.exp |Real.log s| ^ 2 := by
      rw [Real.exp_add, two_mul, Real.exp_add, sq]
    rw [hexp]
    have hsq : s ^ 2 ≤ Real.exp |Real.log s| ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h1 : 1 ≤ Real.exp |Real.log s| ^ 2 := one_le_pow₀ hb
    nlinarith
  unfold TMA.omegaT
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log s)
    linarith
  · linarith [abs_nonneg (Real.log s)]
namespace HB
theorem integral_scale {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    ∫ t : ℝ, g t = T * ∫ s : ℝ, g (T * s) := by
  rw [MeasureTheory.Measure.integral_comp_mul_left g T, abs_of_pos (inv_pos.2 hT), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
theorem Om0_scale {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Om0 (T * s) = Real.log T + (TMA.omegaT T s - Real.log (2 * π)) := by
  unfold Om0 TMA.omegaT
  have h1 : (T * s) ^ 2 + 1 = T ^ 2 * (s ^ 2 + 1 / T ^ 2) := by field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring
theorem log_scale {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ≠ 0) :
    Real.log (|T * s| / (2 * π)) = Real.log T + (Real.log s - Real.log (2 * π)) := by
  rw [abs_mul, abs_of_pos hT, Real.log_div (by positivity) (by positivity),
    Real.log_mul hT.ne' (abs_ne_zero.2 hs), Real.log_abs]
  ring
theorem H0_scale (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    H0 w T (T * s) = w.h s * Om0 (T * s) / (2 * π) := by
  unfold H0
  rw [mul_div_cancel_left₀ s hT.ne']
theorem log_one_add_abs_le (s : ℝ) : Real.log (1 + |s|) ≤ 1 + |Real.log s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have ha := abs_le_exp_abs_log hs
  have hb : 1 ≤ Real.exp |Real.log s| := Real.one_le_exp (abs_nonneg _)
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith
theorem abs_Om0_scale_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |Om0 (T * s)| ≤ (Real.log (1 + T) + 8) * (1 + |Real.log s|) := by
  have hlT : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have h0 : 0 ≤ Real.log ((T * s) ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (T * s)])
  have h1 : (1 / 2) * Real.log ((T * s) ^ 2 + 1) ≤ Real.log (1 + |T * s|) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (T * s) ^ 2 + 1)
      (by nlinarith [abs_nonneg (T * s), sq_abs (T * s)] :
        (T * s) ^ 2 + 1 ≤ (1 + |T * s|) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h2 : Real.log (1 + |T * s|) ≤ Real.log (1 + T) + Real.log (1 + |s|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [abs_mul, abs_of_pos hT]
    nlinarith [abs_nonneg s]
  have h3 := log_one_add_abs_le s
  have h4 := log_two_pi_le
  have h5 := log_two_pi_pos
  have hu : 0 ≤ |Real.log s| := abs_nonneg _
  have hprod := mul_nonneg hlT hu
  have e : (Real.log (1 + T) + 8) * (1 + |Real.log s|)
      = Real.log (1 + T) + Real.log (1 + T) * |Real.log s| + 8 + 8 * |Real.log s| := by ring
  unfold Om0
  rw [e, abs_le]
  constructor <;> linarith
theorem abs_log_scale_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |Real.log (|T * s| / (2 * π))| ≤ (|Real.log T| + 8) * (1 + |Real.log s|) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
    positivity
  have h4 := log_two_pi_le
  have h5 := log_two_pi_pos
  have hu : 0 ≤ |Real.log s| := abs_nonneg _
  have hprod := mul_nonneg (abs_nonneg (Real.log T)) hu
  have e : (|Real.log T| + 8) * (1 + |Real.log s|)
      = |Real.log T| + |Real.log T| * |Real.log s| + 8 + 8 * |Real.log s| := by ring
  rw [log_scale hT hs, e]
  calc |Real.log T + (Real.log s - Real.log (2 * π))|
      ≤ |Real.log T| + |Real.log s - Real.log (2 * π)| := abs_add_le _ _
    _ ≤ |Real.log T| + (|Real.log s| + |Real.log (2 * π)|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ |Real.log T| + |Real.log T| * |Real.log s| + 8 + 8 * |Real.log s| := by
        rw [abs_of_pos h5]
        linarith
theorem abs_A_le {T : ℝ} (hT : 1 ≤ T) {s : ℝ} (hs : s ≠ 0) :
    |TMA.omegaT T s - Real.log (2 * π)| ≤ 8 * (1 + |Real.log s|) := by
  have h1 := abs_omegaT_le_log hT hs
  have h2 := log_two_pi_le
  have h3 := log_two_pi_pos
  calc |TMA.omegaT T s - Real.log (2 * π)|
      ≤ |TMA.omegaT T s| + |Real.log (2 * π)| := abs_sub _ _
    _ ≤ (1 + |Real.log s|) + 7 := by
        rw [abs_of_pos h3]
        linarith
    _ ≤ 8 * (1 + |Real.log s|) := by linarith [abs_nonneg (Real.log s)]
theorem abs_B_le (s : ℝ) :
    1 + |Real.log s - Real.log (2 * π)| ≤ 8 * (1 + |Real.log s|) := by
  have h2 := log_two_pi_le
  have h3 := log_two_pi_pos
  have : |Real.log s - Real.log (2 * π)| ≤ |Real.log s| + |Real.log (2 * π)| := abs_sub _ _
  rw [abs_of_pos h3] at this
  linarith [abs_nonneg (Real.log s)]
theorem poly_bound {L : ℝ} (hL : 1 ≤ L) (A B : ℝ) (j : ℕ) :
    |(L + A) * (L + B) ^ j - L ^ (j + 1)| ≤ (|A| + j) * L ^ j * (1 + |B|) ^ j := by
  have hL0 : 0 ≤ L := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have hA0 : 0 ≤ |A| := abs_nonneg A
    have e : (L + A) * (L + B) ^ (j + 1) - L ^ (j + 1 + 1)
        = (L + B) * ((L + A) * (L + B) ^ j - L ^ (j + 1)) + B * L ^ (j + 1) := by ring
    have h1 : |L + B| ≤ L * (1 + |B|) := by
      calc |L + B| ≤ |L| + |B| := abs_add_le _ _
        _ = L + |B| := by rw [abs_of_nonneg hL0]
        _ ≤ L * (1 + |B|) := by nlinarith
    have h2 : |B| ≤ (1 + |B|) ^ (j + 1) := by
      calc |B| ≤ 1 + |B| := by linarith
        _ = (1 + |B|) ^ 1 := (pow_one _).symm
        _ ≤ (1 + |B|) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [e]
    calc |(L + B) * ((L + A) * (L + B) ^ j - L ^ (j + 1)) + B * L ^ (j + 1)|
        ≤ |L + B| * |(L + A) * (L + B) ^ j - L ^ (j + 1)| + |B| * L ^ (j + 1) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hL0 (j + 1))]
      _ ≤ L * (1 + |B|) * ((|A| + j) * L ^ j * (1 + |B|) ^ j)
            + (1 + |B|) ^ (j + 1) * L ^ (j + 1) := by
          gcongr
      _ = (|A| + (j + 1 : ℕ)) * L ^ (j + 1) * (1 + |B|) ^ (j + 1) := by
          push_cast
          ring
theorem moment_pointwise (w : Weight) {T : ℝ} (hT : 4 ≤ T) {j : ℕ} (hj : j ≤ 3) (s : ℝ) :
    |H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s|
      ≤ 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · rw [H0_scale w hT0, w.h_zero]
    simp
  have hu1 : 1 ≤ 1 + |Real.log s| := by linarith [abs_nonneg (Real.log s)]
  have hAb := abs_A_le (by linarith : (1 : ℝ) ≤ T) hs
  have hBb := abs_B_le s
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hh0 := w.h_nonneg s
  rw [H0_scale w hT0, Om0_scale hT0, log_scale hT0 hs]
  have e : w.h s * (Real.log T + (TMA.omegaT T s - Real.log (2 * π))) / (2 * π)
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s
      = w.h s / (2 * π) * ((Real.log T + (TMA.omegaT T s - Real.log (2 * π)))
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j - Real.log T ^ (j + 1)) := by
    ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hh0 (by positivity))]
  have h1 := poly_bound hL (TMA.omegaT T s - Real.log (2 * π))
    (Real.log s - Real.log (2 * π)) j
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have h2 : (|TMA.omegaT T s - Real.log (2 * π)| + j) * Real.log T ^ j
      * (1 + |Real.log s - Real.log (2 * π)|) ^ j
      ≤ 5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4 := by
    calc (|TMA.omegaT T s - Real.log (2 * π)| + j) * Real.log T ^ j
          * (1 + |Real.log s - Real.log (2 * π)|) ^ j
        ≤ (8 * (1 + |Real.log s|) + 3 * (1 + |Real.log s|)) * Real.log T ^ j
          * (8 * (1 + |Real.log s|)) ^ j := by
          gcongr
          linarith
      _ ≤ (8 * (1 + |Real.log s|) + 3 * (1 + |Real.log s|)) * Real.log T ^ j
          * (8 * (1 + |Real.log s|)) ^ 3 := by
          gcongr
          linarith
      _ = 5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4 := by ring
  calc w.h s / (2 * π) * |(Real.log T + (TMA.omegaT T s - Real.log (2 * π)))
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j - Real.log T ^ (j + 1)|
      ≤ w.h s / (2 * π) * (5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4) := by
        gcongr
        exact h1.trans h2
    _ = 5632 / (2 * π) * (Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4)) := by ring
    _ ≤ 1000 * (Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4) := by ring
theorem abs_moment_pointwise (w : Weight) {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3
      ≤ 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · rw [H0_scale w hT0, w.h_zero]
    simp
  have hu0 : 0 ≤ |Real.log s| := abs_nonneg _
  have hAb := abs_A_le (by linarith : (1 : ℝ) ≤ T) hs
  have hBb := abs_B_le s
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hh0 := w.h_nonneg s
  have hLu : Real.log T * 1 ≤ Real.log T * (1 + |Real.log s|) := by gcongr; linarith
  have huL : 1 * (1 + |Real.log s|) ≤ Real.log T * (1 + |Real.log s|) := by gcongr
  rw [H0_scale w hT0, Om0_scale hT0, log_scale hT0 hs, abs_div, abs_mul, abs_of_nonneg hh0,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h1 : |Real.log T + (TMA.omegaT T s - Real.log (2 * π))|
      ≤ 9 * (Real.log T * (1 + |Real.log s|)) := by
    calc |Real.log T + (TMA.omegaT T s - Real.log (2 * π))|
        ≤ |Real.log T| + |TMA.omegaT T s - Real.log (2 * π)| := abs_add_le _ _
      _ ≤ Real.log T + 8 * (1 + |Real.log s|) := by
          rw [abs_of_nonneg hL0]
          linarith
      _ ≤ 9 * (Real.log T * (1 + |Real.log s|)) := by linarith
  have h2 : 1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T
      ≤ 10 * (Real.log T * (1 + |Real.log s|)) := by
    have : |Real.log T + (Real.log s - Real.log (2 * π))|
        ≤ Real.log T + |Real.log s - Real.log (2 * π)| := by
      calc |Real.log T + (Real.log s - Real.log (2 * π))|
          ≤ |Real.log T| + |Real.log s - Real.log (2 * π)| := abs_add_le _ _
        _ = Real.log T + |Real.log s - Real.log (2 * π)| := by rw [abs_of_nonneg hL0]
    linarith
  have h3 : 0 ≤ 1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T := by
    linarith [abs_nonneg (Real.log T + (Real.log s - Real.log (2 * π)))]
  calc w.h s * |Real.log T + (TMA.omegaT T s - Real.log (2 * π))| / (2 * π)
        * (1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T) ^ 3
      ≤ w.h s * (9 * (Real.log T * (1 + |Real.log s|))) / (2 * π)
        * (10 * (Real.log T * (1 + |Real.log s|))) ^ 3 := by
        gcongr
    _ = 9000 / (2 * π) * (Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4)) := by ring
    _ ≤ 1500 * (Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) := by ring
end HB
theorem integrable_H0_log (w : Weight) {T : ℝ} (hT : 0 < T) (p : ℕ) :
    Integrable (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ p) := by
  have hm : Measurable (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ p) :=
    (continuous_H0 w T).measurable.mul
      ((Real.measurable_log.comp ((continuous_abs.measurable).div_const _)).pow_const p)
  rw [← integrable_comp_mul_left_iff _ hT.ne']
  refine ((integrable_h_log w (p + 1)).const_mul
    ((Real.log (1 + T) + 8) / (2 * π) * (|Real.log T| + 8) ^ p)).mono'
    (hm.comp (measurable_const_mul T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have hh0 := w.h_nonneg s
  have h1 := HB.abs_Om0_scale_le hT s
  have h2 := HB.abs_log_scale_le hT s
  rw [Real.norm_eq_abs, abs_mul, abs_pow, HB.H0_scale w hT, abs_div, abs_mul,
    abs_of_nonneg hh0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc w.h s * |Om0 (T * s)| / (2 * π) * |Real.log (|T * s| / (2 * π))| ^ p
      ≤ w.h s * ((Real.log (1 + T) + 8) * (1 + |Real.log s|)) / (2 * π)
        * ((|Real.log T| + 8) * (1 + |Real.log s|)) ^ p := by
        have hlT : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
        gcongr
    _ = (Real.log (1 + T) + 8) / (2 * π) * (|Real.log T| + 8) ^ p
        * (w.h s * (1 + |Real.log s|) ^ (p + 1)) := by
        rw [mul_pow, pow_succ]
        ring
theorem integrable_H0 (w : Weight) {T : ℝ} (hT : 0 < T) : Integrable (H0 w T) := by
  simpa using integrable_H0_log w hT 0
theorem integrable_H0_Br (w : Weight) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    Integrable (fun t : ℝ => H0 w T t * Br (Real.log (|t| / (2 * π))) a b) := by
  have h := ((integrable_H0_log w hT 3).const_mul (1 / 3)).add
    (((integrable_H0_log w hT 2).const_mul (stj 0 - (a + b) / 2)).add
      (((integrable_H0_log w hT 1).const_mul (a * b - stj 0 * (a + b) - 2 * stj 1)).add
        ((integrable_H0_log w hT 0).const_mul
          (a ^ 3 / 6 + b ^ 3 / 6 - a ^ 2 * b / 2 - a * b ^ 2 / 2 + 2 * stj 0 * a * b
            + 2 * stj 1 * (a + b) + 2 * stj 2))))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  rw [Br_expand]
  ring
theorem H0_moment (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ j : ℕ, j ≤ 3 →
    |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ j)
        - w.kap1 / (2 * π) * T * Real.log T ^ (j + 1)| ≤ C * T * Real.log T ^ j := by
  refine ⟨1000 * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4, 4, fun T hT j hj => ?_⟩
  have hT0 : 0 < T := by linarith
  have hint := integrable_H0_log w hT0 j
  have hint' : Integrable
      (fun s : ℝ => H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j) :=
    hint.comp_mul_left' hT0.ne'
  have hmain : Integrable (fun s : ℝ => Real.log T ^ (j + 1) / (2 * π) * w.h s) :=
    w.h_int.const_mul _
  have h1 := norm_integral_le_of_norm_le
    ((integrable_h_log w 4).const_mul (1000 * Real.log T ^ j))
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact HB.moment_pointwise w hT hj s :
      ∀ᵐ s : ℝ, ‖H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s‖
        ≤ 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4))
  rw [integral_sub hint' hmain, integral_const_mul, integral_const_mul, Real.norm_eq_abs] at h1
  rw [HB.integral_scale hT0 (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ j)]
  have hk : w.kap1 = ∫ s : ℝ, w.h s := rfl
  rw [hk]
  have e : T * (∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - (∫ s : ℝ, w.h s) / (2 * π) * T * Real.log T ^ (j + 1)
      = T * ((∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - Real.log T ^ (j + 1) / (2 * π) * ∫ s : ℝ, w.h s) := by ring
  rw [e, abs_mul, abs_of_pos hT0]
  calc T * |(∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - Real.log T ^ (j + 1) / (2 * π) * ∫ s : ℝ, w.h s|
      ≤ T * (1000 * Real.log T ^ j * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) := by
        gcongr
    _ = 1000 * (∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) * T * Real.log T ^ j := by ring
theorem H0_abs_moment (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Integrable (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) ∧
    ∫ t : ℝ, |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3
      ≤ C * T * Real.log T ^ 4 := by
  refine ⟨1500 * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4, 4, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm : Measurable
      (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
    (continuous_abs.measurable.comp (continuous_H0 w T).measurable).mul
      (((measurable_const.add (continuous_abs.measurable.comp
        (Real.measurable_log.comp ((continuous_abs.measurable).div_const _)))).add
          measurable_const).pow_const 3)
  have hdom := (integrable_h_log w 4).const_mul (1500 * Real.log T ^ 4)
  have hsc : Integrable (fun s : ℝ =>
      |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3) := by
    refine hdom.mono' (hm.comp (measurable_const_mul T)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    have h3 : 0 ≤ 1 + |Real.log (|T * s| / (2 * π))| + Real.log T := by
      linarith [abs_nonneg (Real.log (|T * s| / (2 * π)))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg h3 3))]
    exact HB.abs_moment_pointwise w hT s
  refine ⟨(integrable_comp_mul_left_iff _ hT0.ne').mp hsc, ?_⟩
  rw [HB.integral_scale hT0
    (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3)]
  calc T * ∫ s : ℝ, |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3
      ≤ T * ∫ s : ℝ, 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) :=
        mul_le_mul_of_nonneg_left
          (integral_mono hsc hdom (fun s => HB.abs_moment_pointwise w hT s)) hT0.le
    _ = 1500 * (∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) * T * Real.log T ^ 4 := by
        rw [integral_const_mul]
        ring
end BHB.M2
end
end Src_BHB_MainT2_H0Bounds
section Src_BHB_MainT2_MeanValue
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.Red
namespace MV
theorem Xtr_mul_rpow_div {θ T : ℝ} (hT : 0 < T) : Xtr T * T ^ θ / T = T ^ (1 / 2 + θ) := by
  unfold Xtr
  rw [Real.rpow_add hT (1 / 2) θ, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add hT (1 / 2) 1, Real.rpow_one]
  field_simp
theorem log_two_Xtr_le {T : ℝ} (hT : 2 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  linarith
theorem h_le_sq_div (w : Weight) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ,
    w.h s ≤ K * s ^ 2 * (1 + s ^ 2)⁻¹ := by
  obtain ⟨B, hB0, hB⟩ := S2DAux.h_le_sq w
  obtain ⟨H, hH⟩ := h_le w
  have hH0 : 0 ≤ H := (w.h_nonneg 0).trans (hH 0)
  refine ⟨B + H, by linarith, fun s => ?_⟩
  have h1 : w.h s * (1 + s ^ 2) ≤ (B + H) * s ^ 2 := by
    have a := hB s
    have c := mul_le_mul_of_nonneg_right (hH s) (sq_nonneg s)
    calc w.h s * (1 + s ^ 2) = w.h s + w.h s * s ^ 2 := by ring
      _ ≤ B * s ^ 2 + H * s ^ 2 := add_le_add a c
      _ = (B + H) * s ^ 2 := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h1
end MV
theorem norm_Dtr_le_sqrt {X : ℝ} (hX : 1 ≤ X) (r : ℝ) :
    ‖Dtr X (1 / 2 + (r : ℂ) * I)‖ ≤ 4 * Real.sqrt X * Real.log (2 * X) := by
  have hs : (1 / 2 + (r : ℂ) * I).re = 1 / 2 := S2DAux.line_re r
  unfold Dtr
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (sum_dco_div_sqrt_le hX))
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg X m),
    Complex.norm_natCast_cpow_of_pos hm1, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg m)]
  exact (div_eq_mul_inv _ _).symm
theorem normSq_Ztr_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (r : ℝ) :
    ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ := by
  have hT0 : 0 < T := by linarith
  have hs : (1 / 2 + (r : ℂ) * I).re = 1 / 2 := S2DAux.line_re r
  have hX : 1 ≤ Xtr T := one_le_Xtr hT.le
  have hD := norm_Dtr_le_sqrt hX r
  have hB := norm_Bmol_le hθ hT hs
  have hL : 0 ≤ Real.log (2 * Xtr T) := Real.log_nonneg (by linarith)
  have hmul : ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖
      ≤ (4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)) * (2 * T ^ (θ / 2)) := by
    unfold Ztr
    rw [norm_mul]
    exact mul_le_mul hD hB (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hL)
  have e : (T ^ (θ / 2)) ^ 2 = T ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    push_cast
    ring
  calc ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ ((4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)) * (2 * T ^ (θ / 2))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul 2
    _ = 64 * Real.sqrt (Xtr T) ^ 2 * Real.log (2 * Xtr T) ^ 2 * (T ^ (θ / 2)) ^ 2 := by ring
    _ = 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ := by
        rw [Real.sq_sqrt (by linarith), e]
theorem integral_h_rho_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Integrable (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) ∧
    ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r| ≤ C / T := by
  obtain ⟨Cρ, hCρ0, hCρ⟩ := TMA.Kernel.rho_bound
  obtain ⟨K, hK0, hK⟩ := MV.h_le_sq_div w
  refine ⟨K * Cρ * π, 1, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hmaj : Integrable (fun r : ℝ => K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hT0.ne').const_mul _
  have hpt : ∀ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
      ≤ K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := by
    intro r
    have hi : 0 ≤ (1 + (r / T) ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hfrac : r ^ 2 / (1 + r ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc w.h (r / T) * |TMA.Kernel.rho r|
        ≤ (K * (r / T) ^ 2 * (1 + (r / T) ^ 2)⁻¹) * (Cρ / (1 + r ^ 2)) :=
          mul_le_mul (hK (r / T)) (hCρ r) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) hi)
      _ = K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ * (r ^ 2 / (1 + r ^ 2)) := by
          rw [div_pow]
          ring
      _ ≤ K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hfrac
            (mul_nonneg (div_nonneg (mul_nonneg hK0 hCρ0) (by positivity)) hi)
      _ = K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := mul_one _
  have hcont : Continuous (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) :=
    (w.h_cont.comp (continuous_id.div_const T)).mul TMA.Kernel.continuous_rho.abs
  have hnn : ∀ r : ℝ, 0 ≤ w.h (r / T) * |TMA.Kernel.rho r| := fun r =>
    mul_nonneg (w.h_nonneg _) (abs_nonneg _)
  have hint : Integrable (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) := by
    refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn r)]
    exact hpt r
  refine ⟨hint, ?_⟩
  calc ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
      ≤ ∫ r : ℝ, K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := integral_mono hint hmaj hpt
    _ = K * Cρ / T ^ 2 * (|T| * π) := by
        rw [integral_const_mul,
          MeasureTheory.Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) T,
          integral_univ_inv_one_add_sq, smul_eq_mul]
    _ = K * Cρ * π / T := by
        rw [abs_of_pos hT0]
        field_simp
theorem integrable_M2tr0 (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
  have hcont : Continuous (fun r : ℝ => H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) :=
    (continuous_H0 w T).mul ((continuous_Ztr_line θ T).norm.pow 2)
  refine ((integrable_H0 w hT).norm.mul_const
    (((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  have h2 : ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (S2DAux.norm_Ztr_le_const θ T (S2DAux.line_re r)) 2
  rw [norm_mul, Real.norm_eq_abs (‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2),
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
theorem M2tr_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    M2tr w.h θ T = M2tr0 w θ T
      + 1 / (2 * π) * ∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r
          * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have h1 := integrable_M2tr w θ hT
  have h2 := integrable_M2tr0 w θ hT
  have e : ∀ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      = w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - 2 * π * (H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
    intro r
    rw [gammaBracket_eq]
    unfold H0
    field_simp
    ring
  simp only [e]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul]
  unfold M2tr M2tr0
  rw [mul_sub, ← mul_assoc (1 / (2 * π)) (2 * π), one_div_mul_cancel hπ, one_mul]
  ring
theorem M2tr_sub_M2tr0_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |M2tr w.h θ T - M2tr0 w θ T| ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := integral_h_rho_le w
  refine ⟨1 / (2 * π) * (576 * |C|), max T₀ 2, fun T hT => ?_⟩
  have hT1 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hint, hle⟩ := hC T hT1
  have hX1 : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hL2X : 0 ≤ Real.log (2 * Xtr T) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  have hK0 : 0 ≤ 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
      (Real.rpow_nonneg hT0.le _)
  have hb : |∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2|
      ≤ ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
          * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint.mul_const _)
      (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w.h_nonneg _),
      abs_of_nonneg (sq_nonneg ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖)]
    exact mul_le_mul_of_nonneg_left (normSq_Ztr_le hθ (by linarith) r)
      (mul_nonneg (w.h_nonneg _) (abs_nonneg _))
  rw [integral_mul_const] at hb
  have hCT : C / T ≤ |C| / T := div_le_div_of_nonneg_right (le_abs_self C) hT0.le
  have hsq : Real.log (2 * Xtr T) ^ 2 ≤ (3 * Real.log T) ^ 2 :=
    pow_le_pow_left₀ hL2X (MV.log_two_Xtr_le hT2) 2
  have hpi : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  rw [M2tr_eq w θ hT0, add_sub_cancel_left, abs_mul, abs_of_nonneg hpi, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpi
  calc |∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2|
      ≤ (∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|)
          * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) := hb
    _ ≤ (|C| / T) * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) :=
        mul_le_mul_of_nonneg_right (hle.trans hCT) hK0
    _ = 64 * |C| * (Xtr T * T ^ θ / T) * Real.log (2 * Xtr T) ^ 2 := by ring
    _ = 64 * |C| * T ^ (1 / 2 + θ) * Real.log (2 * Xtr T) ^ 2 := by
        rw [MV.Xtr_mul_rpow_div hT0]
    _ ≤ 64 * |C| * T ^ (1 / 2 + θ) * (3 * Real.log T) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hP)
    _ = 576 * |C| * (T ^ (1 / 2 + θ) * Real.log T ^ 2) := by ring
theorem integrable_H0_cexp (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    Integrable (fun t : ℝ => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))) := by
  have hcont : Continuous (fun t : ℝ => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))) := by
    have h0 := continuous_H0 w T
    fun_prop
  refine (integrable_H0 w hT).norm.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have e : -(I * (t : ℂ) * (lam : ℂ)) = ((-(t * lam) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
theorem M2tr0_integrand_eq (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((H0 w T r : ℂ)
            * cexp (-(I * (r : ℂ)
                * (Real.log (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)))) := by
  rw [Complex.ofReal_mul, S2DAux.normSq_Ztr_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [S2DAux.cpow_mul_conj_line (S2DAux.one_le_mul_of_mem hk₁ hm₁)
    (S2DAux.one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring
theorem M2tr0_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (M2tr0 w θ T : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * MM0 w T k₁ k₂ := by
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((H0 w T r : ℂ)
      * cexp (-(I * (r : ℂ) * (x : ℂ))))) :=
    fun c x => (integrable_H0_cexp w hT x).const_mul c
  have key : (M2tr0 w θ T : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * G0 w T (Real.log (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂))) := by
    unfold M2tr0
    rw [← integral_complex_ofReal]
    simp only [M2tr0_integrand_eq]
    rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [integral_const_mul]
    rfl
  rw [key]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  unfold MM0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  unfold T1 cco
  push_cast
  ring
theorem M2inf_sub_MM0_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖(M2inf w.h θ T : ℂ) - ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * MM0 w T k₁ k₂‖
        ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := M2inf_sub_M2tr_le w hθ hθ'
  obtain ⟨C₂, T₂, h₂⟩ := M2tr_sub_M2tr0_le w hθ
  refine ⟨|C₁| + |C₂|, max (max T₁ T₂) 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  rw [← M2tr0_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have a₁ := h₁ T hT1
  have a₂ := h₂ T hT2
  have e : M2inf w.h θ T - M2tr0 w θ T
      = (M2inf w.h θ T - M2tr w.h θ T) + (M2tr w.h θ T - M2tr0 w θ T) := by ring
  rw [e]
  calc |(M2inf w.h θ T - M2tr w.h θ T) + (M2tr w.h θ T - M2tr0 w θ T)|
      ≤ |M2inf w.h θ T - M2tr w.h θ T| + |M2tr w.h θ T - M2tr0 w θ T| := abs_add_le _ _
    _ ≤ C₁ * T ^ (1 / 2 + θ) + C₂ * T ^ (1 / 2 + θ) * Real.log T ^ 2 := add_le_add a₁ a₂
    _ ≤ |C₁| * T ^ (1 / 2 + θ) * Real.log T ^ 2
          + |C₂| * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
        apply add_le_add
        · calc C₁ * T ^ (1 / 2 + θ) ≤ |C₁| * T ^ (1 / 2 + θ) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hP
            _ = |C₁| * T ^ (1 / 2 + θ) * 1 := by ring
            _ ≤ |C₁| * T ^ (1 / 2 + θ) * Real.log T ^ 2 :=
                mul_le_mul_of_nonneg_left hL2 (mul_nonneg (abs_nonneg _) hP)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hP) (by positivity)
    _ = (|C₁| + |C₂|) * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by ring
end BHB.M2
end
end Src_BHB_MainT2_MeanValue
section Src_BHB_MainT2_PhiT
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
theorem H0_eq_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (t : ℝ) : H0 w T t = Phi w T (t / T) := by
  unfold H0 Phi Om0 TMA.omegaT
  have h1 : (t / T) ^ 2 + 1 / T ^ 2 = (t ^ 2 + 1) / T ^ 2 := by field_simp
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h2 : Real.log ((t ^ 2 + 1) / T ^ 2) = Real.log (t ^ 2 + 1) - 2 * Real.log T := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [h1, h2, Real.log_div hT.ne' hpi.ne']
  ring
namespace PH
theorem a_pos {T : ℝ} (hT : 0 < T) (s : ℝ) : 0 < s ^ 2 + 1 / T ^ 2 := by positivity
theorem hasDerivAt_a (T s : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 + 1 / T ^ 2) (2 * s) s := by
  have h := ((hasDerivAt_id' s).pow 2).add_const (1 / T ^ 2)
  refine h.congr_deriv ?_
  norm_num
end PH
theorem hasDerivAt_omegaT {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (TMA.omegaT T) (s / (s ^ 2 + 1 / T ^ 2)) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h2 := ((PH.hasDerivAt_a T s).log ha.ne').const_mul (1 / 2 : ℝ)
  have e : (1 / 2 : ℝ) * (2 * s / (s ^ 2 + 1 / T ^ 2)) = s / (s ^ 2 + 1 / T ^ 2) := by ring
  rw [e] at h2
  exact h2
theorem hasDerivAt_omegaT_two {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + 1 / T ^ 2))
      ((1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h2 := (hasDerivAt_id' s).fun_div (PH.hasDerivAt_a T s) ha.ne'
  refine h2.congr_deriv ?_
  congr 1
  ring
theorem hasDerivAt_omegaT_three {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2)
      (2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h3 : HasDerivAt (fun x : ℝ => 1 / T ^ 2 - x ^ 2) (-(2 * s)) s := by
    have h := ((hasDerivAt_id' s).pow 2).const_sub (1 / T ^ 2)
    refine h.congr_deriv ?_
    norm_num
  have h4 : HasDerivAt (fun x : ℝ => (x ^ 2 + 1 / T ^ 2) ^ 2)
      (2 * (s ^ 2 + 1 / T ^ 2) * (2 * s)) s := by
    have h := (PH.hasDerivAt_a T s).pow 2
    refine h.congr_deriv ?_
    norm_num
  have h5 := h3.fun_div h4 (pow_ne_zero 2 ha.ne')
  refine h5.congr_deriv ?_
  have e : (3 : ℝ) / T ^ 2 = 3 * (1 / T ^ 2) := by ring
  rw [e]
  generalize 1 / T ^ 2 = c at ha ⊢
  field_simp
  ring
theorem contDiff_omegaT {T : ℝ} (hT : 0 < T) (n : ℕ) : ContDiff ℝ n (TMA.omegaT T) := by
  have h1 : ContDiff ℝ n (fun x : ℝ => x ^ 2 + 1 / T ^ 2) := by fun_prop
  have h2 : ContDiff ℝ n (fun x : ℝ => Real.log (x ^ 2 + 1 / T ^ 2)) :=
    h1.log (fun x => (PH.a_pos hT x).ne')
  exact contDiff_const.mul h2
theorem abs_OmegaT_le {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |Real.log (T / (2 * π)) + TMA.omegaT T s| ≤ Real.log T + Real.log (2 + |s|) := by
  have hT0 : 0 < T := by linarith
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT0 s
  have hx : 0 ≤ |s| := abs_nonneg s
  have hs2 : (0 : ℝ) < 2 + |s| := by linarith
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have e1 : Real.log (T / (2 * π)) = Real.log T - Real.log (2 * π) :=
    Real.log_div hT0.ne' hpi.ne'
  have hlog2pi : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hup : TMA.omegaT T s ≤ Real.log (2 + |s|) := by
    unfold TMA.omegaT
    have h2 : 1 / T ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have h1 : s ^ 2 + 1 / T ^ 2 ≤ (2 + |s|) ^ 2 := by
      linarith [sq_abs s]
    have h3 := Real.log_le_log ha h1
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hlow : -Real.log T ≤ TMA.omegaT T s := by
    unfold TMA.omegaT
    have h1 : 1 / T ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith [sq_nonneg s]
    have h3 := Real.log_le_log hT2 h1
    have e : Real.log (1 / T ^ 2) = -(2 * Real.log T) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [e] at h3
    linarith
  have h2pi : Real.log (2 * π) ≤ Real.log T + Real.log (2 + |s|) := by
    rw [← Real.log_mul hT0.ne' hs2.ne']
    apply Real.log_le_log hpi
    linarith [Real.pi_le_four, mul_nonneg hT0.le hx]
  rw [abs_le]
  constructor <;> linarith
theorem abs_deriv_omegaT_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |s / (s ^ 2 + 1 / T ^ 2)| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧
    |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ 1 / (s ^ 2 + 1 / T ^ 2) ∧
    |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3|
      ≤ 6 / (Real.sqrt (s ^ 2 + 1 / T ^ 2) * (s ^ 2 + 1 / T ^ 2)) := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have e3 : (3 : ℝ) / T ^ 2 = 3 * (1 / T ^ 2) := by ring
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hsa : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith
  have hb2 : |1 / T ^ 2 - s ^ 2| ≤ s ^ 2 + 1 / T ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hb3 : |s ^ 2 - 3 / T ^ 2| ≤ 3 * (s ^ 2 + 1 / T ^ 2) := by
    rw [abs_le, e3]
    constructor <;> linarith
  have hsr : |s| ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.abs_le_sqrt hsa
  have hr : 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.sqrt_pos.mpr ha
  have hra : Real.sqrt (s ^ 2 + 1 / T ^ 2) * Real.sqrt (s ^ 2 + 1 / T ^ 2)
      = s ^ 2 + 1 / T ^ 2 := Real.mul_self_sqrt ha.le
  generalize s ^ 2 + 1 / T ^ 2 = a at ha hb2 hb3 hsr hr hra ⊢
  generalize Real.sqrt a = r at hsr hr hra ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, div_le_div_iff₀ ha hr, one_mul, ← hra]
    exact mul_le_mul_of_nonneg_right hsr hr.le
  · rw [abs_div, abs_of_pos (pow_pos ha 2), div_le_div_iff₀ (pow_pos ha 2) ha, one_mul]
    calc |1 / T ^ 2 - s ^ 2| * a ≤ a * a := mul_le_mul_of_nonneg_right hb2 ha.le
      _ = a ^ 2 := by ring
  · rw [abs_div, abs_of_pos (pow_pos ha 3), div_le_div_iff₀ (pow_pos ha 3) (mul_pos hr ha)]
    have h1 : |2 * s * (s ^ 2 - 3 / T ^ 2)| ≤ 2 * r * (3 * a) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num)) hb3 (abs_nonneg _)
        (by positivity)
    calc |2 * s * (s ^ 2 - 3 / T ^ 2)| * (r * a)
        ≤ 2 * r * (3 * a) * (r * a) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 6 * (r * r) * a * a := by ring
      _ = 6 * a ^ 3 := by rw [hra]; ring
theorem contDiff_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) : ContDiff ℝ n (Phi w T) := by
  have h1 : ContDiff ℝ n (fun s : ℝ => Real.log (T / (2 * π)) + TMA.omegaT T s) :=
    contDiff_const.add (contDiff_omegaT hT n)
  exact ((weight_contDiff w n).mul h1).div_const _
namespace PH
def Om (T s : ℝ) : ℝ := Real.log (T / (2 * π)) + TMA.omegaT T s
def om1 (T s : ℝ) : ℝ := s / (s ^ 2 + 1 / T ^ 2)
def om2 (T s : ℝ) : ℝ := (1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2
def om3 (T s : ℝ) : ℝ := 2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3
def P1 (w : Weight) (T s : ℝ) : ℝ := (deriv w.h s * Om T s + w.h s * om1 T s) / (2 * π)
def P2 (w : Weight) (T s : ℝ) : ℝ :=
  (iteratedDeriv 2 w.h s * Om T s + 2 * (deriv w.h s * om1 T s) + w.h s * om2 T s) / (2 * π)
def P3 (w : Weight) (T s : ℝ) : ℝ :=
  (iteratedDeriv 3 w.h s * Om T s + 3 * (iteratedDeriv 2 w.h s * om1 T s)
    + 3 * (deriv w.h s * om2 T s) + w.h s * om3 T s) / (2 * π)
theorem hasDerivAt_Om {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (Om T) (om1 T s) s :=
  (hasDerivAt_omegaT hT s).const_add _
theorem hasDerivAt_om1 {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (om1 T) (om2 T s) s :=
  hasDerivAt_omegaT_two hT s
theorem hasDerivAt_om2 {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (om2 T) (om3 T s) s :=
  hasDerivAt_omegaT_three hT s
theorem hasDerivAt_h (w : Weight) (n : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv n w.h) (iteratedDeriv (n + 1) w.h s) s := by
  rw [iteratedDeriv_succ]
  have hc : ContDiff ℝ ((n : WithTop ℕ∞) + 1) w.h := by
    exact_mod_cast weight_contDiff w (n + 1)
  exact (hc.differentiable_iteratedDeriv' n).differentiableAt.hasDerivAt
theorem hasDerivAt_h0 (w : Weight) (s : ℝ) : HasDerivAt w.h (deriv w.h s) s :=
  ((weight_contDiff w 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
theorem hasDerivAt_h1 (w : Weight) (s : ℝ) :
    HasDerivAt (deriv w.h) (iteratedDeriv 2 w.h s) s := by
  have h := hasDerivAt_h w 1 s
  rw [iteratedDeriv_one] at h
  exact h
theorem hasDerivAt_h2 (w : Weight) (s : ℝ) :
    HasDerivAt (iteratedDeriv 2 w.h) (iteratedDeriv 3 w.h s) s :=
  hasDerivAt_h w 2 s
theorem hasDerivAt_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (Phi w T) (P1 w T s) s :=
  ((hasDerivAt_h0 w s).mul (hasDerivAt_Om hT s)).div_const (2 * π)
theorem hasDerivAt_P1 (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (P1 w T) (P2 w T s) s := by
  have h := (((hasDerivAt_h1 w s).mul (hasDerivAt_Om hT s)).add
    ((hasDerivAt_h0 w s).mul (hasDerivAt_om1 hT s))).div_const (2 * π)
  refine h.congr_deriv ?_
  unfold P2
  ring
theorem hasDerivAt_P2 (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (P2 w T) (P3 w T s) s := by
  have h := ((((hasDerivAt_h2 w s).mul (hasDerivAt_Om hT s)).add
    (((hasDerivAt_h1 w s).mul (hasDerivAt_om1 hT s)).const_mul 2)).add
    ((hasDerivAt_h0 w s).mul (hasDerivAt_om2 hT s))).div_const (2 * π)
  refine h.congr_deriv ?_
  unfold P3
  ring
theorem deriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) : deriv (Phi w T) = P1 w T :=
  funext fun s => (hasDerivAt_Phi w hT s).deriv
theorem iteratedDeriv_two_Phi (w : Weight) {T : ℝ} (hT : 0 < T) :
    iteratedDeriv 2 (Phi w T) = P2 w T := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_Phi w hT]
  exact funext fun s => (hasDerivAt_P1 w hT s).deriv
theorem iteratedDeriv_three_Phi (w : Weight) {T : ℝ} (hT : 0 < T) :
    iteratedDeriv 3 (Phi w T) = P3 w T := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_Phi w hT]
  exact funext fun s => (hasDerivAt_P2 w hT s).deriv
theorem min_le_prod {A M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (k : ℕ)
    (h : A ≤ M * min (x ^ k) (1 / (1 + x) ^ 6)) : A ≤ 64 * M * x ^ k / (1 + x) ^ 6 := by
  have hu : (0 : ℝ) < (1 + x) ^ 6 := by positivity
  rw [le_div_iff₀ hu]
  rcases le_total x 1 with h1 | h1
  · have h2 : (1 + x) ^ 6 ≤ 64 := by
      calc (1 + x) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
        _ = 64 := by norm_num
    have h3 : A ≤ M * x ^ k := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM)
    have h4 : 0 ≤ M * x ^ k := by positivity
    calc A * (1 + x) ^ 6 ≤ M * x ^ k * (1 + x) ^ 6 := mul_le_mul_of_nonneg_right h3 hu.le
      _ ≤ M * x ^ k * 64 := mul_le_mul_of_nonneg_left h2 h4
      _ = 64 * M * x ^ k := by ring
  · have h3 : A ≤ M * (1 / (1 + x) ^ 6) :=
      h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM)
    have h5 : (1 : ℝ) ≤ x ^ k := one_le_pow₀ h1
    have h6 : M ≤ M * x ^ k := le_mul_of_one_le_right hM h5
    calc A * (1 + x) ^ 6 ≤ M * (1 / (1 + x) ^ 6) * (1 + x) ^ 6 :=
          mul_le_mul_of_nonneg_right h3 hu.le
      _ = M := by field_simp
      _ ≤ 64 * M * x ^ k := by linarith
theorem weight_bounds' (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
    |w.h s| ≤ M * s ^ 2 * (1 / (1 + |s|) ^ 6) ∧ |w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |deriv w.h s| ≤ M * |s| * (1 / (1 + |s|) ^ 6) ∧ |deriv w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 2 w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 3 w.h s| ≤ M * (1 / (1 + |s|) ^ 6) := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨64 * M, by positivity, fun s => ?_⟩
  obtain ⟨b0, b1, b2, b3⟩ := hM s
  have hv : (0 : ℝ) < 1 / (1 + |s|) ^ 6 := by positivity
  have hMv : M * (1 / (1 + |s|) ^ 6) ≤ 64 * M * (1 / (1 + |s|) ^ 6) := by
    linarith [mul_nonneg hM0 hv.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := min_le_prod (A := |w.h s|) hM0 (abs_nonneg s) 2 (by rwa [sq_abs])
    rw [sq_abs] at h
    rw [mul_one_div]
    exact h
  · exact (b0.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)).trans hMv
  · have h := min_le_prod (A := |deriv w.h s|) hM0 (abs_nonneg s) 1 (by rwa [pow_one])
    rw [pow_one] at h
    rw [mul_one_div]
    exact h
  · exact (b1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)).trans hMv
  · rw [div_eq_mul_one_div] at b2
    exact b2.trans hMv
  · rw [div_eq_mul_one_div] at b3
    exact b3.trans hMv
theorem abs_Om_le {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |Om T s| ≤ 2 * Real.log T * (1 + |s|) := by
  have h1 := abs_OmegaT_le hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have h2 : Real.log (2 + |s|) ≤ 1 + |s| := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + |s|)
    linarith
  have h3 : 0 ≤ |s| := abs_nonneg s
  unfold Om
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log T - 1) h3]
theorem om_facts {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |om1 T s| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧ |s| * |om1 T s| ≤ 1 ∧
    s ^ 2 * |om2 T s| ≤ 1 ∧ |s| * |om2 T s| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧
    s ^ 2 * |om3 T s| ≤ 6 * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := abs_deriv_omegaT_le hT s
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := a_pos hT s
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have hsa : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith
  have hsr : |s| ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.abs_le_sqrt hsa
  have hr : 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.sqrt_pos.mpr ha
  have hra : Real.sqrt (s ^ 2 + 1 / T ^ 2) * Real.sqrt (s ^ 2 + 1 / T ^ 2)
      = s ^ 2 + 1 / T ^ 2 := Real.mul_self_sqrt ha.le
  have hs2 : |s| * |s| = s ^ 2 := by rw [abs_mul_abs_self, pow_two]
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hx0 : 0 ≤ |s| := abs_nonneg s
  change |s / (s ^ 2 + 1 / T ^ 2)| ≤ _ ∧ |s| * |s / (s ^ 2 + 1 / T ^ 2)| ≤ 1 ∧
    s ^ 2 * |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ 1 ∧
    |s| * |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ _ ∧
    s ^ 2 * |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3| ≤ _
  generalize |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| = B2 at h2 ⊢
  generalize |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3| = B3 at h3 ⊢
  generalize s ^ 2 + 1 / T ^ 2 = a at ha h1 h2 h3 hsa hsr hr hra ⊢
  generalize Real.sqrt a = r at h1 h2 h3 hsr hr hra ⊢
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, ← mul_div_assoc, hs2, div_le_one ha]
    exact hsa
  · calc s ^ 2 * B2 ≤ s ^ 2 * (1 / a) := mul_le_mul_of_nonneg_left h2 hs0
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one ha]
          exact hsa
  · calc |s| * B2 ≤ |s| * (1 / a) := mul_le_mul_of_nonneg_left h2 hx0
      _ ≤ 1 / r := by
          rw [mul_one_div, div_le_div_iff₀ ha hr, one_mul, ← hra]
          exact mul_le_mul_of_nonneg_right hsr hr.le
  · calc s ^ 2 * B3 ≤ s ^ 2 * (6 / (r * a)) := mul_le_mul_of_nonneg_left h3 hs0
      _ ≤ 6 * (1 / r) := by
          rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (mul_pos hr ha) hr]
          linarith [mul_le_mul_of_nonneg_right hsa hr.le]
theorem decay_facts (s : ℝ) :
    0 < 1 / (1 + |s|) ^ 6 ∧ 1 / (1 + |s|) ^ 6 ≤ 1 / (1 + |s|) ^ 5 ∧
    1 / (1 + |s|) ^ 5 ≤ 1 / (1 + |s|) ^ 4 ∧ 1 / (1 + |s|) ^ 4 ≤ 1 ∧
    (1 + |s|) * (1 / (1 + |s|) ^ 6) = 1 / (1 + |s|) ^ 5 ∧
    |s| * (1 / (1 + |s|) ^ 6) ≤ 1 / (1 + |s|) ^ 5 := by
  have hx : 0 ≤ |s| := abs_nonneg s
  have hu : (1 : ℝ) ≤ 1 + |s| := by linarith
  have hu0 : (0 : ℝ) < 1 + |s| := by linarith
  have h6 : (0 : ℝ) < 1 / (1 + |s|) ^ 6 := by positivity
  have e : (1 + |s|) * (1 / (1 + |s|) ^ 6) = 1 / (1 + |s|) ^ 5 := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine ⟨h6, ?_, ?_, ?_, e, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ hu
  · rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) h6.le
theorem abs_div_two_pi_le (X : ℝ) : |X / (2 * π)| ≤ |X| := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_div, abs_of_pos hpi]
  exact div_le_self (abs_nonneg X) (by linarith [Real.pi_gt_three])
theorem abs3 (A B C : ℝ) : |A + 2 * B + C| ≤ |A| + 2 * |B| + |C| := by
  have h1 := abs_add_le (A + 2 * B) C
  have h2 := abs_add_le A (2 * B)
  have h3 : |2 * B| = 2 * |B| := by rw [abs_mul, abs_two]
  linarith
theorem abs4 (A B C D : ℝ) : |A + 3 * B + 3 * C + D| ≤ |A| + 3 * |B| + 3 * |C| + |D| := by
  have h1 := abs_add_le (A + 3 * B + 3 * C) D
  have h2 := abs_add_le (A + 3 * B) (3 * C)
  have h3 := abs_add_le A (3 * B)
  have h4 : |3 * B| = 3 * |B| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h5 : |3 * C| = 3 * |C| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith
theorem terms_bound (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 4 ≤ T → ∀ s : ℝ,
    |w.h s * Om T s| ≤ 2 * M * Real.log T * min (s ^ 2) (1 / (1 + |s|) ^ 5) ∧
    |deriv w.h s * Om T s| ≤ 2 * M * Real.log T * min |s| (1 / (1 + |s|) ^ 5) ∧
    |w.h s * om1 T s| ≤ M * min |s| (1 / (1 + |s|) ^ 5) ∧
    |iteratedDeriv 2 w.h s * Om T s| ≤ 2 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |deriv w.h s * om1 T s| ≤ M * (1 / (1 + |s|) ^ 4) ∧
    |w.h s * om2 T s| ≤ M * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 3 w.h s * Om T s| ≤ 2 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 2 w.h s * om1 T s|
      ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) ∧
    |deriv w.h s * om2 T s|
      ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) ∧
    |w.h s * om3 T s|
      ≤ 6 * M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds' w
  refine ⟨M, hM0, fun T hT s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨a0, a0', a1, a1', a2, a3⟩ := hM s
  obtain ⟨o1, o1', o2', o2'', o3'⟩ := om_facts hT0 s
  obtain ⟨hv6, hv65, hv54, hv41, huv, hxv⟩ := decay_facts s
  have hOm := abs_Om_le hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have hx0 : 0 ≤ |s| := abs_nonneg s
  have hs2 : s ^ 2 = |s| * |s| := by rw [abs_mul_abs_self, pow_two]
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  generalize 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = ri at o1 o2'' o3' hri ⊢
  generalize 1 / (1 + |s|) ^ 6 = v6 at a0 a0' a1 a1' a2 a3 hv6 hv65 huv hxv ⊢
  generalize 1 / (1 + |s|) ^ 5 = v5 at hv65 hv54 huv hxv ⊢
  generalize 1 / (1 + |s|) ^ 4 = v4 at hv54 hv41 ⊢
  generalize Real.log T = L at hOm hL ⊢
  generalize Om T s = Ω at hOm ⊢
  generalize om1 T s = ω1 at o1 o1' ⊢
  generalize om2 T s = ω2 at o2' o2'' ⊢
  generalize om3 T s = ω3 at o3' ⊢
  generalize w.h s = h0 at a0 a0' ⊢
  generalize deriv w.h s = h1 at a1 a1' ⊢
  generalize iteratedDeriv 2 w.h s = h2 at a2 ⊢
  generalize iteratedDeriv 3 w.h s = h3 at a3 ⊢
  have hL0 : 0 ≤ L := by linarith
  have hv5 : 0 < v5 := lt_of_lt_of_le hv6 hv65
  have hv4 : 0 < v4 := lt_of_lt_of_le hv5 hv54
  have hv51 : v5 ≤ 1 := hv54.trans hv41
  have hv61 : v6 ≤ 1 := hv65.trans hv51
  have hv64 : v6 ≤ v4 := hv65.trans hv54
  have hML : 0 ≤ 2 * M * L := by positivity
  have hMv6 : M * v6 ≤ M * v4 := mul_le_mul_of_nonneg_left hv64 hM0
  have keyOm : ∀ A B : ℝ, 0 ≤ B → |A| ≤ B * v6 → |A * Ω| ≤ 2 * L * B * v5 := by
    intro A B hB hA
    calc |A * Ω| = |A| * |Ω| := abs_mul _ _
      _ ≤ (B * v6) * (2 * L * (1 + |s|)) :=
          mul_le_mul hA hOm (abs_nonneg _) (mul_nonneg hB hv6.le)
      _ = 2 * L * B * ((1 + |s|) * v6) := by ring
      _ = 2 * L * B * v5 := by rw [huv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hML]
    refine le_min ((keyOm h0 (M * s ^ 2) (mul_nonneg hM0 hs0) a0).trans ?_)
      ((keyOm h0 M hM0 a0').trans (le_of_eq (by ring)))
    have h := mul_le_mul_of_nonneg_left hv51 (mul_nonneg hML hs0)
    linarith
  · rw [mul_min_of_nonneg _ _ hML]
    refine le_min ((keyOm h1 (M * |s|) (mul_nonneg hM0 hx0) a1).trans ?_)
      ((keyOm h1 M hM0 a1').trans (le_of_eq (by ring)))
    have h := mul_le_mul_of_nonneg_left hv51 (mul_nonneg hML hx0)
    linarith
  · have t : |h0 * ω1| ≤ M * (|s| * v6) := by
      calc |h0 * ω1| = |h0| * |ω1| := abs_mul _ _
        _ ≤ (M * s ^ 2 * v6) * |ω1| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
        _ = M * v6 * |s| * (|s| * |ω1|) := by rw [hs2]; ring
        _ ≤ M * v6 * |s| * 1 :=
            mul_le_mul_of_nonneg_left o1' (mul_nonneg (mul_nonneg hM0 hv6.le) hx0)
        _ = M * (|s| * v6) := by ring
    rw [mul_min_of_nonneg _ _ hM0]
    refine le_min (t.trans (mul_le_mul_of_nonneg_left ?_ hM0))
      (t.trans (mul_le_mul_of_nonneg_left hxv hM0))
    exact mul_le_of_le_one_right hx0 hv61
  · refine (keyOm h2 M hM0 a2).trans ?_
    have h := mul_le_mul_of_nonneg_left hv54 hML
    linarith
  · calc |h1 * ω1| = |h1| * |ω1| := abs_mul _ _
      _ ≤ (M * |s| * v6) * |ω1| := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
      _ = M * v6 * (|s| * |ω1|) := by ring
      _ ≤ M * v6 * 1 := mul_le_mul_of_nonneg_left o1' (mul_nonneg hM0 hv6.le)
      _ = M * v6 := mul_one _
      _ ≤ M * v4 := hMv6
  · calc |h0 * ω2| = |h0| * |ω2| := abs_mul _ _
      _ ≤ (M * s ^ 2 * v6) * |ω2| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
      _ = M * v6 * (s ^ 2 * |ω2|) := by ring
      _ ≤ M * v6 * 1 := mul_le_mul_of_nonneg_left o2' (mul_nonneg hM0 hv6.le)
      _ = M * v6 := mul_one _
      _ ≤ M * v4 := hMv6
  · refine (keyOm h3 M hM0 a3).trans ?_
    have h := mul_le_mul_of_nonneg_left hv54 hML
    linarith
  · calc |h2 * ω1| = |h2| * |ω1| := abs_mul _ _
      _ ≤ (M * v6) * ri := mul_le_mul a2 o1 (abs_nonneg _) (mul_nonneg hM0 hv6.le)
      _ ≤ (M * v4) * ri := mul_le_mul_of_nonneg_right hMv6 hri.le
      _ = M * ri * v4 := by ring
  · calc |h1 * ω2| = |h1| * |ω2| := abs_mul _ _
      _ ≤ (M * |s| * v6) * |ω2| := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
      _ = M * v6 * (|s| * |ω2|) := by ring
      _ ≤ M * v6 * ri := mul_le_mul_of_nonneg_left o2'' (mul_nonneg hM0 hv6.le)
      _ ≤ M * v4 * ri := mul_le_mul_of_nonneg_right hMv6 hri.le
      _ = M * ri * v4 := by ring
  · calc |h0 * ω3| = |h0| * |ω3| := abs_mul _ _
      _ ≤ (M * s ^ 2 * v6) * |ω3| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
      _ = M * v6 * (s ^ 2 * |ω3|) := by ring
      _ ≤ M * v6 * (6 * ri) := mul_le_mul_of_nonneg_left o3' (mul_nonneg hM0 hv6.le)
      _ ≤ M * v4 * (6 * ri) := mul_le_mul_of_nonneg_right hMv6 (by positivity)
      _ = 6 * M * ri * v4 := by ring
theorem Phi_bounds (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 4 ≤ T → ∀ s : ℝ,
    |Phi w T s| ≤ 3 * M * Real.log T * min (s ^ 2) (1 / (1 + |s|) ^ 5) ∧
    |deriv (Phi w T) s| ≤ 3 * M * Real.log T * min |s| (1 / (1 + |s|) ^ 5) ∧
    |iteratedDeriv 2 (Phi w T) s| ≤ 12 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 3 (Phi w T) s|
      ≤ 12 * M * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := terms_bound w
  refine ⟨M, hM0, fun T hT s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hM T hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm1 : 0 ≤ min (s ^ 2) (1 / (1 + |s|) ^ 5) := le_min (sq_nonneg s) (by positivity)
  have hm2 : 0 ≤ min |s| (1 / (1 + |s|) ^ 5) := le_min (abs_nonneg s) (by positivity)
  have hv4 : (0 : ℝ) < 1 / (1 + |s|) ^ 4 := by positivity
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have e0 : Phi w T s = w.h s * Om T s / (2 * π) := rfl
  rw [deriv_Phi w hT0, iteratedDeriv_two_Phi w hT0, iteratedDeriv_three_Phi w hT0, e0]
  unfold P1 P2 P3
  generalize 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = ri at t8 t9 t10 hri ⊢
  generalize min (s ^ 2) (1 / (1 + |s|) ^ 5) = m1 at t1 hm1 ⊢
  generalize min |s| (1 / (1 + |s|) ^ 5) = m2 at t2 t3 hm2 ⊢
  generalize 1 / (1 + |s|) ^ 4 = v4 at t4 t5 t6 t7 t8 t9 t10 hv4 ⊢
  generalize Real.log T = L at t1 t2 t4 t7 hL ⊢
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 0 ≤ L - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (abs_div_two_pi_le _).trans (t1.trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL0) hm1]
  · refine (abs_div_two_pi_le _).trans ((abs_add_le _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hm2, mul_nonneg (mul_nonneg hM0 hL0) hm2]
  · refine (abs_div_two_pi_le _).trans ((abs3 _ _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hv4.le, mul_nonneg (mul_nonneg hM0 hL0) hv4.le]
  · refine (abs_div_two_pi_le _).trans ((abs4 _ _ _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hv4.le, mul_nonneg (mul_nonneg hM0 hL0) hv4.le,
      mul_nonneg (mul_nonneg hM0 hri.le) hv4.le]
end PH
namespace PH
theorem sqrt_a_eq {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Real.sqrt (s ^ 2 + 1 / T ^ 2) = Real.sqrt (1 + (T * s) ^ 2) / T := by
  have h1 : s ^ 2 + 1 / T ^ 2 = (1 + (T * s) ^ 2) / T ^ 2 := by
    field_simp
    ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
theorem integral_inv_r_le' {T : ℝ} (hT : 2 ≤ T) :
    Integrable (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) ∧
    ∫ s : ℝ, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3 ≤ 12 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have ha : ∀ s : ℝ, 0 < s ^ 2 + 1 / T ^ 2 := fun s => a_pos hT0 s
  have hr : ∀ s : ℝ, 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := fun s => Real.sqrt_pos.mpr (ha s)
  have hc1 : Continuous (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) :=
    continuous_const.div (Real.continuous_sqrt.comp (by fun_prop)) (fun s => (hr s).ne')
  have hc : Continuous (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) :=
    hc1.div (by fun_prop) (fun s => by positivity)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.arsinh (T * s))
      (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => T * s) T s := by
      have h := (hasDerivAt_id' s).const_mul T
      rwa [mul_one] at h
    have h2 := (Real.hasDerivAt_arsinh (T * s)).comp s h1
    refine h2.congr_deriv ?_
    rw [sqrt_a_eq hT0 s]
    have h3 : 0 < Real.sqrt (1 + (T * s) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hint : ∫ s in (-1 : ℝ)..1, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = 2 * Real.arsinh T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hc1.intervalIntegrable _ _), mul_one, mul_neg_one, Real.arsinh_neg]
    ring
  have hars : Real.arsinh T ≤ 3 * Real.log T := by
    unfold Real.arsinh
    have hT2 : 4 ≤ T ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT 2
    have h1 : Real.sqrt (1 + T ^ 2) ≤ 2 * T :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    have h2 : T + Real.sqrt (1 + T ^ 2) ≤ T ^ 3 := by
      linarith [mul_nonneg hT0.le (by linarith : (0 : ℝ) ≤ T ^ 2 - 3)]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    exact h3
  have hgi1 : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1)
      (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hc1.intervalIntegrable (-1) 1).1
  have hgi : Integrable (fun s : ℝ => Set.indicator (Set.Ioc (-1 : ℝ) 1)
      (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s + (1 + s ^ 2)⁻¹) :=
    hgi1.add integrable_inv_one_add_sq
  have hfg : ∀ s : ℝ, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3
      ≤ Set.indicator (Set.Ioc (-1 : ℝ) 1)
        (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s + (1 + s ^ 2)⁻¹ := by
    intro s
    have hx : 0 ≤ |s| := abs_nonneg s
    have hu3 : (1 : ℝ) ≤ (1 + |s|) ^ 3 := one_le_pow₀ (by linarith)
    have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) := one_div_pos.mpr (hr s)
    have hinv : (0 : ℝ) < (1 + s ^ 2)⁻¹ := by positivity
    by_cases hs : s ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h1 : 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3
          ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) := div_le_self hri.le hu3
      linarith
    · rw [Set.indicator_of_notMem hs, zero_add]
      have hs1 : 1 ≤ |s| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h | h
        · rw [le_abs]
          right
          linarith
        · rw [le_abs]
          left
          linarith
      have hs2 : 1 ≤ s ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ hs1
      have hr1 : 1 ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := by
        rw [Real.one_le_sqrt]
        have hT2 : 0 < 1 / T ^ 2 := by positivity
        linarith
      have h1 : 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ≤ 1 := by
        rw [div_le_one (hr s)]
        exact hr1
      have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 3 := by
        linarith [sq_abs s, pow_nonneg hx 3, pow_nonneg hx 2]
      calc 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3 ≤ 1 / (1 + |s|) ^ 3 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (1 + s ^ 2)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (by positivity) h2
  have hfi : Integrable (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) :=
    Integrable.mono' hgi hc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hfg s)
  refine ⟨hfi, (integral_mono hfi hgi hfg).trans ?_⟩
  rw [integral_add hgi1 integrable_inv_one_add_sq, integral_indicator measurableSet_Ioc,
    integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    hint]
  have hlog2 := Real.log_two_gt_d9
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hpi := Real.pi_lt_d2
  linarith
theorem iteratedDeriv_Phi_le (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 4 ≤ T → ∀ n : ℕ, n ≤ 3 →
    ∀ s : ℝ, |iteratedDeriv n (Phi w T) s|
      ≤ C * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := Phi_bounds w
  refine ⟨12 * M, by positivity, fun T hT n hn s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨b0, b1, b2, b3⟩ := hM T hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx : 0 ≤ |s| := abs_nonneg s
  have hu : (1 : ℝ) ≤ 1 + |s| := by linarith
  have hv4 : (0 : ℝ) < 1 / (1 + |s|) ^ 4 := by positivity
  have hv54 : 1 / (1 + |s|) ^ 5 ≤ 1 / (1 + |s|) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have hm1 : min (s ^ 2) (1 / (1 + |s|) ^ 5) ≤ 1 / (1 + |s|) ^ 4 := (min_le_right _ _).trans hv54
  have hm2 : min |s| (1 / (1 + |s|) ^ 5) ≤ 1 / (1 + |s|) ^ 4 := (min_le_right _ _).trans hv54
  have hML : 0 ≤ M * Real.log T := mul_nonneg hM0 (by linarith)
  have hMLv : 0 ≤ M * Real.log T * (1 / (1 + |s|) ^ 4) := mul_nonneg hML hv4.le
  have hMrv : 0 ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) :=
    mul_nonneg (mul_nonneg hM0 hri.le) hv4.le
  have key : 3 * M * Real.log T * (1 / (1 + |s|) ^ 4)
      ≤ 12 * M * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
    linarith
  interval_cases n
  · rw [iteratedDeriv_zero]
    exact (b0.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))).trans key
  · rw [iteratedDeriv_one]
    exact (b1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))).trans key
  · refine b2.trans ?_
    linarith
  · exact b3
end PH
theorem integral_Phi_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, k ≤ 1 → n ≤ 3 →
    Integrable (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) ∧
    ∫ s : ℝ, |s| ^ k * |iteratedDeriv n (Phi w T) s| ≤ C * Real.log T := by
  obtain ⟨C, hC0, hC⟩ := PH.iteratedDeriv_Phi_le w
  refine ⟨C * (π + 12), 4, fun T hT k n hk hn => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨hi, hI⟩ := PH.integral_inv_r_le' (by linarith : (2 : ℝ) ≤ T)
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hGi : Integrable (fun s : ℝ => C * Real.log T * (1 + s ^ 2)⁻¹
      + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3)) :=
    (integrable_inv_one_add_sq.const_mul (C * Real.log T)).add (hi.const_mul C)
  have hpt : ∀ s : ℝ, |s| ^ k * |iteratedDeriv n (Phi w T) s|
      ≤ C * Real.log T * (1 + s ^ 2)⁻¹
        + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
    intro s
    have h1 := hC T hT n hn s
    have hx : 0 ≤ |s| := abs_nonneg s
    have hu : (0 : ℝ) < 1 + |s| := by linarith
    have hk' : |s| ^ k ≤ 1 + |s| := by
      interval_cases k
      · rw [pow_zero]
        linarith
      · rw [pow_one]
        linarith
    have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (PH.a_pos hT0 s))
    have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 3 := by
      linarith [sq_abs s, pow_nonneg hx 3, pow_nonneg hx 2]
    have h3 : 1 / (1 + |s|) ^ 3 ≤ (1 + s ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2
    have e4 : (1 + |s|) * (1 / (1 + |s|) ^ 4) = 1 / (1 + |s|) ^ 3 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    calc |s| ^ k * |iteratedDeriv n (Phi w T) s|
        ≤ (1 + |s|) * (C * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2))
            * (1 / (1 + |s|) ^ 4)) := mul_le_mul hk' h1 (abs_nonneg _) hu.le
      _ = C * Real.log T * ((1 + |s|) * (1 / (1 + |s|) ^ 4))
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) * ((1 + |s|) * (1 / (1 + |s|) ^ 4))) := by
          ring
      _ = C * Real.log T * (1 / (1 + |s|) ^ 3)
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
          rw [e4]
          ring
      _ ≤ C * Real.log T * (1 + s ^ 2)⁻¹
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
          have h4 := mul_le_mul_of_nonneg_left h3
            (mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ Real.log T))
          linarith
  have hcont : Continuous (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) :=
    (continuous_abs.pow k).mul ((contDiff_Phi w hT0 n).continuous_iteratedDeriv' n).abs
  have hfi : Integrable (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) :=
    Integrable.mono' hGi hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt s)
  refine ⟨hfi, (integral_mono hfi hGi hpt).trans ?_⟩
  rw [integral_add (integrable_inv_one_add_sq.const_mul (C * Real.log T)) (hi.const_mul C),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
  have h5 := mul_le_mul_of_nonneg_left hI hC0
  linarith
end BHB.M2
end
end Src_BHB_MainT2_PhiT
section Src_BHB_MainT2_Transform
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
def KT (w : Weight) (T u : ℝ) : ℂ := ∫ s : ℝ, (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
def dKT (w : Weight) (T u : ℝ) : ℂ :=
  ∫ s : ℝ, (-(I * (s : ℂ))) * (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
namespace TR
theorem norm_cexp (s u : ℝ) : ‖cexp (-(I * (s : ℂ) * (u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp
theorem continuous_cexp (u : ℝ) : Continuous (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  fun_prop
theorem hasDerivAt_cexp (u s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) s := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * z * (u : ℂ))) (-(I * (u : ℂ))) (s : ℂ) := by
    have h := (((hasDerivAt_id (s : ℂ)).const_mul I).mul_const (u : ℂ)).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * z * (u : ℂ))))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (u : ℂ)))) (s : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)
theorem hasDerivAt_cexp_right (s u : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (s : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) u := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * (s : ℂ) * z)) (-(I * (s : ℂ))) (u : ℂ) := by
    have h := ((hasDerivAt_id (u : ℂ)).const_mul (I * (s : ℂ))).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * (s : ℂ) * z)))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (s : ℂ)))) (u : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)
theorem integrable_mul_cexp {f : ℝ → ℂ} (h0 : Integrable f) (u : ℝ) :
    Integrable (fun s : ℝ => f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  refine Integrable.mono' h0.norm
    (h0.aestronglyMeasurable.mul (continuous_cexp u).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]
theorem norm_integral_mul_cexp_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (hfg : ∀ s, ‖f s‖ ≤ g s) (u : ℝ) :
    ‖∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ)))‖ ≤ ∫ s : ℝ, g s := by
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]
  exact hfg s
theorem integral_deriv_mul_cexp {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (h0 : Integrable f) (h1 : Integrable f') (u : ℝ) :
    ∫ s : ℝ, f' s * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ) (u := f)
    (v := fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) (u' := f')
    (v' := fun s : ℝ => -(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
    (fun s _ => hf s) (fun s _ => hasDerivAt_cexp u s)
    (by
      have h := (integrable_mul_cexp h0 u).const_mul (-(I * (u : ℂ)))
      refine h.congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.mul_apply]
      ring)
    (integrable_mul_cexp h1 u) (integrable_mul_cexp h0 u)
  have e1 : ∀ s : ℝ, f s * (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
      = -(I * (u : ℂ)) * (f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := fun s => by ring
  simp only [e1] at key
  rw [integral_const_mul] at key
  linear_combination key
theorem continuous_Om0 : Continuous Om0 := by
  unfold Om0
  have h : Continuous fun t : ℝ => Real.log (t ^ 2 + 1) :=
    Continuous.log (by fun_prop) (fun t => by positivity)
  exact (continuous_const.mul h).sub continuous_const
theorem continuous_H0 (w : Weight) (T : ℝ) : Continuous (H0 w T) := by
  unfold H0
  exact ((w.h_cont.comp (continuous_id.div_const T)).mul continuous_Om0).div_const _
theorem abs_Om0_le (t : ℝ) : |Om0 t| ≤ (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2 := by
  unfold Om0
  have h1 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have h2 : Real.log (t ^ 2 + 1) ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t ^ 2 + 1 by positivity)
    linarith
  have h3 : t ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h4 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have h5 := abs_nonneg (Real.log (2 * π))
  have h6 : |Real.log (2 * π)| ≤ |Real.log (2 * π)| * (1 + |t|) ^ 2 := by nlinarith
  have h7 : (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2
      = (1 + |t|) ^ 2 + |Real.log (2 * π)| * (1 + |t|) ^ 2 := by ring
  rw [h7, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]
theorem continuous_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Continuous (iteratedDeriv n (Phi w T)) :=
  (contDiff_Phi w hT n).continuous_iteratedDeriv' n
theorem hasDerivAt_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv n (Phi w T)) (iteratedDeriv (n + 1) (Phi w T) s) s := by
  have hd : Differentiable ℝ (iteratedDeriv n (Phi w T)) :=
    (contDiff_Phi w hT (n + 1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
  rw [iteratedDeriv_succ]
  exact (hd s).hasDerivAt
theorem integrable_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 0 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (iteratedDeriv n (Phi w T)) := by
  refine Integrable.mono' h (continuous_iteratedDeriv_Phi w hT n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, pow_zero, one_mul]
theorem integrable_mul_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 1 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (fun s : ℝ => s * iteratedDeriv n (Phi w T) s) := by
  refine Integrable.mono' h
    (continuous_id.mul (continuous_iteratedDeriv_Phi w hT n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_one]
def qf (w : Weight) (T c : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  c * iteratedDeriv n (Phi w T) s + s * iteratedDeriv (n + 1) (Phi w T) s
theorem hasDerivAt_qf (w : Weight) {T : ℝ} (hT : 0 < T) (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (qf w T c n) (qf w T (c + 1) (n + 1) s) s := by
  have h := ((hasDerivAt_iteratedDeriv_Phi w hT n s).const_mul c).add
    ((hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT (n + 1) s))
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]
  ring
theorem hasDerivAt_mul_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => s * iteratedDeriv 0 (Phi w T) s) (qf w T 1 0 s) s := by
  have h := (hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT 0 s)
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]
theorem integrable_qf (w : Weight) {T : ℝ} (c : ℝ) {n : ℕ}
    (h0 : Integrable (iteratedDeriv n (Phi w T)))
    (h1 : Integrable (fun s : ℝ => s * iteratedDeriv (n + 1) (Phi w T) s)) :
    Integrable (qf w T c n) :=
  (h0.const_mul c).add h1
theorem integral_qf_step (w : Weight) {T : ℝ} (hT : 0 < T) (c c' : ℝ) (hc : c' = c + 1)
    (n n' : ℕ) (hn : n' = n + 1)
    (h0 : Integrable (qf w T c n)) (h1 : Integrable (qf w T c' n')) (u : ℝ) :
    ∫ s : ℝ, (-I * ((qf w T c' n' s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, (-I * ((qf w T c n s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  subst hc hn
  exact integral_deriv_mul_cexp
    (f := fun s : ℝ => -I * ((qf w T c n s : ℝ) : ℂ))
    (f' := fun s : ℝ => -I * ((qf w T (c + 1) (n + 1) s : ℝ) : ℂ))
    (fun s => ((hasDerivAt_qf w hT c n s).ofReal_comp).const_mul (-I))
    (h0.ofReal.const_mul (-I)) (h1.ofReal.const_mul (-I)) u
theorem le_div_sq {x B a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h2 : a ^ 2 * x ≤ B) :
    x ≤ 4 * B / (1 + a) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg (1 - a))]
theorem le_div_cube {x B B' a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h3 : a ^ 3 * x ≤ B') :
    x ≤ (4 * B + 4 * B') / (1 + a) ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (mul_nonneg (sq_nonneg (1 - a)) (add_nonneg zero_le_one ha))]
end TR
theorem G0_eq_KT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    G0 w T lam = (T : ℂ) * KT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold G0 KT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  congr 2
  push_cast
  field_simp
theorem dG0_eq_dKT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    dG0 w T lam = (T : ℂ) ^ 2 * dKT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (-(I * (s : ℂ))) * (Phi w T s : ℂ)
      * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold dG0 dKT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [sq, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  have e1 : -(I * ((t / T : ℝ) : ℂ)) * ((T * lam : ℝ) : ℂ) = -(I * (t : ℂ) * (lam : ℂ)) := by
    push_cast
    field_simp
  have e2 : -(I * ((t / T : ℝ) : ℂ) * ((T * lam : ℝ) : ℂ)) = -(I * (t : ℂ) * (lam : ℂ)) := by
    rw [← e1]
    ring
  rw [e2]
  have e3 : (T : ℂ) * (-(I * ((t / T : ℝ) : ℂ))) = -(I * (t : ℂ)) := by
    push_cast
    field_simp
  rw [← e3]
  ring
theorem integrable_H0_mul_pow (w : Weight) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * H0 w T t) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (k + 4)
  have hM1 : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  have hMT : T ≤ max 1 T := le_max_right _ _
  have hM0 : (0 : ℝ) < max 1 T := lt_of_lt_of_le one_pos hM1
  have hcont : Continuous (fun t : ℝ => t ^ k * H0 w T t) :=
    (continuous_id.pow k).mul (TR.continuous_H0 w T)
  refine Integrable.mono'
    (g := fun t : ℝ => (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
      * (1 + t ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hx : 0 ≤ |t| := abs_nonneg t
  have h1 : |w.h (t / T)| ≤ C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4) := by
    refine (hC (t / T)).trans ?_
    rw [abs_div, abs_of_pos hT]
    have h : 1 + |t| ≤ max 1 T * (1 + |t| / T) := by
      have h' : |t| ≤ max 1 T * (|t| / T) := by
        rw [mul_div_assoc', le_div_iff₀ hT]
        nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * (1 + |t|) ^ (k + 4) ≤ C * (max 1 T * (1 + |t| / T)) ^ (k + 4) := by gcongr
      _ = C * max 1 T ^ (k + 4) * (1 + |t| / T) ^ (k + 4) := by rw [mul_pow, mul_assoc]
  have h2 := TR.abs_Om0_le t
  have h3 : |t| ^ k ≤ (1 + |t|) ^ k := by gcongr; linarith
  have h4 : (1 + |t|) ^ 2 ≥ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  have hpi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hA : 0 ≤ 1 + |Real.log (2 * π)| := by positivity
  rw [Real.norm_eq_abs]
  unfold H0
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hpi]
  calc |t| ^ k * (|w.h (t / T)| * |Om0 t| / (2 * π))
      ≤ (1 + |t|) ^ k * (C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4)
          * ((1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2) / (2 * π)) := by gcongr
    _ = (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
          * ((1 + |t|) ^ 2)⁻¹ := by
        field_simp
        ring
    _ ≤ (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π)) * (1 + t ^ 2)⁻¹ := by
        gcongr
theorem hasDerivAt_G0 (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    HasDerivAt (G0 w T) (dG0 w T lam) lam := by
  have hH0 : Integrable (fun t : ℝ => (H0 w T t : ℂ)) := by
    have h := integrable_H0_mul_pow w hT 0
    simp only [pow_zero, one_mul] at h
    exact h.ofReal
  have hH1 : Integrable (fun t : ℝ => t * H0 w T t) := by
    have h := integrable_H0_mul_pow w hT 1
    simpa only [pow_one] using h
  have hc0 : Continuous (fun t : ℝ => (H0 w T t : ℂ)) :=
    Complex.continuous_ofReal.comp (TR.continuous_H0 w T)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun (l : ℝ) (t : ℝ) => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (F' := fun (l : ℝ) (t : ℝ) =>
      (-(I * (t : ℂ))) * (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (x₀ := lam) (s := Set.univ) (bound := fun t : ℝ => |t * H0 w T t|)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun l =>
      (hc0.mul (TR.continuous_cexp l)).aestronglyMeasurable)
    (TR.integrable_mul_cexp hH0 lam)
    (((continuous_const.mul Complex.continuous_ofReal).neg.mul hc0).mul
      (TR.continuous_cexp lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t l _ => by
      rw [norm_mul, TR.norm_cexp, mul_one, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    hH1.abs
    (Filter.Eventually.of_forall fun t l _ => by
      have h := (TR.hasDerivAt_cexp_right t l).const_mul (H0 w T t : ℂ)
      refine h.congr_deriv ?_
      ring)
  exact key.2
theorem pow_mul_KT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, n ≤ 2 → ∀ u : ℝ,
    ((u : ℂ) ^ n) * KT w T u
      = (-I) ^ n * ∫ s : ℝ, ((iteratedDeriv n (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT n hn u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI : ∀ m : ℕ, m ≤ 3 →
      Integrable (fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)) := fun m hm =>
    (TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1).ofReal
  have step : ∀ m : ℕ, m ≤ 2 →
      ∫ s : ℝ, ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
        = I * (u : ℂ) * ∫ s : ℝ, ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)
            * cexp (-(I * (s : ℂ) * (u : ℂ))) := fun m hm =>
    TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ))
      (fun s => (TR.hasDerivAt_iteratedDeriv_Phi w hT0 m s).ofReal_comp)
      (hI m (by omega)) (hI (m + 1) (by omega)) u
  have h0 : ∫ s : ℝ, ((iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = KT w T u := by
    simp only [iteratedDeriv_zero]
    rfl
  have s1 : ∫ s : ℝ, ((iteratedDeriv 1 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * KT w T u := by
    rw [← h0]
    exact step 0 (by norm_num)
  have s2 : ∫ s : ℝ, ((iteratedDeriv 2 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * KT w T u) := by
    rw [← s1]
    exact step 1 (by norm_num)
  interval_cases n
  · rw [h0]
    simp
  · rw [s1]
    linear_combination ((u : ℂ) * KT w T u) * I_mul_I
  · rw [s2]
    linear_combination ((u : ℂ) ^ 2 * KT w T u * (1 - I * I)) * I_mul_I
theorem pow_mul_dKT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ((u : ℂ) ^ 3) * dKT w T u
      = (-I) ^ 3 * ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
          + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI0 : ∀ m : ℕ, m ≤ 3 → Integrable (iteratedDeriv m (Phi w T)) := fun m hm =>
    TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1
  have hI1 : ∀ m : ℕ, m ≤ 3 → Integrable (fun s : ℝ => s * iteratedDeriv m (Phi w T) s) :=
    fun m hm => TR.integrable_mul_iteratedDeriv_Phi w hT0 (hC T hTT 1 m le_rfl hm).1
  have hq : ∀ (c : ℝ) (m : ℕ), m ≤ 2 → Integrable (TR.qf w T c m) := fun c m hm =>
    TR.integrable_qf w c (hI0 m (by omega)) (hI1 (m + 1) (by omega))
  have h0 : ∫ s : ℝ, (-I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
        * cexp (-(I * (s : ℂ) * (u : ℂ))) = dKT w T u := by
    unfold dKT
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [iteratedDeriv_zero]
    push_cast
    ring
  have s1 : ∫ s : ℝ, (-I * ((TR.qf w T 1 0 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * dKT w T u := by
    rw [← h0]
    exact TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => -I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => -I * ((TR.qf w T 1 0 s : ℝ) : ℂ))
      (fun s => ((TR.hasDerivAt_mul_Phi w hT0 s).ofReal_comp).const_mul (-I))
      ((hI1 0 (by norm_num)).ofReal.const_mul (-I))
      ((hq 1 0 (by norm_num)).ofReal.const_mul (-I)) u
  have s2 : ∫ s : ℝ, (-I * ((TR.qf w T 2 1 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * dKT w T u) := by
    rw [← s1]
    exact TR.integral_qf_step w hT0 1 2 (by norm_num) 0 1 rfl (hq 1 0 (by norm_num))
      (hq 2 1 (by norm_num)) u
  have s3 : ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * (I * (u : ℂ) * dKT w T u)) := by
    rw [← s2]
    exact TR.integral_qf_step w hT0 2 3 (by norm_num) 1 2 rfl (hq 2 1 (by norm_num))
      (hq 3 2 (by norm_num)) u
  have e3 : ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
        + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := rfl
  rw [e3, s3]
  linear_combination ((u : ℂ) ^ 3 * dKT w T u * (1 - I * I + I * I * I * I)) * I_mul_I
theorem norm_KT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖KT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_KT w
  refine ⟨4 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 0 0 (by norm_num) (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  have b0 : ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold KT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul, iteratedDeriv_zero]
  have b2 : |u| ^ 2 * ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb2
    have h := hib T hT1 2 le_rfl u
    have hn : |u| ^ 2 * ‖KT w T u‖ = ‖((u : ℂ) ^ 2) * KT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    refine TR.norm_integral_mul_cexp_le hi2 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
  have h := TR.le_div_sq (abs_nonneg u) (norm_nonneg _) b0 b2
  calc ‖KT w T u‖ ≤ 4 * (C * Real.log T) / (1 + |u|) ^ 2 := h
    _ = 4 * C * Real.log T / (1 + |u|) ^ 2 := by ring
theorem norm_dKT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖dKT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_dKT w
  refine ⟨20 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 1 0 le_rfl (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  obtain ⟨hi3, hb3⟩ := hC T hTT 1 3 le_rfl le_rfl
  have b0 : ‖dKT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold dKT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one, iteratedDeriv_zero]
  have b3 : |u| ^ 3 * ‖dKT w T u‖ ≤ 4 * (C * Real.log T) := by
    have h := hib T hT1 u
    have hn : |u| ^ 3 * ‖dKT w T u‖ = ‖((u : ℂ) ^ 3) * dKT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    have hg : Integrable (fun s : ℝ => 3 * (|s| ^ 0 * |iteratedDeriv 2 (Phi w T) s|)
        + |s| ^ 1 * |iteratedDeriv 3 (Phi w T) s|) := (hi2.const_mul 3).add hi3
    refine le_trans (TR.norm_integral_mul_cexp_le hg (fun s => ?_) u) ?_
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        pow_zero, one_mul, pow_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [integral_add (hi2.const_mul 3) hi3, integral_const_mul]
      linarith
  have h := TR.le_div_cube (abs_nonneg u) (norm_nonneg _) b0 b3
  calc ‖dKT w T u‖ ≤ (4 * (C * Real.log T) + 4 * (4 * (C * Real.log T))) / (1 + |u|) ^ 3 := h
    _ = 20 * C * Real.log T / (1 + |u|) ^ 3 := by ring
theorem norm_G0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖G0 w T lam‖ ≤ C * Real.log T * T / (1 + T * |lam|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := norm_KT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [G0_eq_KT w hT0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T * ‖KT w T (T * lam)‖ ≤ T * (C * Real.log T / (1 + T * |lam|) ^ 2) := by gcongr
    _ = C * Real.log T * T / (1 + T * |lam|) ^ 2 := by ring
theorem norm_dG0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖dG0 w T lam‖ ≤ C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := norm_dKT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [dG0_eq_dKT w hT0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T ^ 2 * ‖dKT w T (T * lam)‖ ≤ T ^ 2 * (C * Real.log T / (1 + T * |lam|) ^ 3) := by gcongr
    _ = C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by ring
end BHB.M2
end
end Src_BHB_MainT2_Transform
section Src_BHB_MainT2_LinearAux1
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.Red
def psiL (u : ℝ) : ℝ := |u| / (1 + |u|) ^ 2
def nearSet (A : ℝ) : Finset ℕ := Finset.Icc ⌈A / 2⌉₊ ⌊3 * A / 2⌋₊
namespace LI
theorem log_one_add_bounds {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    ε / (1 + ε) ≤ Real.log (1 + ε) ∧ Real.log (1 + ε) ≤ ε := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  constructor
  · have h2 : 1 - (1 + ε)⁻¹ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
theorem abs_log_one_add_le {ε : ℝ} (hε : |ε| ≤ 1 / 2) : |Real.log (1 + ε)| ≤ 2 * |ε| := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  have h3 : -(2 * |ε|) ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    rcases abs_cases ε with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self ε, abs_nonneg ε]
theorem two_thirds_le_log_one_add {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    2 / 3 * ε ≤ Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  have h1 := (log_one_add_bounds (ε := ε) (by rw [abs_of_nonneg h0]; exact hε)).1
  have h3 : 2 / 3 * ε ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith
theorem sub_log_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    0 ≤ ε - Real.log (1 + ε) ∧ ε - Real.log (1 + ε) ≤ 2 * ε ^ 2 := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  refine ⟨by linarith, ?_⟩
  have h3 : ε - ε / (1 + ε) ≤ 2 * ε ^ 2 := by
    have h4 : ε - ε / (1 + ε) = ε ^ 2 / (1 + ε) := by field_simp; ring
    rw [h4, div_le_iff₀ hpos]
    nlinarith [sq_nonneg ε]
  linarith
theorem inv_sqrt_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    |1 / Real.sqrt (1 + ε) - 1| ≤ 2 * |ε| ∧ 1 / Real.sqrt (1 + ε) ≤ 2 ∧
      0 ≤ 1 / Real.sqrt (1 + ε) := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  set s := Real.sqrt (1 + ε) with hs
  have hs2 : s ^ 2 = 1 + ε := Real.sq_sqrt hpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 / 2 ≤ s := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hspos : 0 < s := by linarith
  refine ⟨?_, ?_, by positivity⟩
  · have e1 : 1 / s - 1 = (1 - s) / s := by field_simp
    rw [e1, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
    have e2 : |1 - s| * (1 + s) = |ε| := by
      rw [← abs_of_pos (show 0 < 1 + s by linarith), ← abs_mul,
        show (1 - s) * (1 + s) = -ε by nlinarith, abs_neg]
    have e3 : |1 - s| ≤ |1 - s| * (1 + s) := by
      nlinarith [abs_nonneg (1 - s)]
    nlinarith [abs_nonneg ε, abs_nonneg (1 - s)]
  · rw [div_le_iff₀ hspos]
    linarith
theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := by
  unfold psiL
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - |u|)]
theorem psiL_nonneg (u : ℝ) : 0 ≤ psiL u := by
  unfold psiL
  positivity
theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := by
  unfold psiL
  have h0 : 0 < |u| := abs_pos.mpr hu
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith
theorem psi_ineq_one {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + 2 / 3 * u) ^ 2 ≤ 9 / 4 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + u) ^ 2 ≤ 9 / 4 * (1 + 2 / 3 * u) ^ 2 := by nlinarith
  nlinarith
theorem psi_ineq_two {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (1 + 2 / 3 * u) ^ 3 ≤ 27 / 8 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : u * (1 + u) ^ 2 ≤ (1 + u) ^ 3 := by nlinarith [sq_nonneg (1 + u)]
  have h2 : (1 + u) ^ 3 ≤ 27 / 8 * (1 + 2 / 3 * u) ^ 3 := by
    have : 27 / 8 * (1 + 2 / 3 * u) ^ 3 = (3 / 2 + u) ^ 3 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc u ^ 2 * (1 + u) ^ 2 = u * (u * (1 + u) ^ 2) := by ring
    _ ≤ u * (27 / 8 * (1 + 2 / 3 * u) ^ 3) := by
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hu
    _ = 27 / 8 * u * (1 + 2 / 3 * u) ^ 3 := by ring
theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := by
  unfold nearSet
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
theorem sum_comp_injOn_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hinj : Set.InjOn d S)
    {φ : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) {c : ℝ} (hc : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ c) :
    ∑ n ∈ S, φ (d n) ≤ c := by
  classical
  rw [← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ _)
    (fun j _ _ => hφ j)).trans (hc _)
theorem sum_le_quarter_add {S : Finset ℕ} {g : ℕ → ℝ} {d : ℕ → ℕ} {B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hinj : Set.InjOn d S) (hB : ∀ n ∈ S, d n ≤ B) (h0 : ∀ n ∈ S, g n ≤ 1 / 4)
    (h1 : ∀ n ∈ S, 1 ≤ d n → g n ≤ c / (d n : ℝ)) :
    ∑ n ∈ S, g n ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
  classical
  set h : ℕ → ℝ := fun i => if i = 0 then 1 / 4 else c / (i : ℝ) with hh
  have hh0 : ∀ i, 0 ≤ h i := by
    intro i
    rw [hh]
    simp only
    split_ifs
    · norm_num
    · positivity
  have step1 : ∑ n ∈ S, g n ≤ ∑ n ∈ S, h (d n) := by
    apply Finset.sum_le_sum
    intro n hn
    rw [hh]
    simp only
    split_ifs with hd
    · exact h0 n hn
    · exact h1 n hn (Nat.one_le_iff_ne_zero.mpr hd)
  have step2 : ∑ n ∈ S, h (d n) = ∑ i ∈ S.image d, h i := (Finset.sum_image hinj).symm
  have step3 : ∑ i ∈ S.image d, h i ≤ ∑ i ∈ Finset.range (B + 1), h i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn))
    · exact fun j _ _ => hh0 j
  have step4 : ∑ i ∈ Finset.range (B + 1), h i = 1 / 4 + c * (harmonic B : ℝ) := by
    rw [Finset.sum_range_succ', hh]
    simp only [if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [add_comm, harmonic]
    push_cast
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  have step5 : (harmonic B : ℝ) ≤ 1 + Real.log (1 + B) := by
    refine (harmonic_le_one_add_log B).trans ?_
    have : Real.log (B : ℝ) ≤ Real.log (1 + B) := by
      rcases Nat.eq_zero_or_pos B with hB0 | hB0
      · subst hB0
        simp
      · exact Real.log_le_log (by exact_mod_cast hB0) (by linarith)
    linarith
  calc ∑ n ∈ S, g n ≤ ∑ i ∈ Finset.range (B + 1), h i := step1.trans (step2.le.trans step3)
    _ = 1 / 4 + c * (harmonic B : ℝ) := step4
    _ ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
        have := mul_le_mul_of_nonneg_left step5 hc
        linarith
theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) := by
  set g : ℕ → ℝ := fun n => psiL (T * (((n : ℝ) - A) / A)) with hg
  have hc : 0 ≤ A / T := by positivity
  have hAf : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA.le
  have hAf' : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
  have hinv : ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ |(n : ℝ) - A| → g n ≤ A / T / x := by
    intro n x hx hxn
    have hne : (n : ℝ) - A ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hxn
      linarith
    have hu : T * (((n : ℝ) - A) / A) ≠ 0 :=
      mul_ne_zero hT.ne' (div_ne_zero hne hA.ne')
    refine (psiL_le_inv hu).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hT, abs_of_pos hA]
    have hpos : 0 < |(n : ℝ) - A| := abs_pos.mpr hne
    rw [div_le_div_iff₀ (by positivity) hx]
    have : A * x ≤ A * |(n : ℝ) - A| := mul_le_mul_of_nonneg_left hxn hA.le
    calc 1 * x = x * T * A / (T * A) := by field_simp
      _ ≤ A / T * (T * (|(n : ℝ) - A| / A)) := by
          rw [div_le_iff₀ (by positivity)]
          have e : A / T * (T * (|(n : ℝ) - A| / A)) * (T * A) = A * |(n : ℝ) - A| * T := by
            field_simp
          rw [e]
          nlinarith
  have hlogB : Real.log (1 + (⌊A / 2⌋₊ : ℝ)) ≤ Real.log (1 + A) := by
    apply Real.log_le_log (by positivity)
    have := Nat.floor_le (show 0 ≤ A / 2 by positivity)
    linarith
  have hlow : ∑ n ∈ (nearSet A).filter (fun n => n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => ⌊A⌋₊ - n) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).1
      apply Nat.le_floor
      rw [Nat.cast_sub hn2]
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub hn2, abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hhigh : ∑ n ∈ (nearSet A).filter (fun n => ¬ n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => n - (⌊A⌋₊ + 1)) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).2
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply Nat.le_floor
      rw [Nat.cast_sub h4]
      push_cast
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub h4]
        push_cast
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (nearSet A) (fun n => n ≤ ⌊A⌋₊) g
  have hmul := mul_le_mul_of_nonneg_left hlogB hc
  have e : 2 * A / T * (1 + Real.log (1 + A)) = 2 * (A / T * (1 + Real.log (1 + A))) := by ring
  rw [← hsplit, e]
  nlinarith
theorem sum_inv_sq_shift_le {x₀ : ℝ} (hx : 0 < x₀) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (x₀ + j) ^ 2 ≤ 1 / x₀ ^ 2 + 1 / x₀ := by
  have key : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), 1 / (x₀ + j) ^ 2
      ≤ 1 / x₀ ^ 2 + 1 / x₀ - 1 / (x₀ + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < x₀ + N := by positivity
      have h2 : 0 < x₀ + ((N + 1 : ℕ) : ℝ) := by positivity
      have h3 : 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 / (x₀ + N) - 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        push_cast at h2
        nlinarith
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    have h1 := key N
    have h2 : 0 < 1 / (x₀ + N) := by positivity
    linarith
theorem sum_far_inv_sq_le {A : ℝ} (hA : 0 < A) (s : Finset ℤ) :
    ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A := by
  classical
  set Np : ℤ := ⌊3 * A / 2⌋ + 1 with hNp
  set Nm : ℤ := ⌈A / 2⌉ - 1 with hNm
  have hNp' : 3 * A / 2 < (Np : ℝ) := by
    rw [hNp]
    push_cast
    exact Int.lt_floor_add_one _
  have hNm' : (Nm : ℝ) < A / 2 := by
    rw [hNm]
    push_cast
    linarith [Int.ceil_lt_add_one (A / 2)]
  have hpt : ∀ n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
    intro n
    have hnn : 0 ≤ 1 / ((n : ℝ) - A) ^ 2 := by positivity
    have ha : 0 ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    have hb : 0 ≤ (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    by_cases hn : |(n : ℝ) - A| ≤ A / 2
    · rw [if_pos hn]
      linarith
    · rw [if_neg hn]
      rw [abs_le, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have h1 : (n : ℝ) < A / 2 := by linarith
        have h2 : n < ⌈A / 2⌉ := Int.lt_ceil.mpr h1
        have h3 : n ≤ Nm := by rw [hNm]; omega
        rw [if_pos h3]
        linarith
      · have h1 : 3 * A / 2 < (n : ℝ) := by linarith
        have h2 : ⌊3 * A / 2⌋ < n := Int.floor_lt.mpr h1
        have h3 : Np ≤ n := by rw [hNp]; omega
        rw [if_pos h3]
        linarith
  have hup : ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := (Np : ℝ) - A with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => Np ≤ n),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((n - Np).toNat) := by
      intro n hn
      have h1 : Np ≤ n := (Finset.mem_filter.mp hn).2
      have h2 : (((n - Np).toNat : ℤ) : ℝ) = (n : ℝ) - Np := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((n - Np).toNat : ℕ) : ℝ) = (((n - Np).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => Np ≤ n)) (fun n => (n - Np).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : Np ≤ n := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : Np ≤ n' := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
  have hlo : ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := A - (Nm : ℝ) with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => n ≤ Nm),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((Nm - n).toNat) := by
      intro n hn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp hn).2
      have h2 : (((Nm - n).toNat : ℤ) : ℝ) = (Nm : ℝ) - n := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((Nm - n).toNat : ℕ) : ℝ) = (((Nm - n).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => n ≤ Nm)) (fun n => (Nm - n).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : n' ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
  calc ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ ∑ n ∈ s, ((if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0)) := Finset.sum_le_sum fun n _ => hpt n
    _ = ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := Finset.sum_add_distrib
    _ ≤ (4 / A ^ 2 + 2 / A) + (4 / A ^ 2 + 2 / A) := add_le_add hup hlo
    _ ≤ 8 / A ^ 2 + 8 / A := by
        have : 0 ≤ 1 / A := by positivity
        have e1 : 2 / A = 2 * (1 / A) := by ring
        have e2 : 8 / A = 8 * (1 / A) := by ring
        have e3 : 4 / A ^ 2 = 4 * (1 / A ^ 2) := by ring
        have e4 : 8 / A ^ 2 = 8 * (1 / A ^ 2) := by ring
        rw [e1, e2, e3, e4]
        linarith
theorem far_nonneg (A : ℝ) (n : ℤ) :
    0 ≤ (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ) else 1 / ((n : ℝ) - A) ^ 2) := by
  split_ifs
  · exact le_rfl
  · positivity
theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  ⟨summable_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA),
    Real.tsum_le_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA)⟩
end LI
end BHB.M2
end
end Src_BHB_MainT2_LinearAux1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
