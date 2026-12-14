/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Tap
set_option maxHeartbeats 4000000
section Src_MarkedMainT2Diag

open MeasureTheory Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace Distinct67.MarkedGram
open BHB BHB.MT BHB.M2
def QrPoly (P : Polynomial ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  P.eval x * (1 - x) ^ r
def dFPoly (P : Polynomial ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  -(P.derivative.eval (1 - u)) * u ^ r + P.eval (1 - u) * ((r : ℝ) * u ^ (r - 1))
def Hmk (q kh : Polynomial ℝ) (r : ℕ) (w : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(1 - w), kh.eval v * dFPoly q r (w + v)
def kapSum (kh : Polynomial ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (Real.log (p : ℝ) / Real.log y) * kh.eval (Real.log (p : ℝ) / Real.log y)
def I_UU (P₁ P₂ : Polynomial ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, dFPoly P₁ r₁ w * dFPoly P₂ r₂ w * w ^ r₃
def I_MU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Hmk t₁.q t₁.kh r₁ w * dFPoly P₂ r₂ w * w ^ r₃)
    - (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), dFPoly t₁.q r₁ (v + w) * dFPoly P₂ r₂ (v + w) * (v + w) ^ r₃)
def I_MM (t₁ t₂ : MarkTerm) (r₁ r₂ r₃ : ℕ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Hmk t₁.q t₁.kh r₁ w * Hmk t₂.q t₂.kh r₂ w * w ^ r₃)
    - (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v),
            dFPoly t₁.q r₁ (v + w) * Hmk t₂.q t₂.kh r₂ (v + w) * (v + w) ^ r₃)
    - (∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'),
            Hmk t₁.q t₁.kh r₁ (w' + w) * dFPoly t₂.q r₂ (w' + w) * (w' + w) ^ r₃)
    + (∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), dFPoly t₁.q r₁ (v + w) * dFPoly t₂.q r₂ (v + w) * (v + w) ^ r₃)
    + (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                dFPoly t₁.q r₁ (v + w' + w) * dFPoly t₂.q r₂ (v + w' + w) * (v + w' + w) ^ r₃)
def I_marked (g : MarkedTap) (r₁ r₂ r₃ : ℕ) : ℝ :=
  I_UU g.f g.f r₁ r₂ r₃
    + (g.marks.map fun t₁ => I_MU t₁ g.f r₁ r₂ r₃).sum
    + (g.marks.map fun t₂ => I_MU t₂ g.f r₂ r₁ r₃).sum
    + (g.marks.map fun t₁ => (g.marks.map fun t₂ => I_MM t₁ t₂ r₁ r₂ r₃).sum).sum
namespace T2D
theorem poly_contDiff (p : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) p n
  simpa [Polynomial.coe_aeval_eq_eval] using h
theorem QrPoly_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) (r : ℕ) : QrPoly P r 0 = 0 := by
  unfold QrPoly
  rw [hP, zero_mul]
theorem contDiff_QrPoly (P : Polynomial ℝ) (r : ℕ) : ContDiff ℝ 2 (QrPoly P r) := by
  unfold QrPoly
  exact (poly_contDiff P 2).mul ((contDiff_const.sub contDiff_id).pow r)
theorem hasDerivAt_QrPoly (P : Polynomial ℝ) (r : ℕ) (x : ℝ) :
    HasDerivAt (QrPoly P r) (-dFPoly P r (1 - x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ r) ((r : ℝ) * (1 - x) ^ (r - 1) * (0 - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow r
  have h := (Polynomial.hasDerivAt P x).mul h1
  have e : QrPoly P r = (fun x => P.eval x) * (fun x : ℝ => (1 - x) ^ r) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold dFPoly
  rw [sub_sub_cancel]
  ring
theorem deriv_QrPoly (P : Polynomial ℝ) (r : ℕ) (x : ℝ) :
    deriv (QrPoly P r) x = -dFPoly P r (1 - x) :=
  (hasDerivAt_QrPoly P r x).deriv
theorem contDiff_dFPoly (P : Polynomial ℝ) (r : ℕ) : ContDiff ℝ 1 (dFPoly P r) := by
  unfold dFPoly
  have hsub : ContDiff ℝ 1 (fun u : ℝ => (1 : ℝ) - u) :=
    (contDiff_const (c := (1 : ℝ))).sub contDiff_id
  have h1 : ContDiff ℝ 1 (fun u : ℝ => P.derivative.eval (1 - u)) :=
    (poly_contDiff P.derivative 1).comp hsub
  have h2 : ContDiff ℝ 1 (fun u : ℝ => P.eval (1 - u)) :=
    (poly_contDiff P 1).comp hsub
  exact (h1.neg.mul (contDiff_id.pow r)).add (h2.mul (contDiff_const.mul (contDiff_id.pow (r - 1))))
theorem contDiff_one_integral_zero (g : ℝ → ℝ) (hg : Continuous g) :
    ContDiff ℝ 1 (fun w : ℝ => ∫ u in (0 : ℝ)..w, g u) := by
  rw [contDiff_one_iff_deriv]
  have hd : ∀ w : ℝ, HasDerivAt (fun w : ℝ => ∫ u in (0 : ℝ)..w, g u) (g w) w :=
    fun w => (hg.integral_hasStrictDerivAt 0 w).hasDerivAt
  refine ⟨fun w => (hd w).differentiableAt, ?_⟩
  have heq : deriv (fun w : ℝ => ∫ u in (0 : ℝ)..w, g u) = g := funext fun w => (hd w).deriv
  rw [heq]
  exact hg
theorem contDiff_one_integral_poly_shift (kh : Polynomial ℝ) (F : ℝ → ℝ) (hF : Continuous F) :
    ContDiff ℝ 1 (fun w : ℝ => ∫ v in (0 : ℝ)..(1 - w), kh.eval v * F (w + v)) := by
  have heq : (fun w : ℝ => ∫ v in (0 : ℝ)..(1 - w), kh.eval v * F (w + v))
      = fun w : ℝ =>
        ∑ k ∈ Finset.range (kh.natDegree + 1), ∑ j ∈ Finset.range (k + 1),
          (kh.coeff k * (k.choose j : ℝ) * (-w) ^ (k - j))
            * ((∫ u in (0 : ℝ)..1, u ^ j * F u) - ∫ u in (0 : ℝ)..w, u ^ j * F u) := by
    ext w
    have hshift : ∫ v in (0 : ℝ)..(1 - w), kh.eval v * F (w + v)
        = ∫ u in w..(1 : ℝ), kh.eval (u - w) * F u := by
      have h := intervalIntegral.integral_comp_add_left (f := fun u : ℝ => kh.eval (u - w) * F u)
        (a := (0 : ℝ)) (b := 1 - w) w
      have hl : w + (0 : ℝ) = w := add_zero w
      have hr : w + (1 - w) = 1 := by ring
      rw [hl, hr] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp [add_sub_cancel_left]
    rw [hshift]
    have hexp : ∀ u : ℝ, kh.eval (u - w) * F u
        = ∑ k ∈ Finset.range (kh.natDegree + 1), ∑ j ∈ Finset.range (k + 1),
            (kh.coeff k * (k.choose j : ℝ) * (-w) ^ (k - j)) * (u ^ j * F u) := by
      intro u
      rw [kh.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hcont : Continuous (fun u : ℝ => u ^ j * F u) := (continuous_pow j).mul hF
        have hi1 : IntervalIntegrable (fun u : ℝ => u ^ j * F u) volume 0 w :=
          hcont.intervalIntegrable 0 w
        have hi2 : IntervalIntegrable (fun u : ℝ => u ^ j * F u) volume w 1 :=
          hcont.intervalIntegrable w 1
        have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        linarith
      · intro j _
        exact (continuous_const.mul ((continuous_pow j).mul hF)).intervalIntegrable _ _
    · intro k _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_pow j).mul hF)
  rw [heq]
  refine ContDiff.sum fun k _ => ContDiff.sum fun j _ => ?_
  have hc1 : ContDiff ℝ 1 (fun w : ℝ => kh.coeff k * (k.choose j : ℝ) * (-w) ^ (k - j)) :=
    contDiff_const.mul (contDiff_id.neg.pow (k - j))
  have hc2 : ContDiff ℝ 1 (fun w : ℝ =>
      (∫ u in (0 : ℝ)..1, u ^ j * F u) - ∫ u in (0 : ℝ)..w, u ^ j * F u) :=
    contDiff_const.sub (contDiff_one_integral_zero _ ((continuous_pow j).mul hF))
  exact hc1.mul hc2
theorem contDiff_Hmk (q kh : Polynomial ℝ) (r : ℕ) : ContDiff ℝ 1 (Hmk q kh r) :=
  contDiff_one_integral_poly_shift kh (dFPoly q r) (contDiff_dFPoly q r).continuous
theorem exists_bound_Icc_one (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|, abs_nonneg C, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_abs_self C)
theorem exists_C1_bound_Icc (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M₀) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv f x| ≤ M₁) := by
  obtain ⟨M₀, hM₀, h0⟩ := exists_bound_Icc_one f hf.continuous
  obtain ⟨M₁, hM₁, h1⟩ := exists_bound_Icc_one (deriv f) (hf.continuous_deriv le_rfl)
  exact ⟨M₀, M₁, hM₀, hM₁, h0, h1⟩
theorem exists_C2_bound_QrPoly (P : Polynomial ℝ) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |QrPoly P r x| + |deriv (QrPoly P r) x| + |deriv (deriv (QrPoly P r)) x| ≤ B := by
  have h2 := contDiff_QrPoly P r
  have h1 : ContDiff ℝ 1 (deriv (QrPoly P r)) := h2.deriv'
  have hc : Continuous (fun x =>
      |QrPoly P r x| + |deriv (QrPoly P r) x| + |deriv (deriv (QrPoly P r)) x|) :=
    ((continuous_abs.comp h2.continuous).add (continuous_abs.comp h1.continuous)).add
      (continuous_abs.comp h1.continuous_deriv_one)
  obtain ⟨B, hB0, hB⟩ := exists_bound_Icc_one _ hc
  exact ⟨B, hB0, fun x hx => (le_abs_self _).trans (hB x hx)⟩
theorem abs_kapSum_le (kh : Polynomial ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 2 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |kapSum kh y n| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_Icc_one (fun t => kh.eval t) kh.continuous
  refine ⟨K, hK0, fun y hy n hsq hny => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 : |kapSum kh y n| ≤ ∑ p ∈ n.primeFactors, (Real.log (p : ℝ) / Real.log y) * K := by
    unfold kapSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
    have hpn : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hp_dvd
    have hpy : (p : ℝ) ≤ y := hpn.trans hny
    have hmem : Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.log_nonneg hp1) hly.le,
        (div_le_one hly).mpr (Real.log_le_log (by linarith) hpy)⟩
    rw [abs_mul, abs_of_nonneg hmem.1]
    exact mul_le_mul_of_nonneg_left (hK _ hmem) hmem.1
  have h2 : ∑ p ∈ n.primeFactors, (Real.log (p : ℝ) / Real.log y) * K
      = (Real.log (n : ℝ) / Real.log y) * K := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_primeFactors_log_eq_of_squarefree hsq]
  have h3 : Real.log (n : ℝ) / Real.log y ≤ 1 :=
    (div_le_one hly).mpr (Real.log_le_log hn0 hny)
  calc |kapSum kh y n| ≤ (Real.log (n : ℝ) / Real.log y) * K := h2 ▸ h1
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right h3 hK0
    _ = K := one_mul K
theorem sum_prime_log_div_C1 : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ,
    0 ≤ V → ∀ M₀ M₁ : ℝ, (∀ s ∈ Set.Icc 0 V, |G s| ≤ M₀) →
    (∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁) →
    |∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ) / (p : ℝ)) * G (Real.log (p : ℝ))
      - ∫ s in (0 : ℝ)..V, G s| ≤ A * (M₀ + V * M₁) := by
  obtain ⟨A, hA0, hA⟩ := BHB.MTP.sum_prime_log_div_C1_cplx
  refine ⟨A, hA0, fun G hG V hV M₀ M₁ h0 h1 => ?_⟩
  have hGc : ContDiff ℝ 1 (fun s : ℝ => (G s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hG
  have hderiv : ∀ s : ℝ, deriv (fun t : ℝ => (G t : ℂ)) s = ((deriv G s : ℝ) : ℂ) := fun s => by
    have hd : HasDerivAt G (deriv G s) s := (hG.differentiable one_ne_zero s).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd).deriv
  have hc := hA (fun s => (G s : ℂ)) hGc V hV M₀ M₁
    (fun s hs => by simpa [Complex.norm_real, Real.norm_eq_abs] using h0 s hs)
    (fun s hs => by rw [hderiv, Complex.norm_real, Real.norm_eq_abs]; exact h1 s hs)
  have hcast : ((∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ) / (p : ℝ)) * G (Real.log (p : ℝ))
      - ∫ s in (0 : ℝ)..V, G s : ℝ) : ℂ)
      = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
          ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * ((G (Real.log (p : ℝ)) : ℝ) : ℂ)
        - ∫ s in (0 : ℝ)..V, ((G s : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => by push_cast; rfl
    · exact (intervalIntegral.integral_ofReal (f := G) (a := (0 : ℝ)) (b := V)).symm
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc
theorem sum_prime_log_div_mul_sub_one_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A := by
  obtain ⟨A, hA0, hA⟩ := BHB.MTP.sum_prime_log_sq_div_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2, by positivity, fun N => ?_⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 :=
        Finset.sum_le_sum fun p hp => BHB.MTP.SF.log_div_le (Finset.mem_filter.mp hp).2
    _ = (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) / Real.log 2 := by
        rw [Finset.sum_div]
    _ ≤ A / Real.log 2 := div_le_div_of_nonneg_right (hA N) hl2.le
theorem sum_prime_log_div_sq_sub_one_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ A := by
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_div_mul_sub_one_le
  refine ⟨2 * A, by positivity, fun N => ?_⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          2 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        have hpos : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) := by nlinarith
        have hmul : 0 ≤ Real.log (p : ℝ) * (((p : ℝ) - 1) * ((p : ℝ) - 2)) := mul_nonneg hlp hpos
        linarith
    _ = 2 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * A := mul_le_mul_of_nonneg_left (hA N) (by norm_num)
theorem sum_prime_log_sq_div_sq_sub_one_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 ≤ A := by
  obtain ⟨A, hA0, hA⟩ := BHB.MTP.sum_prime_log_sq_div_le
  refine ⟨2 * A, by positivity, fun N => ?_⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          2 * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have hlp : 0 ≤ Real.log (p : ℝ) ^ 2 := sq_nonneg _
        rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        have hpos : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) := by nlinarith
        have hmul : 0 ≤ Real.log (p : ℝ) ^ 2 * (((p : ℝ) - 1) * ((p : ℝ) - 2)) := mul_nonneg hlp hpos
        linarith
    _ = 2 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * A := mul_le_mul_of_nonneg_left (hA N) (by norm_num)
theorem sum_prime_log_div_sub_one_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.log x + A := by
  obtain ⟨A₁, hA₁, h1⟩ := BHB.MTP.sum_prime_log_div_le
  obtain ⟨A₂, hA₂, h2⟩ := sum_prime_log_div_mul_sub_one_le
  refine ⟨A₁ + A₂, by positivity, fun x hx => ?_⟩
  have hsplit : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
      = (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ))
        + ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hsplit]
  linarith [h1 x hx, h2 ⌊x⌋₊]
theorem sum_cw_dvd_prime_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m), SQ.cw m
      ≤ 1 / ((p : ℝ) - 1) * ∑ m ∈ Finset.Icc 1 N, SQ.cw m := by
  have h := SQ.sum_dvd_prime_le (g := fun _ => (0 : ℝ)) (fun _ _ => le_rfl) hp N
  have hpprod : ∀ k : ℕ, pprod (fun _ => (0 : ℝ)) k = 1 := fun k => by
    unfold pprod
    simp
  simp only [hpprod, mul_one, add_zero] at h
  exact h
theorem sum_prime_log_div_scaled (G₀ : ℝ → ℝ) (hG₀ : ContDiff ℝ 1 G₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      |∑ p ∈ (Finset.Icc 1 ⌊Real.exp (a * Real.log y)⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / Real.log y)
        - Real.log y * ∫ v in (0 : ℝ)..a, G₀ v| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_div_C1
  obtain ⟨M₀, M₁, hM₀, hM₁, h0, h1⟩ := exists_C1_bound_Icc G₀ hG₀
  refine ⟨A * (M₀ + M₁), by positivity, fun y hy a ha => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set V : ℝ := a * Real.log y with hV_def
  have hV : 0 ≤ V := mul_nonneg ha.1 hly.le
  set G : ℝ → ℝ := fun s => G₀ (s / Real.log y) with hG_def
  have hG : ContDiff ℝ 1 G := hG₀.comp (contDiff_id.div_const _)
  have hdG : ∀ s : ℝ, deriv G s = deriv G₀ (s / Real.log y) / Real.log y := fun s => by
    have hGd : HasDerivAt G₀ (deriv G₀ (s / Real.log y)) (s / Real.log y) :=
      (hG₀.differentiable one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun v : ℝ => v / Real.log y) (1 / Real.log y) s :=
      (hasDerivAt_id' s).div_const _
    have hc := hGd.comp s hin
    have e : G = G₀ ∘ fun v : ℝ => v / Real.log y := rfl
    rw [e, hc.deriv]
    ring
  have hG0 : ∀ s ∈ Set.Icc 0 V, |G s| ≤ M₀ := fun s hs => by
    apply h0
    refine ⟨div_nonneg hs.1 hly.le, (div_le_one hly).mpr ?_⟩
    exact hs.2.trans (by nlinarith [ha.2])
  have hG1 : ∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁ / Real.log y := fun s hs => by
    rw [hdG, abs_div, abs_of_pos hly]
    refine div_le_div_of_nonneg_right (h1 _ ?_) hly.le
    refine ⟨div_nonneg hs.1 hly.le, (div_le_one hly).mpr ?_⟩
    exact hs.2.trans (by nlinarith [ha.2])
  have hint : ∫ s in (0 : ℝ)..V, G s = Real.log y * ∫ v in (0 : ℝ)..a, G₀ v := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := V) (f := G₀) hly.ne'
    rw [zero_div, hV_def, mul_div_cancel_right₀ a hly.ne', smul_eq_mul] at h
    exact h
  have hmain := hA G hG V hV M₀ (M₁ / Real.log y) hG0 hG1
  rw [hint] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hA0)
  have hVM : V * (M₁ / Real.log y) = a * M₁ := by
    rw [hV_def]
    field_simp
  rw [hVM]
  nlinarith [ha.2, hM₁]
theorem sqfree_sum0_shifted (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      |∑ m ∈ Finset.Icc 1 ⌊Real.exp ((1 - s) * Real.log y)⌋₊,
          SQ.cw m * Ψ (s + Real.log (m : ℝ) / Real.log y)
        - Real.log y * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w)| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨M₀, M₁, hM₀, hM₁, h0, h1⟩ := exists_C1_bound_Icc Ψ hΨ
  refine ⟨A * (M₀ + M₁), by positivity, fun y hy s hs => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set V : ℝ := (1 - s) * Real.log y with hV_def
  have hV : 0 ≤ V := mul_nonneg (by linarith [hs.2]) hly.le
  set G : ℝ → ℝ := fun v => Ψ (s + v / Real.log y) with hG_def
  have hG : ContDiff ℝ 1 G := hΨ.comp (contDiff_const.add (contDiff_id.div_const _))
  have hdG : ∀ v : ℝ, deriv G v = deriv Ψ (s + v / Real.log y) / Real.log y := fun v => by
    have hΨd : HasDerivAt Ψ (deriv Ψ (s + v / Real.log y)) (s + v / Real.log y) :=
      (hΨ.differentiable one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun t : ℝ => s + t / Real.log y) (1 / Real.log y) v := by
      simpa using (hasDerivAt_id' v).div_const (Real.log y) |>.const_add s
    have hc := hΨd.comp v hin
    have e : G = Ψ ∘ fun t : ℝ => s + t / Real.log y := rfl
    rw [e, hc.deriv]
    ring
  have hint : ∫ v in (0 : ℝ)..V, G v = Real.log y * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w) := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := V)
      (f := fun w : ℝ => Ψ (s + w)) hly.ne'
    rw [zero_div, hV_def, mul_div_cancel_right₀ (1 - s) hly.ne', smul_eq_mul] at h
    exact h
  have hGV : |G V| ≤ M₀ := by
    simp only [hG_def, hV_def, mul_div_cancel_right₀ (1 - s) hly.ne']
    have : s + (1 - s) = 1 := by ring
    rw [this]
    exact h0 1 ⟨zero_le_one, le_rfl⟩
  have hint2 : ∫ v in (0 : ℝ)..V, |deriv G v| ≤ M₁ := by
    have hb : ∀ v ∈ Set.uIoc (0 : ℝ) V, ‖|deriv G v|‖ ≤ M₁ / Real.log y := by
      intro v hv
      rw [Set.uIoc_of_le hV] at hv
      rw [Real.norm_eq_abs, abs_abs, hdG, abs_div, abs_of_pos hly]
      have hmem : s + v / Real.log y ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by linarith [hs.1, div_nonneg hv.1.le hly.le], ?_⟩
        have hvl : v / Real.log y ≤ 1 - s := by
          rw [div_le_iff₀ hly]
          exact hv.2
        linarith
      exact div_le_div_of_nonneg_right (h1 _ hmem) hly.le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg hV, Real.norm_eq_abs] at hn
    calc (∫ v in (0 : ℝ)..V, |deriv G v|) ≤ |(∫ v in (0 : ℝ)..V, |deriv G v|)| := le_abs_self _
      _ ≤ M₁ / Real.log y * V := hn
      _ = (1 - s) * M₁ := by rw [hV_def]; field_simp
      _ ≤ 1 * M₁ := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hM₁
      _ = M₁ := one_mul M₁
  have hmain := hA G hG V hV
  rw [hint] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hGV hint2) hA0)
theorem sqfree_sum0_asymp (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / Real.log y)
        - Real.log y * ∫ u in (0 : ℝ)..1, Ψ u| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := sqfree_sum0_shifted Ψ hΨ
  refine ⟨C, hC0, fun y hy => ?_⟩
  have h := hC y hy 0 ⟨le_rfl, zero_le_one⟩
  have hy0 : 0 < y := by linarith
  simp only [sub_zero, one_mul, Real.exp_log hy0, zero_add] at h
  exact h
theorem sum_cw_mul_primeFactors_eq (N : ℕ) (F : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, SQ.cw n * F n * (∑ p ∈ n.primeFactors, g p)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (g p / ((p : ℝ) - 1))
            * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m), SQ.cw m * F (p * m) := by
  have hcomm : ∀ (n p : ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.primeFactors ↔
      n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n)
        ∧ p ∈ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n p
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hp, hpn, -⟩
      exact ⟨⟨⟨hn1, hnN⟩, hpn⟩, ⟨hp.pos, (Nat.le_of_dvd hn1 hpn).trans hnN⟩, hp⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hpn⟩, -, hp⟩
      exact ⟨⟨hn1, hnN⟩, hp, hpn, by omega⟩
  have h1 : ∑ n ∈ Finset.Icc 1 N, SQ.cw n * F n * (∑ p ∈ n.primeFactors, g p)
      = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors, SQ.cw n * F n * g p :=
    Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm' hcomm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), SQ.cw n * F n * g p
      = ∑ m ∈ Finset.Icc 1 (N / p), SQ.cw (p * m) * F (p * m) * g p := by
    refine Finset.sum_nbij' (fun n => n / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hpp.pos, Nat.div_le_div_right hnN⟩
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hpp.pos hm1, ?_⟩, dvd_mul_right p m⟩
      have := (Nat.le_div_iff_mul_le hpp.pos).mp hmN
      rwa [mul_comm]
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro m _
      exact Nat.mul_div_cancel_left m hpp.pos
    · intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  rw [hbij, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hpm : p ∣ m
  · simp only [hpm, not_true_eq_false, ↓reduceIte]
    have hnsq : ¬ Squarefree (p * m) := fun h =>
      hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpm)
    rw [SQ.cw_eq_zero hnsq]
    ring
  · simp only [hpm, not_false_eq_true, ↓reduceIte]
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm
    rw [SQ.cw_mul_of_coprime hcop, SQ.cw_prime hpp]
    ring
theorem sqfree_sum1_asymp (kh : Polynomial ℝ) (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / Real.log y)
          * kapSum kh y n
        - Real.log y * ∫ v in (0 : ℝ)..1, kh.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w)| ≤ C := by
  obtain ⟨M₀, -, hM₀, -, hΨ0, -⟩ := exists_C1_bound_Icc Ψ hΨ
  obtain ⟨K, hK0, hK⟩ := exists_bound_Icc_one (fun t => kh.eval t) kh.continuous
  obtain ⟨C₀, hC₀, hsum0⟩ := sqfree_sum0_shifted Ψ hΨ
  obtain ⟨A_cw, hAcw0, -, hAcwN⟩ := SQ.sum_cw_le
  obtain ⟨A_sq, hAsq0, hAsq⟩ := sum_prime_log_div_sq_sub_one_le
  obtain ⟨A_s1, hAs10, hAs1⟩ := sum_prime_log_div_sub_one_le
  obtain ⟨A_ms, hAms0, hAms⟩ := sum_prime_log_div_mul_sub_one_le
  set G₀ : ℝ → ℝ := fun v => kh.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w) with hG₀_def
  have hG₀_c : ContDiff ℝ 1 G₀ := by
    have h1 : ContDiff ℝ 1 (fun v : ℝ => ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w)) := by
      simpa using contDiff_one_integral_poly_shift 1 Ψ hΨ.continuous
    exact (poly_contDiff kh 1).mul h1
  obtain ⟨C_pr, hCpr0, hpr⟩ := sum_prime_log_div_scaled G₀ hG₀_c
  refine ⟨K * M₀ * (A_cw + 1) * A_sq + K * C₀ * (1 + A_s1) + K * M₀ * A_ms + C_pr,
    by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := BHB.M2.one_le_log hy
  have hly0 : 0 < Real.log y := by linarith
  set ly := Real.log y with hly_def
  set Pset := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime with hPset_def
  have hrew : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly) * kapSum kh y n
      = ∑ p ∈ Pset, ((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
          * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly) :=
    sum_cw_mul_primeFactors_eq ⌊y⌋₊ (fun n => Ψ (Real.log (n : ℝ) / ly))
      (fun p => (Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly))
  set mainInt : ℕ → ℝ := fun p => ly * ∫ w in (0 : ℝ)..(1 - Real.log (p : ℝ) / ly),
    Ψ (Real.log (p : ℝ) / ly + w)
  have hup_mem : ∀ p ∈ Pset, Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast h1.1
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp h1.2
    exact ⟨div_nonneg (Real.log_natCast_nonneg p) hly0.le,
      (div_le_one hly0).mpr (Real.log_le_log hp0 hpy)⟩
  have hinner : ∀ p ∈ Pset,
      |(∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
          SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)) - mainInt p|
        ≤ M₀ * (A_cw + ly) / ((p : ℝ) - 1) + C₀ := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hpmem := hup_mem p hp
    set up : ℝ := Real.log (p : ℝ) / ly with hup_def
    have hfl : ⌊Real.exp ((1 - up) * ly)⌋₊ = ⌊y⌋₊ / p := by
      have he : Real.exp ((1 - up) * ly) = y / (p : ℝ) := by
        have e1 : (1 - up) * ly = ly - Real.log (p : ℝ) := by
          rw [hup_def]; field_simp
        rw [e1, Real.exp_sub, Real.exp_log hy0, Real.exp_log hp0]
      rw [he, Nat.floor_div_natCast]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (⌊y⌋₊ / p)) (fun m => ¬ p ∣ m)
      (fun m => SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly))
    have hdvd : |∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ ¬ p ∣ m),
          SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)|
        ≤ M₀ * (A_cw + ly) / ((p : ℝ) - 1) := by
      have hfilt : (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ ¬ p ∣ m)
          = (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => p ∣ m) := by
        ext m; simp
      rw [hfilt]
      calc |∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)|
          ≤ ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => p ∣ m),
              SQ.cw m * M₀ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            have hpm_pos : 0 < p * m := Nat.mul_pos hpp.pos hm1.1
            have hpm_le : ((p * m : ℕ) : ℝ) ≤ y := by
              have h1 : p * m ≤ ⌊y⌋₊ := by
                calc p * m ≤ p * (⌊y⌋₊ / p) := Nat.mul_le_mul_left p hm1.2
                  _ ≤ ⌊y⌋₊ := Nat.mul_div_le ⌊y⌋₊ p
              exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (Nat.floor_le hy0.le)
            have hmem : Real.log ((p * m : ℕ) : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (Real.log_natCast_nonneg _) hly0.le,
                (div_le_one hly0).mpr (Real.log_le_log (by exact_mod_cast hpm_pos) hpm_le)⟩
            rw [abs_mul, abs_of_nonneg (SQ.cw_nonneg m)]
            exact mul_le_mul_of_nonneg_left (hΨ0 _ hmem) (SQ.cw_nonneg m)
        _ = M₀ * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => p ∣ m), SQ.cw m := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ M₀ * (1 / ((p : ℝ) - 1) * ∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / p), SQ.cw m) :=
            mul_le_mul_of_nonneg_left (sum_cw_dvd_prime_le hpp _) hM₀
        _ ≤ M₀ * (1 / ((p : ℝ) - 1) * (A_cw + ly)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hM₀
            have hN := hAcwN (⌊y⌋₊ / p)
            have hlogN : Real.log ((⌊y⌋₊ / p : ℕ) : ℝ) ≤ ly := by
              rcases Nat.eq_zero_or_pos (⌊y⌋₊ / p) with h0 | hpos
              · rw [h0]; simp; linarith
              · have hle : ((⌊y⌋₊ / p : ℕ) : ℝ) ≤ y :=
                  ((Nat.cast_le (α := ℝ)).mpr (Nat.div_le_self _ _)).trans (Nat.floor_le hy0.le)
                exact Real.log_le_log (by exact_mod_cast hpos) hle
            linarith
        _ = M₀ * (A_cw + ly) / ((p : ℝ) - 1) := by ring
    have hfull : |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / p), SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)
          - mainInt p| ≤ C₀ := by
      have hcongr : ∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / p), SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)
          = ∑ m ∈ Finset.Icc 1 ⌊Real.exp ((1 - up) * ly)⌋₊,
              SQ.cw m * Ψ (up + Real.log (m : ℝ) / ly) := by
        rw [hfl]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [Nat.cast_mul, Real.log_mul hp0.ne' hm0, add_div]
      rw [hcongr]
      exact hsum0 y hy2 up hpmem
    have hsub : (∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
            SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)) - mainInt p
        = (∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / p), SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly) - mainInt p)
          - ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly) := by
      linarith
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  have hstep1 : |∑ p ∈ Pset, ((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
          * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)) - mainInt p)|
      ≤ K * M₀ * (A_cw + 1) * A_sq + K * C₀ * (1 + A_s1) := by
    have hterm : ∀ p ∈ Pset,
        |((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
          * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)) - mainInt p)|
        ≤ K * M₀ * (A_cw + 1) * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
          + (K * C₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have hkh : |kh.eval (Real.log (p : ℝ) / ly)| ≤ K := hK _ (hup_mem p hp)
      have hfac : |(Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1)|
          ≤ K * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))) := by
        rw [abs_div, abs_mul, abs_div, abs_of_nonneg hlp0, abs_of_pos hly0, abs_of_pos hp1]
        have : Real.log (p : ℝ) / ly * |kh.eval (Real.log (p : ℝ) / ly)| / ((p : ℝ) - 1)
            ≤ Real.log (p : ℝ) / ly * K / ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkh (by positivity)) hp1.le
        refine this.trans (le_of_eq ?_)
        field_simp
      have hAcw_ly : (A_cw + ly) / ly ≤ A_cw + 1 := by
        rw [add_div, div_self hly0.ne']
        have : A_cw / ly ≤ A_cw := div_le_self hAcw0 hly1
        linarith
      rw [abs_mul]
      calc |(Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1)|
            * |_ - mainInt p|
          ≤ (K * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))))
              * (M₀ * (A_cw + ly) / ((p : ℝ) - 1) + C₀) :=
            mul_le_mul hfac (hinner p hp) (abs_nonneg _) (by positivity)
        _ = K * M₀ * ((A_cw + ly) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (K * C₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
            field_simp
        _ ≤ K * M₀ * (A_cw + 1) * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (K * C₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAcw_ly (by positivity)) (by positivity)
    calc |∑ p ∈ Pset, _|
        ≤ ∑ p ∈ Pset, (K * M₀ * (A_cw + 1) * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
            + (K * C₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = K * M₀ * (A_cw + 1) * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
            + (K * C₀ / ly) * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K * M₀ * (A_cw + 1) * A_sq + (K * C₀ / ly) * (ly + A_s1) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hAsq ⌊y⌋₊) (by positivity))
            (mul_le_mul_of_nonneg_left (hAs1 y (by linarith)) (by positivity))
      _ ≤ K * M₀ * (A_cw + 1) * A_sq + K * C₀ * (1 + A_s1) := by
          refine add_le_add le_rfl ?_
          have hdiv : (ly + A_s1) / ly ≤ 1 + A_s1 := by
            rw [add_div, div_self hly0.ne']
            linarith [div_le_self hAs10 hly1]
          have : (K * C₀ / ly) * (ly + A_s1) = K * C₀ * ((ly + A_s1) / ly) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hmainInt_bd : ∀ p ∈ Pset, |mainInt p| ≤ ly * M₀ := by
    intro p hp
    have hmem := hup_mem p hp
    have h1u : 0 ≤ 1 - Real.log (p : ℝ) / ly := by linarith [hmem.2]
    have hint_bd : |∫ w in (0 : ℝ)..(1 - Real.log (p : ℝ) / ly),
        Ψ (Real.log (p : ℝ) / ly + w)| ≤ M₀ * (1 - Real.log (p : ℝ) / ly) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀)
        (a := (0 : ℝ)) (b := 1 - Real.log (p : ℝ) / ly)
        (f := fun w => Ψ (Real.log (p : ℝ) / ly + w)) fun w hw => by
          rw [Set.uIoc_of_le h1u] at hw
          rw [Real.norm_eq_abs]
          exact hΨ0 _ ⟨by linarith [hmem.1, hw.1], by linarith [hw.2]⟩
      rw [sub_zero, abs_of_nonneg h1u, Real.norm_eq_abs] at h
      exact h
    show |ly * ∫ w in (0 : ℝ)..(1 - Real.log (p : ℝ) / ly), Ψ (Real.log (p : ℝ) / ly + w)| ≤ ly * M₀
    rw [abs_mul, abs_of_pos hly0]
    calc ly * |∫ w in (0 : ℝ)..(1 - Real.log (p : ℝ) / ly), Ψ (Real.log (p : ℝ) / ly + w)|
        ≤ ly * (M₀ * (1 - Real.log (p : ℝ) / ly)) := mul_le_mul_of_nonneg_left hint_bd hly0.le
      _ ≤ ly * (M₀ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [hmem.1]) hM₀) hly0.le
      _ = ly * M₀ := by ring
  have hstep2 : |∑ p ∈ Pset,
        (((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1)) * mainInt p
          - (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / ly))| ≤ K * M₀ * A_ms := by
    calc |∑ p ∈ Pset, _|
        ≤ ∑ p ∈ Pset, K * M₀ * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          have hdiff : ((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
                * mainInt p - (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / ly)
              = (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
                * (kh.eval (Real.log (p : ℝ) / ly) * (mainInt p / ly)) := by
            simp only [hG₀_def, mainInt]
            field_simp
            ring
          rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hlp0 (by nlinarith)), abs_mul,
            abs_div, abs_of_pos hly0]
          have hm : |mainInt p| / ly ≤ M₀ := by
            rw [div_le_iff₀ hly0]
            linarith [hmainInt_bd p hp]
          have hkh : |kh.eval (Real.log (p : ℝ) / ly)| ≤ K := hK _ (hup_mem p hp)
          calc (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
                * (|kh.eval (Real.log (p : ℝ) / ly)| * (|mainInt p| / ly))
              ≤ (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * (K * M₀) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hkh hm (by positivity) hK0)
                  (div_nonneg hlp0 (by nlinarith))
            _ = K * M₀ * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ = K * M₀ * ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ K * M₀ * A_ms := mul_le_mul_of_nonneg_left (hAms ⌊y⌋₊) (by positivity)
  have hstep3 : |∑ p ∈ Pset, (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / ly)
      - ly * ∫ v in (0 : ℝ)..1, G₀ v| ≤ C_pr := by
    have h := hpr y hy2 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, Real.exp_log hy0] at h
    exact h
  rw [hrew]
  have htot : (∑ p ∈ Pset, ((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
          * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly))
        - ly * ∫ v in (0 : ℝ)..1, G₀ v
      = (∑ p ∈ Pset, ((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1))
          * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun m => ¬ p ∣ m),
              SQ.cw m * Ψ (Real.log ((p * m : ℕ) : ℝ) / ly)) - mainInt p))
        + (∑ p ∈ Pset,
            (((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1)) * mainInt p
              - (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / ly)))
        + (∑ p ∈ Pset, (Real.log (p : ℝ) / (p : ℝ)) * G₀ (Real.log (p : ℝ) / ly)
            - ly * ∫ v in (0 : ℝ)..1, G₀ v) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [show (∫ v in (0 : ℝ)..1, kh.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w))
      = ∫ v in (0 : ℝ)..1, G₀ v from rfl, htot]
  exact (abs_add_three _ _ _).trans (by linarith)
theorem sum_cw_mul_primeFactors_offdiag_eq (N : ℕ) (F : ℕ → ℝ) (g₁ g₂ : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, SQ.cw n * F n
        * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (g₁ p / ((p : ℝ) - 1))
            * ∑ q ∈ ((Finset.Icc 1 (N / p)).filter (fun q => q.Prime ∧ q ≠ p)),
                (g₂ q / ((q : ℝ) - 1))
                  * ∑ m ∈ (Finset.Icc 1 (N / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                      SQ.cw m * F (p * q * m) := by
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, SQ.cw n * F n
          * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (g₁ p / ((p : ℝ) - 1))
            * ∑ m₁ ∈ (Finset.Icc 1 (N / p)).filter (fun m₁ => ¬ p ∣ m₁),
                SQ.cw m₁ * F (p * m₁) * (∑ q ∈ m₁.primeFactors, g₂ q) := by
    have hcomm : ∀ (n p : ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.primeFactors ↔
        n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n)
          ∧ p ∈ (Finset.Icc 1 N).filter Nat.Prime := by
      intro n p
      simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hp, hpn, -⟩
        exact ⟨⟨⟨hn1, hnN⟩, hpn⟩, ⟨hp.pos, (Nat.le_of_dvd hn1 hpn).trans hnN⟩, hp⟩
      · rintro ⟨⟨⟨hn1, hnN⟩, hpn⟩, -, hp⟩
        exact ⟨⟨hn1, hnN⟩, hp, hpn, by omega⟩
    have h1 : ∑ n ∈ Finset.Icc 1 N, SQ.cw n * F n
            * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors,
            SQ.cw n * F n * (∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q) :=
      Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm' hcomm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
            SQ.cw n * F n * (∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
        = ∑ m₁ ∈ Finset.Icc 1 (N / p),
            SQ.cw (p * m₁) * F (p * m₁)
              * (∑ q ∈ (p * m₁).primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q) := by
      refine Finset.sum_nbij' (fun n => n / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn1
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hpp.pos, Nat.div_le_div_right hnN⟩
      · intro m hm
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hpp.pos hm1, ?_⟩, dvd_mul_right p m⟩
        have := (Nat.le_div_iff_mul_le hpp.pos).mp hmN
        rwa [mul_comm]
      · intro n hn
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro m _
        exact Nat.mul_div_cancel_left m hpp.pos
      · intro n hn
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
    rw [hbij, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    have hm₁_pos : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm₁).1; omega
    by_cases hpm : p ∣ m₁
    · simp only [hpm, not_true_eq_false, ↓reduceIte]
      have hnsq : ¬ Squarefree (p * m₁) := fun h =>
        hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpm)
      rw [SQ.cw_eq_zero hnsq]
      ring
    · simp only [hpm, not_false_eq_true, ↓reduceIte]
      have hcop : Nat.Coprime p m₁ := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm
      have hpf : (p * m₁).primeFactors.filter (fun q => q ≠ p) = m₁.primeFactors := by
        ext q
        simp only [Finset.mem_filter, Nat.primeFactors_mul hpp.ne_zero hm₁_pos, Finset.mem_union,
          hpp.primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hq, hne⟩
          · exact absurd rfl hne
          · exact hq
        · intro hq
          refine ⟨Or.inr hq, fun hqp => hpm ?_⟩
          rw [← hqp]
          exact Nat.dvd_of_mem_primeFactors hq
      rw [SQ.cw_mul_of_coprime hcop, SQ.cw_prime hpp, hpf, ← Finset.mul_sum]
      ring
  rw [hstep1]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  congr 1
  have h2 := sum_cw_mul_primeFactors_eq (N / p)
    (fun m₁ => if ¬ p ∣ m₁ then F (p * m₁) else 0) g₂
  have hL : ∑ m₁ ∈ (Finset.Icc 1 (N / p)).filter (fun m₁ => ¬ p ∣ m₁),
        SQ.cw m₁ * F (p * m₁) * (∑ q ∈ m₁.primeFactors, g₂ q)
      = ∑ m₁ ∈ Finset.Icc 1 (N / p),
          SQ.cw m₁ * (if ¬ p ∣ m₁ then F (p * m₁) else 0) * (∑ q ∈ m₁.primeFactors, g₂ q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    split_ifs <;> ring
  rw [hL, h2]
  have hfilt : ((Finset.Icc 1 (N / p)).filter Nat.Prime).filter (fun q => q ≠ p)
      = (Finset.Icc 1 (N / p)).filter (fun q => q.Prime ∧ q ≠ p) := by
    ext q; simp [and_assoc]
  rw [← hfilt, Finset.sum_filter (s := (Finset.Icc 1 (N / p)).filter Nat.Prime)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqp : q.Prime := (Finset.mem_filter.mp hq).2
  have hdiv : N / p / q = N / (p * q) := Nat.div_div_eq_div_mul N p q
  split_ifs with hne
  · rw [hdiv]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpm_iff : ¬ p ∣ (q * m) ↔ ¬ p ∣ m := by
      constructor
      · intro h hpm; exact h (dvd_mul_of_dvd_right hpm q)
      · intro h hqm
        rcases hpp.dvd_mul.mp hqm with hpq | hpm
        · exact hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq).symm
        · exact h hpm
    by_cases hqm : q ∣ m
    · simp only [hqm, not_true_eq_false, and_false, ↓reduceIte]
    · by_cases hpm : p ∣ m
      · have hpm' : p ∣ q * m := dvd_mul_of_dvd_right hpm q
        simp only [hqm, hpm, hpm', not_false_eq_true, not_true_eq_false, false_and, ↓reduceIte,
          mul_zero]
      · have hpm' : ¬ p ∣ q * m := hpm_iff.mpr hpm
        simp only [hqm, hpm, hpm', not_false_eq_true, and_self, ↓reduceIte]
        rw [mul_assoc]
  · have hqp_eq : q = p := not_not.mp hne
    subst hqp_eq
    have hz : ∑ m ∈ (Finset.Icc 1 (N / q / q)).filter (fun m => ¬ q ∣ m),
        SQ.cw m * (if ¬ q ∣ q * m then F (q * (q * m)) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [dvd_mul_right]
    rw [hz, mul_zero]
theorem sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith
theorem sqfree_sum2_hm_approx (Ψ : ℝ → ℝ) (_hΨ : ContDiff ℝ 1 Ψ)
    {M₀ C₀ A_cw : ℝ} (hM₀ : 0 ≤ M₀)
    (hΨ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Ψ x| ≤ M₀)
    (hsum0 : ∀ y : ℝ, 2 ≤ y → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |∑ m ∈ Finset.Icc 1 ⌊Real.exp ((1 - s) * Real.log y)⌋₊,
          SQ.cw m * Ψ (s + Real.log (m : ℝ) / Real.log y)
        - Real.log y * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w)| ≤ C₀)
    (hAcwN : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, SQ.cw k ≤ A_cw + Real.log (N : ℝ))
    {y : ℝ} (hy : 3 ≤ y) {p q : ℕ} (hpp : p.Prime) (hqp : q.Prime)
    (hmem : Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
          SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / Real.log y))
        - Real.log y * ∫ w in (0 : ℝ)..(1 - (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)),
            Ψ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y + w)|
      ≤ M₀ * (A_cw + Real.log y) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) + C₀ := by
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hpq0 : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hpp.pos hqp.pos
  set ly := Real.log y
  set s := Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly with hs_def
  have hfl : ⌊Real.exp ((1 - s) * ly)⌋₊ = ⌊y⌋₊ / (p * q) := by
    have he : Real.exp ((1 - s) * ly) = y / ((p * q : ℕ) : ℝ) := by
      have e1 : (1 - s) * ly = ly - Real.log ((p * q : ℕ) : ℝ) := by
        rw [hs_def, Nat.cast_mul, Real.log_mul hp0.ne' hq0.ne']
        field_simp
      rw [e1, Real.exp_sub, Real.exp_log hy0, Real.exp_log hpq0]
    rw [he, Nat.floor_div_natCast]
  set Npq := ⌊y⌋₊ / (p * q)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Npq)
    (fun m => ¬ p ∣ m ∧ ¬ q ∣ m) (fun m => SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
  have hdvd : |∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => ¬ (¬ p ∣ m ∧ ¬ q ∣ m)),
        SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)|
      ≤ M₀ * (A_cw + ly) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) := by
    have hsub_u : (Finset.Icc 1 Npq).filter (fun m => ¬ (¬ p ∣ m ∧ ¬ q ∣ m))
        ⊆ (Finset.Icc 1 Npq).filter (fun m => p ∣ m)
          ∪ (Finset.Icc 1 Npq).filter (fun m => q ∣ m) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : p ∣ m
      · exact Or.inl ⟨hm.1, h1⟩
      · exact Or.inr ⟨hm.1, by tauto⟩
    have hcw_Npq : ∑ m ∈ Finset.Icc 1 Npq, SQ.cw m ≤ A_cw + ly := by
      have hN := hAcwN Npq
      have hlogN : Real.log (Npq : ℝ) ≤ ly := by
        rcases Nat.eq_zero_or_pos Npq with h0 | hpos
        · rw [h0]; simp; linarith
        · have hle : (Npq : ℝ) ≤ y :=
            ((Nat.cast_le (α := ℝ)).mpr (Nat.div_le_self _ _)).trans (Nat.floor_le hy0.le)
          exact Real.log_le_log (by exact_mod_cast hpos) hle
      linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      linarith
    calc |∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => ¬ (¬ p ∣ m ∧ ¬ q ∣ m)),
            SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)|
        ≤ ∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => ¬ (¬ p ∣ m ∧ ¬ q ∣ m)), SQ.cw m * M₀ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          have hpqm_pos : 0 < p * q * m := Nat.mul_pos (Nat.mul_pos hpp.pos hqp.pos) hm1.1
          have hpqm_le : ((p * q * m : ℕ) : ℝ) ≤ y := by
            have h1 : p * q * m ≤ ⌊y⌋₊ :=
              (Nat.mul_le_mul_left (p * q) hm1.2).trans (Nat.mul_div_le ⌊y⌋₊ (p * q))
            exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (Nat.floor_le hy0.le)
          have hmem' : Real.log ((p * q * m : ℕ) : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Real.log_natCast_nonneg _) hly0.le,
              (div_le_one hly0).mpr (Real.log_le_log (by exact_mod_cast hpqm_pos) hpqm_le)⟩
          rw [abs_mul, abs_of_nonneg (SQ.cw_nonneg m)]
          exact mul_le_mul_of_nonneg_left (hΨ0 _ hmem') (SQ.cw_nonneg m)
      _ ≤ ∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => p ∣ m)
            ∪ (Finset.Icc 1 Npq).filter (fun m => q ∣ m), SQ.cw m * M₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun m _ _ =>
            mul_nonneg (SQ.cw_nonneg m) hM₀
      _ ≤ (∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => p ∣ m), SQ.cw m * M₀)
            + (∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => q ∣ m), SQ.cw m * M₀) :=
          sum_union_le_add _ _ _ fun m _ => mul_nonneg (SQ.cw_nonneg m) hM₀
      _ = M₀ * ((∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => p ∣ m), SQ.cw m)
            + (∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => q ∣ m), SQ.cw m)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ M₀ * ((1 / ((p : ℝ) - 1) * ∑ m ∈ Finset.Icc 1 Npq, SQ.cw m)
            + (1 / ((q : ℝ) - 1) * ∑ m ∈ Finset.Icc 1 Npq, SQ.cw m)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_cw_dvd_prime_le hpp Npq) (sum_cw_dvd_prime_le hqp Npq)) hM₀
      _ = M₀ * (∑ m ∈ Finset.Icc 1 Npq, SQ.cw m) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) := by
          ring
      _ ≤ M₀ * (A_cw + ly) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcw_Npq hM₀) (by positivity)
  have hfull : |∑ m ∈ Finset.Icc 1 Npq, SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)
      - ly * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w)| ≤ C₀ := by
    have hcongr : ∑ m ∈ Finset.Icc 1 Npq, SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)
        = ∑ m ∈ Finset.Icc 1 ⌊Real.exp ((1 - s) * ly)⌋₊,
            SQ.cw m * Ψ (s + Real.log (m : ℝ) / ly) := by
      rw [hfl]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hp0.ne' hq0.ne') hm0,
        Real.log_mul hp0.ne' hq0.ne', add_div, add_div, hs_def]
    rw [hcongr]
    exact hsum0 y hy2 s hmem
  have hsub : (∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
          SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
        - ly * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w)
      = (∑ m ∈ Finset.Icc 1 Npq, SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)
          - ly * ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w))
        - ∑ m ∈ (Finset.Icc 1 Npq).filter (fun m => ¬ (¬ p ∣ m ∧ ¬ q ∣ m)),
            SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly) := by
    linarith
  rw [hsub]
  exact (abs_sub _ _).trans (by linarith)
theorem sqfree_sum2_hin_p (kh₂ : Polynomial ℝ) (Φ₁ : ℝ → ℝ) (hΦ₁_c : ContDiff ℝ 1 Φ₁)
    {A_pC1 K₂ K₂' MΦ₀ MΦ₁ : ℝ} (hApC10 : 0 ≤ A_pC1) (hK₂0 : 0 ≤ K₂) (hK₂'0 : 0 ≤ K₂')
    (hMΦ₀ : 0 ≤ MΦ₀) (hMΦ₁ : 0 ≤ MΦ₁)
    (hpC1 : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V → ∀ M₀ M₁ : ℝ,
      (∀ s ∈ Set.Icc 0 V, |G s| ≤ M₀) → (∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁) →
      |∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ) / (p : ℝ)) * G (Real.log (p : ℝ)) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A_pC1 * (M₀ + V * M₁))
    (hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₂.eval x| ≤ K₂)
    (hK₂' : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₂.derivative.eval x| ≤ K₂')
    (hΦ₁0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Φ₁ x| ≤ MΦ₀)
    (hΦ₁1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv Φ₁ x| ≤ MΦ₁)
    {y : ℝ} (hy : 3 ≤ y) {p : ℕ} (hpp : p.Prime)
    (hpmem : Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
          (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / Real.log y)
            * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))
        - Real.log y * ∫ w' in (0 : ℝ)..(1 - Real.log (p : ℝ) / Real.log y),
            kh₂.eval w' * Φ₁ (Real.log (p : ℝ) / Real.log y + w')|
      ≤ A_pC1 * (K₂ * MΦ₀ + (K₂' * MΦ₀ + K₂ * MΦ₁)) := by
  have hy0 : 0 < y := by linarith
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set ly := Real.log y
  set up : ℝ := Real.log (p : ℝ) / ly with hup_def
  set V : ℝ := (1 - up) * ly with hV_def
  have hV : 0 ≤ V := mul_nonneg (by linarith [hpmem.2]) hly0.le
  have hfl : ⌊Real.exp V⌋₊ = ⌊y⌋₊ / p := by
    have he : Real.exp V = y / (p : ℝ) := by
      have e1 : V = ly - Real.log (p : ℝ) := by rw [hV_def, hup_def]; field_simp
      rw [e1, Real.exp_sub, Real.exp_log hy0, Real.exp_log hp0]
    rw [he, Nat.floor_div_natCast]
  set G : ℝ → ℝ := fun s => kh₂.eval (s / ly) * Φ₁ (up + s / ly) with hG_def
  have hG : ContDiff ℝ 1 G :=
    ((poly_contDiff kh₂ 1).comp (contDiff_id.div_const _)).mul
      (hΦ₁_c.comp (contDiff_const.add (contDiff_id.div_const _)))
  have hdG : ∀ s : ℝ, deriv G s
      = (kh₂.derivative.eval (s / ly) * Φ₁ (up + s / ly)
          + kh₂.eval (s / ly) * deriv Φ₁ (up + s / ly)) / ly := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => kh₂.eval (t / ly))
        (kh₂.derivative.eval (s / ly) * (1 / ly)) s := by
      simpa [Function.comp_def] using
        (Polynomial.hasDerivAt kh₂ (s / ly)).comp s ((hasDerivAt_id' s).div_const ly)
    have h2 : HasDerivAt (fun t : ℝ => Φ₁ (up + t / ly))
        (deriv Φ₁ (up + s / ly) * (1 / ly)) s := by
      have hin : HasDerivAt (fun t : ℝ => up + t / ly) (1 / ly) s := by
        simpa using ((hasDerivAt_id' s).div_const ly).const_add up
      simpa [Function.comp_def] using ((hΦ₁_c.differentiable one_ne_zero _).hasDerivAt).comp s hin
    have h3 := h1.mul h2
    rw [show G = (fun t => kh₂.eval (t / ly)) * (fun t => Φ₁ (up + t / ly)) from rfl, h3.deriv]
    ring
  have hG0 : ∀ s ∈ Set.Icc 0 V, |G s| ≤ K₂ * MΦ₀ := fun s hs => by
    have h1 : s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hly0.le, (div_le_one hly0).mpr (hs.2.trans (by nlinarith [hpmem.1]))⟩
    have h2 : up + s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hpmem.1, h1.1], by
        have : s / ly ≤ 1 - up := (div_le_iff₀ hly0).mpr hs.2
        linarith⟩
    rw [hG_def, abs_mul]
    exact mul_le_mul (hK₂ _ h1) (hΦ₁0 _ h2) (abs_nonneg _) hK₂0
  have hG1 : ∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ (K₂' * MΦ₀ + K₂ * MΦ₁) / ly := fun s hs => by
    have h1 : s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hly0.le, (div_le_one hly0).mpr (hs.2.trans (by nlinarith [hpmem.1]))⟩
    have h2 : up + s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hpmem.1, h1.1], by
        have : s / ly ≤ 1 - up := (div_le_iff₀ hly0).mpr hs.2
        linarith⟩
    rw [hdG, abs_div, abs_of_pos hly0]
    refine div_le_div_of_nonneg_right ?_ hly0.le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hK₂' _ h1) (hΦ₁0 _ h2) (abs_nonneg _) hK₂'0
    · rw [abs_mul]; exact mul_le_mul (hK₂ _ h1) (hΦ₁1 _ h2) (abs_nonneg _) hK₂0
  have hint : ∫ s in (0 : ℝ)..V, G s = ly * ∫ w' in (0 : ℝ)..(1 - up), kh₂.eval w' * Φ₁ (up + w') := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := V)
      (f := fun w' : ℝ => kh₂.eval w' * Φ₁ (up + w')) hly0.ne'
    rw [zero_div, hV_def, mul_div_cancel_right₀ (1 - up) hly0.ne', smul_eq_mul] at h
    exact h
  have hmain := hpC1 G hG V hV (K₂ * MΦ₀) ((K₂' * MΦ₀ + K₂ * MΦ₁) / ly) hG0 hG1
  rw [hfl, hint] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hApC10)
  have hVM : V * ((K₂' * MΦ₀ + K₂ * MΦ₁) / ly) = (1 - up) * (K₂' * MΦ₀ + K₂ * MΦ₁) := by
    rw [hV_def]; field_simp
  rw [hVM]
  have hprod : 0 ≤ up * (K₂' * MΦ₀ + K₂ * MΦ₁) := mul_nonneg hpmem.1 (by positivity)
  linarith
theorem sqfree_sum2_hE01 (Ψ Φ₁ : ℝ → ℝ) (g₁ g₂ : ℕ → ℝ)
    {K₁ K₂ M₀ C₀ A_cw A_sq A_s1 y : ℝ}
    (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀)
    (hAcw0 : 0 ≤ A_cw) (hAsq0 : 0 ≤ A_sq) (hAs10 : 0 ≤ A_s1) (hy : 3 ≤ y)
    (hg₁_bd : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      |g₁ p / ((p : ℝ) - 1)| ≤ K₁ / Real.log y * (Real.log (p : ℝ) / ((p : ℝ) - 1)))
    (hg₂_bd : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
        |g₂ q / ((q : ℝ) - 1)| ≤ K₂ / Real.log y * (Real.log (q : ℝ) / ((q : ℝ) - 1)))
    (hm_approx : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
        |(∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
              SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / Real.log y))
            - Real.log y * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)|
          ≤ M₀ * (A_cw + Real.log y) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) + C₀)
    (hAsq : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ A_sq)
    (hsum_s1_y : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.log y * (1 + A_s1)) :
    |(∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                  SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / Real.log y))
      - (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * (Real.log y * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))|
      ≤ 2 * K₁ * K₂ * M₀ * (A_cw + 1) * A_sq * (1 + A_s1) + K₁ * K₂ * C₀ * (1 + A_s1) ^ 2 := by
  set ly := Real.log y
  have hly1 : 1 ≤ ly := BHB.M2.one_le_log hy
  have hly0 : 0 < ly := by linarith
  set Pset := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hQsub : ∀ p : ℕ, (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime ⊆ Pset := fun p q hq => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
  have hdiff : (∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                  SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
      - (∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1)) * (ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
      = ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                    SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
                  - ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hdiff]
  have hAcw_ly : (A_cw + ly) / ly ≤ A_cw + 1 := by
    rw [add_div, div_self hly0.ne']
    linarith [div_le_self hAcw0 hly1]
  have hterm : ∀ p ∈ Pset, |(g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                    SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
                  - ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))|
      ≤ (K₁ * K₂ * M₀ * (A_cw + 1) * (1 + A_s1)) * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
        + (K₁ * K₂ * M₀ * (A_cw + 1) * A_sq / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))
        + (K₁ * K₂ * C₀ * (1 + A_s1) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hqsum : |∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
            (g₂ q / ((q : ℝ) - 1))
              * ((∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                    SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
                  - ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))|
        ≤ K₂ * M₀ * (A_cw + ly) * (1 + A_s1) / ((p : ℝ) - 1)
          + K₂ * M₀ * (A_cw + ly) / ly * A_sq
          + K₂ * C₀ * (1 + A_s1) := by
      have hqsub' : (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p) ⊆ Pset :=
        fun q hq => hQsub p (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩)
      calc |∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p), _|
          ≤ ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
              (K₂ / ly * (Real.log (q : ℝ) / ((q : ℝ) - 1)))
                * (M₀ * (A_cw + ly) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) + C₀) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
            have hq_pr : q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hqp⟩
            have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
              have : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
              linarith
            have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
            rw [abs_mul]
            exact mul_le_mul (hg₂_bd p hp q hq_pr) (hm_approx p hp q hq)
              (abs_nonneg _) (by positivity)
        _ ≤ ∑ q ∈ Pset,
              (K₂ / ly * (Real.log (q : ℝ) / ((q : ℝ) - 1)))
                * (M₀ * (A_cw + ly) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) + C₀) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hqsub' fun q hq _ => ?_
            have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
              have : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              linarith
            have := Real.log_natCast_nonneg q
            positivity
        _ = (K₂ * M₀ * (A_cw + ly) / (ly * ((p : ℝ) - 1)))
              * (∑ q ∈ Pset, Real.log (q : ℝ) / ((q : ℝ) - 1))
            + (K₂ * M₀ * (A_cw + ly) / ly)
              * (∑ q ∈ Pset, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)
            + (K₂ * C₀ / ly) * (∑ q ∈ Pset, Real.log (q : ℝ) / ((q : ℝ) - 1)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq1 : (q : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              linarith
            field_simp
        _ ≤ (K₂ * M₀ * (A_cw + ly) / (ly * ((p : ℝ) - 1))) * (ly * (1 + A_s1))
            + (K₂ * M₀ * (A_cw + ly) / ly) * A_sq
            + (K₂ * C₀ / ly) * (ly * (1 + A_s1)) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left hsum_s1_y (by positivity)
            · exact mul_le_mul_of_nonneg_left hAsq (by positivity)
            · exact mul_le_mul_of_nonneg_left hsum_s1_y (by positivity)
        _ = K₂ * M₀ * (A_cw + ly) * (1 + A_s1) / ((p : ℝ) - 1)
            + K₂ * M₀ * (A_cw + ly) / ly * A_sq
            + K₂ * C₀ * (1 + A_s1) := by field_simp
    rw [abs_mul]
    calc |g₁ p / ((p : ℝ) - 1)| * |∑ q ∈ _, _|
        ≤ (K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1)))
            * (K₂ * M₀ * (A_cw + ly) * (1 + A_s1) / ((p : ℝ) - 1)
              + K₂ * M₀ * (A_cw + ly) / ly * A_sq
              + K₂ * C₀ * (1 + A_s1)) :=
          mul_le_mul (hg₁_bd p hp) hqsum (abs_nonneg _) (by positivity)
      _ = K₁ * K₂ * M₀ * ((A_cw + ly) / ly) * (1 + A_s1)
            * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
          + (K₁ * K₂ * M₀ * ((A_cw + ly) / ly) * A_sq / ly)
            * (Real.log (p : ℝ) / ((p : ℝ) - 1))
          + (K₁ * K₂ * C₀ * (1 + A_s1) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
          field_simp
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAcw_ly (by positivity)) (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hAcw_ly (by positivity)) hAsq0) hly0.le) (by positivity)
  calc |∑ p ∈ Pset, _|
      ≤ ∑ p ∈ Pset, ((K₁ * K₂ * M₀ * (A_cw + 1) * (1 + A_s1))
            * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
          + (K₁ * K₂ * M₀ * (A_cw + 1) * A_sq / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))
          + (K₁ * K₂ * C₀ * (1 + A_s1) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (K₁ * K₂ * M₀ * (A_cw + 1) * (1 + A_s1))
          * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
        + (K₁ * K₂ * M₀ * (A_cw + 1) * A_sq / ly)
          * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1))
        + (K₁ * K₂ * C₀ * (1 + A_s1) / ly)
          * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (K₁ * K₂ * M₀ * (A_cw + 1) * (1 + A_s1)) * A_sq
        + (K₁ * K₂ * M₀ * (A_cw + 1) * A_sq / ly) * (ly * (1 + A_s1))
        + (K₁ * K₂ * C₀ * (1 + A_s1) / ly) * (ly * (1 + A_s1)) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hAsq (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum_s1_y (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum_s1_y (by positivity)
    _ = 2 * K₁ * K₂ * M₀ * (A_cw + 1) * A_sq * (1 + A_s1)
        + K₁ * K₂ * C₀ * (1 + A_s1) ^ 2 := by field_simp; ring
theorem sqfree_sum2_hE23 (kh₂ : Polynomial ℝ) (Φ₁ : ℝ → ℝ) (g₁ g₂ : ℕ → ℝ)
    {K₁ K₂ M₀ A_ms A_s1 y : ℝ}
    (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (hM₀ : 0 ≤ M₀) (hAms0 : 0 ≤ A_ms) (hAs10 : 0 ≤ A_s1)
    (hy : 3 ≤ y)
    (hg₂_eq : ∀ q, g₂ q = Real.log (q : ℝ) / Real.log y * kh₂.eval (Real.log (q : ℝ) / Real.log y))
    (hg₁_bd : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      |g₁ p / ((p : ℝ) - 1)| ≤ K₁ / Real.log y * (Real.log (p : ℝ) / ((p : ℝ) - 1)))
    (hg₂_mem : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
        Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 ∧
        Real.log (q : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1)
    (hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₂.eval x| ≤ K₂)
    (hΦ₁_M0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Φ₁ s| ≤ M₀)
    (hAms : ∀ N : ℕ, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A_ms)
    (hsum_s1_y : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.log y * (1 + A_s1)) :
    |(∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (g₂ q / ((q : ℝ) - 1))
              * (Real.log y * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))
      - (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / Real.log y)
              * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))|
      ≤ K₁ * K₂ * M₀ * A_ms * (1 + A_s1) := by
  set ly := Real.log y
  have hly1 : 1 ≤ ly := BHB.M2.one_le_log hy
  have hly0 : 0 < ly := by linarith
  set Pset := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hdiff : (∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (g₂ q / ((q : ℝ) - 1)) * (ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
      - (∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
              * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
      = ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))
              * (kh₂.eval (Real.log (q : ℝ) / ly)
                * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [hg₂_eq q]
    field_simp
    ring
  rw [hdiff]
  calc |∑ p ∈ Pset, _|
      ≤ ∑ p ∈ Pset, (K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1))) * (K₂ * M₀ * A_ms) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          linarith
        have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        rw [abs_mul]
        refine mul_le_mul (hg₁_bd p hp) ?_ (abs_nonneg _)
          (mul_nonneg (div_nonneg hK₁0 hly0.le) (div_nonneg hlp0 hp1.le))
        calc |∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime, _|
            ≤ ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                K₂ * M₀ * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
              have hqp : q.Prime := (Finset.mem_filter.mp hq).2
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
              have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
              have hbd := hg₂_mem p hp q hq
              have hqpos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlq0 hqpos.le)]
              have h1 := mul_le_mul (hK₂ _ hbd.2) (hΦ₁_M0 _ hbd.1) (abs_nonneg _) hK₂0
              calc (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))
                    * (|kh₂.eval (Real.log (q : ℝ) / ly)| * |Φ₁ _|)
                  ≤ (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) * (K₂ * M₀) :=
                    mul_le_mul_of_nonneg_left h1 (div_nonneg hlq0 hqpos.le)
                _ = _ := by ring
          _ = K₂ * M₀ * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by rw [← Finset.mul_sum]
          _ ≤ K₂ * M₀ * A_ms := mul_le_mul_of_nonneg_left (hAms (⌊y⌋₊ / p)) (mul_nonneg hK₂0 hM₀)
    _ = (K₁ * K₂ * M₀ * A_ms / ly) * ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (K₁ * K₂ * M₀ * A_ms / ly) * (ly * (1 + A_s1)) :=
        mul_le_mul_of_nonneg_left hsum_s1_y (by positivity)
    _ = K₁ * K₂ * M₀ * A_ms * (1 + A_s1) := by field_simp
theorem sqfree_sum2_hE34 (kh₁ kh₂ : Polynomial ℝ) (Φ₁ : ℝ → ℝ) (g₁ : ℕ → ℝ)
    {K₁ K₂ M₀ A_ms A_pr y : ℝ}
    (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (hM₀ : 0 ≤ M₀) (_hAms0 : 0 ≤ A_ms) (hApr0 : 0 ≤ A_pr)
    (hy : 3 ≤ y)
    (hg₁_eq : ∀ p, g₁ p = Real.log (p : ℝ) / Real.log y * kh₁.eval (Real.log (p : ℝ) / Real.log y))
    (hup_mem : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1)
    (hg₂_mem : ∀ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
        Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 ∧
        Real.log (q : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1)
    (hK₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₁.eval x| ≤ K₁)
    (hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₂.eval x| ≤ K₂)
    (hΦ₁_M0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Φ₁ s| ≤ M₀)
    (hAms : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A_ms)
    (hsum_pr_y : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      ≤ Real.log y * (1 + A_pr)) :
    |(∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / Real.log y)
              * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))
      - (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ) / (p : ℝ)) * (kh₁.eval (Real.log (p : ℝ) / Real.log y) / Real.log y)
            * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / Real.log y)
                  * Φ₁ (Real.log (p : ℝ) / Real.log y + Real.log (q : ℝ) / Real.log y)))|
      ≤ K₁ * K₂ * M₀ * A_ms * (1 + A_pr) := by
  set ly := Real.log y
  have hly1 : 1 ≤ ly := BHB.M2.one_le_log hy
  have hly0 : 0 < ly := by linarith
  set Pset := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hQsub : ∀ p : ℕ, (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime ⊆ Pset := fun p q hq => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
  have hdiff : (∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
              * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
      - (∑ p ∈ Pset, (Real.log (p : ℝ) / (p : ℝ)) * (kh₁.eval (Real.log (p : ℝ) / ly) / ly)
        * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
            (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
              * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
      = ∑ p ∈ Pset,
          ((Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * (kh₁.eval (Real.log (p : ℝ) / ly) / ly))
            * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
                  * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)) := by
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hg₁_eq p]
    field_simp
    ring
  rw [hdiff]
  calc |∑ p ∈ Pset, _|
      ≤ ∑ p ∈ Pset,
          (K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
            * (K₂ * M₀ * (ly * (1 + A_pr))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have hppos : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _)
          (mul_nonneg (div_nonneg hK₁0 hly0.le) (div_nonneg hlp0 hppos.le))
        · rw [abs_mul, abs_of_nonneg (div_nonneg hlp0 hppos.le), abs_div, abs_of_pos hly0]
          have h1 := div_le_div_of_nonneg_right (hK₁ _ (hup_mem p hp)) hly0.le
          calc (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
                * (|kh₁.eval (Real.log (p : ℝ) / ly)| / ly)
              ≤ (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * (K₁ / ly) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg hlp0 hppos.le)
            _ = _ := by ring
        · calc |∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime, _|
              ≤ ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                  (K₂ * M₀) * (Real.log (q : ℝ) / (q : ℝ)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
                have hbd := hg₂_mem p hp q hq
                have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlq0 (Nat.cast_nonneg q))]
                have h1 := mul_le_mul (hK₂ _ hbd.2) (hΦ₁_M0 _ hbd.1) (abs_nonneg _) hK₂0
                calc (Real.log (q : ℝ) / (q : ℝ)) * (|kh₂.eval _| * |Φ₁ _|)
                    ≤ (Real.log (q : ℝ) / (q : ℝ)) * (K₂ * M₀) :=
                      mul_le_mul_of_nonneg_left h1 (div_nonneg hlq0 (Nat.cast_nonneg q))
                  _ = _ := by ring
            _ ≤ ∑ q ∈ Pset, (K₂ * M₀) * (Real.log (q : ℝ) / (q : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (hQsub p) fun q _ _ =>
                  mul_nonneg (mul_nonneg hK₂0 hM₀) (div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))
            _ = (K₂ * M₀) * ∑ q ∈ Pset, Real.log (q : ℝ) / (q : ℝ) := by rw [← Finset.mul_sum]
            _ ≤ K₂ * M₀ * (ly * (1 + A_pr)) :=
                mul_le_mul_of_nonneg_left hsum_pr_y (mul_nonneg hK₂0 hM₀)
    _ = K₁ * K₂ * M₀ * (1 + A_pr)
          * ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; field_simp
    _ ≤ K₁ * K₂ * M₀ * (1 + A_pr) * A_ms :=
        mul_le_mul_of_nonneg_left hAms (by positivity)
    _ = K₁ * K₂ * M₀ * A_ms * (1 + A_pr) := by ring
theorem sqfree_sum2_asymp (kh₁ kh₂ : Polynomial ℝ) (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ 1 Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / Real.log y)
          * kapSum kh₁ y n * kapSum kh₂ y n
        - Real.log y * ((∫ v in (0 : ℝ)..1, v * kh₁.eval v * kh₂.eval v
              * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w))
            + (∫ v in (0 : ℝ)..1, kh₁.eval v
              * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
                * ∫ w in (0 : ℝ)..(1 - v - w'), Ψ (v + w' + w)))| ≤ C := by
  obtain ⟨C_d, hCd0, hdiag⟩ := sqfree_sum1_asymp (X * kh₁ * kh₂) Ψ hΨ
  obtain ⟨M₀, -, hM₀, -, hΨ0, -⟩ := exists_C1_bound_Icc Ψ hΨ
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_bound_Icc_one (fun t => kh₁.eval t) kh₁.continuous
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_bound_Icc_one (fun t => kh₂.eval t) kh₂.continuous
  obtain ⟨C₀, hC₀, hsum0⟩ := sqfree_sum0_shifted Ψ hΨ
  obtain ⟨A_cw, hAcw0, -, hAcwN⟩ := SQ.sum_cw_le
  obtain ⟨A_sq, hAsq0, hAsq⟩ := sum_prime_log_div_sq_sub_one_le
  obtain ⟨A_lsq, hAlsq0, hAlsq⟩ := sum_prime_log_sq_div_sq_sub_one_le
  obtain ⟨A_s1, hAs10, hAs1⟩ := sum_prime_log_div_sub_one_le
  obtain ⟨A_ms, hAms0, hAms⟩ := sum_prime_log_div_mul_sub_one_le
  obtain ⟨A_pr, hApr0, hApr⟩ := BHB.MTP.sum_prime_log_div_le
  set Φ₁ : ℝ → ℝ := fun s => ∫ w in (0 : ℝ)..(1 - s), Ψ (s + w) with hΦ₁_def
  have hΦ₁_c : ContDiff ℝ 1 Φ₁ := by
    have h1 := contDiff_one_integral_poly_shift 1 Ψ hΨ.continuous
    have h2 : Φ₁ = fun s : ℝ => ∫ w in (0 : ℝ)..(1 - s), (1 : Polynomial ℝ).eval w * Ψ (s + w) := by
      ext s; simp [hΦ₁_def]
    rw [h2]; exact h1
  set Φ₂ : ℝ → ℝ := fun v => ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w' * Φ₁ (v + w') with hΦ₂_def
  have hΦ₂_c : ContDiff ℝ 1 Φ₂ := contDiff_one_integral_poly_shift kh₂ Φ₁ hΦ₁_c.continuous
  have hGout_c : ContDiff ℝ 1 (fun v => kh₁.eval v * Φ₂ v) := (poly_contDiff kh₁ 1).mul hΦ₂_c
  obtain ⟨C_out, hCout0, hout⟩ := sum_prime_log_div_scaled (fun v => kh₁.eval v * Φ₂ v) hGout_c
  obtain ⟨A_pC1, hApC10, hpC1⟩ := sum_prime_log_div_C1
  obtain ⟨MΦ₀, MΦ₁, hMΦ₀, hMΦ₁, hΦ₁0, hΦ₁1⟩ := exists_C1_bound_Icc Φ₁ hΦ₁_c
  obtain ⟨K₂', hK₂'0, hK₂'⟩ := exists_bound_Icc_one (fun t => kh₂.derivative.eval t)
    kh₂.derivative.continuous
  set C_in : ℝ := A_pC1 * (K₂ * MΦ₀ + (K₂' * MΦ₀ + K₂ * MΦ₁)) with hCin_def
  have hCin0 : 0 ≤ C_in := by positivity
  set C_off : ℝ :=
    2 * K₁ * K₂ * M₀ * (A_cw + 1) * A_sq * (1 + A_s1)
    + K₁ * K₂ * C₀ * (1 + A_s1) ^ 2
    + K₁ * K₂ * M₀ * A_lsq
    + K₁ * K₂ * M₀ * A_ms * (1 + A_s1)
    + K₁ * K₂ * M₀ * A_ms * (1 + A_pr)
    + K₁ * C_in * (1 + A_pr)
    + C_out
  refine ⟨C_d + C_off, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := BHB.M2.one_le_log hy
  have hly0 : 0 < Real.log y := by linarith
  set ly := Real.log y with hly_def
  set Pset := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime with hPset_def
  have hsplit_n : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly)
        * kapSum kh₁ y n * kapSum kh₂ y n
      = (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly)
          * kapSum (X * kh₁ * kh₂) y n)
        + ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, SQ.cw n * Ψ (Real.log (n : ℝ) / ly)
            * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p),
                ((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly))
                  * ((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hprod : kapSum kh₁ y n * kapSum kh₂ y n
        = kapSum (X * kh₁ * kh₂) y n
          + ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p),
              ((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly))
                * ((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly)) := by
      unfold kapSum
      rw [Finset.sum_mul]
      have h1 : ∀ p ∈ n.primeFactors,
          ((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly))
            * (∑ q ∈ n.primeFactors, (Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly))
          = ((Real.log (p : ℝ) / ly) * (X * kh₁ * kh₂).eval (Real.log (p : ℝ) / ly))
            + ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p),
                ((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly))
                  * ((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly)) := by
        intro p hp
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp]
        congr 1
        · simp only [eval_mul, eval_X]; ring
        · refine Finset.sum_congr ?_ fun q _ => rfl
          ext q; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    unfold SQ.cw
    rw [mul_assoc, hprod]
    ring
  have hdiag_bd : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly)
        * kapSum (X * kh₁ * kh₂) y n
      - ly * ∫ v in (0 : ℝ)..1, v * kh₁.eval v * kh₂.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w)| ≤ C_d := by
    have h := hdiag y hy
    have he : (∫ v in (0 : ℝ)..1, (X * kh₁ * kh₂).eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w))
        = ∫ v in (0 : ℝ)..1, v * kh₁.eval v * kh₂.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w) :=
      intervalIntegral.integral_congr fun v _ => by simp only [eval_mul, eval_X]
    rwa [he] at h
  have hoff_int_eq : (∫ v in (0 : ℝ)..1, kh₁.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), kh₂.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'), Ψ (v + w' + w))
      = ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    simp only [hΦ₂_def, hΦ₁_def]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    have e1 : 1 - (v + w') = 1 - v - w' := by ring
    rw [e1]
  set g₁ : ℕ → ℝ := fun p => (Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly)
  set g₂ : ℕ → ℝ := fun q => (Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly)
  have hrew_off := sum_cw_mul_primeFactors_offdiag_eq ⌊y⌋₊ (fun n => Ψ (Real.log (n : ℝ) / ly)) g₁ g₂
  have hup_mem : ∀ p ∈ Pset, Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast h1.1
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp h1.2
    exact ⟨div_nonneg (Real.log_natCast_nonneg p) hly0.le,
      (div_le_one hly0).mpr (Real.log_le_log hp0 hpy)⟩
  have hg₁_bd : ∀ p ∈ Pset, |g₁ p / ((p : ℝ) - 1)| ≤ K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    show |(Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly) / ((p : ℝ) - 1)| ≤ _
    rw [abs_div, abs_mul, abs_div, abs_of_nonneg hlp0, abs_of_pos hly0, abs_of_pos hp1]
    have h1 := mul_le_mul_of_nonneg_left (hK₁ _ (hup_mem p hp)) (div_nonneg hlp0 hly0.le)
    have h2 := div_le_div_of_nonneg_right h1 hp1.le
    refine h2.trans (le_of_eq ?_); ring
  have hg₂_bd : ∀ p ∈ Pset, ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
      Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      Real.log (q : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      |g₂ q / ((q : ℝ) - 1)| ≤ K₂ / ly * (Real.log (q : ℝ) / ((q : ℝ) - 1)) := by
    intro p hp q hq
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hq1' : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      linarith
    have hpq_le : (p : ℝ) * (q : ℝ) ≤ y := by
      have h1 : p * q ≤ ⌊y⌋₊ := (Nat.mul_le_mul_left p hq1.2).trans (Nat.mul_div_le ⌊y⌋₊ p)
      have h2 : ((p * q : ℕ) : ℝ) ≤ y := ((Nat.cast_le (α := ℝ)).mpr h1).trans (Nat.floor_le hy0.le)
      simpa [Nat.cast_mul] using h2
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have hsum_le : Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly ≤ 1 := by
      rw [← add_div, ← Real.log_mul hp0.ne' hq0.ne', div_le_one hly0]
      exact Real.log_le_log (mul_pos hp0 hq0) hpq_le
    have hqmem : Real.log (q : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hlq0 hly0.le, by linarith [div_nonneg hlp0 hly0.le]⟩
    refine ⟨⟨by positivity, hsum_le⟩, hqmem, ?_⟩
    show |(Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly) / ((q : ℝ) - 1)| ≤ _
    rw [abs_div, abs_mul, abs_div, abs_of_nonneg hlq0, abs_of_pos hly0, abs_of_pos hq1']
    have h1 := mul_le_mul_of_nonneg_left (hK₂ _ hqmem) (div_nonneg hlq0 hly0.le)
    have h2 := div_le_div_of_nonneg_right h1 hq1'.le
    refine h2.trans (le_of_eq ?_); ring
  have hm_approx : ∀ p ∈ Pset, ∀ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
      |(∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
            SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly))
          - ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)|
        ≤ M₀ * (A_cw + ly) * (1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) + C₀ := by
    intro p hp q hq
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hq_mem_pr : q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hqp⟩
    exact sqfree_sum2_hm_approx Ψ hΨ hM₀ hΨ0 hsum0 hAcwN hy hpp hqp (hg₂_bd p hp q hq_mem_pr).1
  have hΦ₁_M0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Φ₁ s| ≤ M₀ := fun s hs => by
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀)
      (a := (0 : ℝ)) (b := 1 - s) (f := fun w => Ψ (s + w)) fun w hw => by
        rw [Set.uIoc_of_le h1s] at hw
        rw [Real.norm_eq_abs]
        exact hΨ0 _ ⟨by linarith [hs.1, hw.1], by linarith [hw.2]⟩
    rw [sub_zero, abs_of_nonneg h1s, Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [hs.1, hM₀])
  have hsum_s1_y : ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ ly * (1 + A_s1) := by
    have h := hAs1 y (by linarith)
    nlinarith [hAs10, hly1]
  have hsum_pr_y : ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) ≤ ly * (1 + A_pr) := by
    have h := hApr y (by linarith)
    nlinarith [hApr0, hly1]
  set S0 : ℝ := ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
      * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
          (g₂ q / ((q : ℝ) - 1))
            * ∑ m ∈ (Finset.Icc 1 (⌊y⌋₊ / (p * q))).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m),
                SQ.cw m * Ψ (Real.log ((p * q * m : ℕ) : ℝ) / ly)
  set S1 : ℝ := ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
      * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p),
          (g₂ q / ((q : ℝ) - 1)) * (ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))
  set S2 : ℝ := ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
      * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
          (g₂ q / ((q : ℝ) - 1)) * (ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))
  set S3 : ℝ := ∑ p ∈ Pset, (g₁ p / ((p : ℝ) - 1))
      * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
          (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
            * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))
  set S4 : ℝ := ∑ p ∈ Pset, (Real.log (p : ℝ) / (p : ℝ)) * (kh₁.eval (Real.log (p : ℝ) / ly) / ly)
      * ∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
          (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
            * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly))
  set S5 : ℝ := ∑ p ∈ Pset, (Real.log (p : ℝ) / (p : ℝ))
      * (kh₁.eval (Real.log (p : ℝ) / ly) * Φ₂ (Real.log (p : ℝ) / ly))
  have hQsub : ∀ p : ℕ, (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime ⊆ Pset := fun p q hq => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
  have hE01 : |S0 - S1| ≤ 2 * K₁ * K₂ * M₀ * (A_cw + 1) * A_sq * (1 + A_s1)
      + K₁ * K₂ * C₀ * (1 + A_s1) ^ 2 :=
    sqfree_sum2_hE01 Ψ Φ₁ g₁ g₂ hK₁0 hK₂0 hM₀ hC₀ hAcw0 hAsq0 hAs10 hy
      hg₁_bd (fun p hp q hq => (hg₂_bd p hp q hq).2.2) hm_approx (hAsq ⌊y⌋₊) hsum_s1_y
  have hE12 : |S1 - S2| ≤ K₁ * K₂ * M₀ * A_lsq := by
    have hdiff : S2 - S1 = ∑ p ∈ Pset,
        if p ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime then
          (g₁ p / ((p : ℝ) - 1)) * ((g₂ p / ((p : ℝ) - 1))
            * (ly * Φ₁ (Real.log (p : ℝ) / ly + Real.log (p : ℝ) / ly)))
        else 0 := by
      simp only [S2, S1, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfilt : (Finset.Icc 1 (⌊y⌋₊ / p)).filter (fun q => q.Prime ∧ q ≠ p)
          = ((Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime).erase p := by
        ext q; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
      rw [hfilt]
      split_ifs with hmem
      · rw [← Finset.add_sum_erase _ _ hmem]
        ring
      · rw [Finset.erase_eq_of_notMem hmem, sub_self, mul_zero]
    rw [abs_sub_comm, hdiff]
    calc |∑ p ∈ Pset, _|
        ≤ ∑ p ∈ Pset, K₁ * K₂ * M₀ * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            linarith
          have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          split_ifs with hmem
          · have hbd := hg₂_bd p hp p hmem
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hly0, ← mul_assoc]
            have h1_nn : 0 ≤ K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
              mul_nonneg (div_nonneg hK₁0 hly0.le) (div_nonneg hlp0 hp1.le)
            have h2_nn : 0 ≤ K₂ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
              mul_nonneg (div_nonneg hK₂0 hly0.le) (div_nonneg hlp0 hp1.le)
            have h1 := mul_le_mul (hg₁_bd p hp) hbd.2.2 (abs_nonneg _) h1_nn
            have h2 : ly * |Φ₁ (Real.log (p : ℝ) / ly + Real.log (p : ℝ) / ly)| ≤ ly * M₀ :=
              mul_le_mul_of_nonneg_left (hΦ₁_M0 _ hbd.1) hly0.le
            have h3 := mul_le_mul h1 h2 (mul_nonneg hly0.le (abs_nonneg _)) (mul_nonneg h1_nn h2_nn)
            refine h3.trans ?_
            have h4 : (K₁ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1)))
                  * (K₂ / ly * (Real.log (p : ℝ) / ((p : ℝ) - 1))) * (ly * M₀)
                = (K₁ * K₂ * M₀ / ly) * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) := by
              field_simp
            rw [h4]
            exact mul_le_mul_of_nonneg_right
              (div_le_self (mul_nonneg (mul_nonneg hK₁0 hK₂0) hM₀) hly1)
              (div_nonneg (sq_nonneg _) (sq_nonneg _))
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hK₁0 hK₂0) hM₀)
              (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = K₁ * K₂ * M₀ * ∑ p ∈ Pset, Real.log (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ K₁ * K₂ * M₀ * A_lsq := mul_le_mul_of_nonneg_left (hAlsq ⌊y⌋₊) (by positivity)
  have hE23 : |S2 - S3| ≤ K₁ * K₂ * M₀ * A_ms * (1 + A_s1) :=
    sqfree_sum2_hE23 kh₂ Φ₁ g₁ g₂ hK₁0 hK₂0 hM₀ hAms0 hAs10 hy (fun _ => rfl)
      hg₁_bd (fun p hp q hq => ⟨(hg₂_bd p hp q hq).1, (hg₂_bd p hp q hq).2.1⟩)
      hK₂ hΦ₁_M0 hAms hsum_s1_y
  have hE34 : |S3 - S4| ≤ K₁ * K₂ * M₀ * A_ms * (1 + A_pr) :=
    sqfree_sum2_hE34 kh₁ kh₂ Φ₁ g₁ hK₁0 hK₂0 hM₀ hAms0 hApr0 hy (fun _ => rfl)
      hup_mem (fun p hp q hq => ⟨(hg₂_bd p hp q hq).1, (hg₂_bd p hp q hq).2.1⟩)
      hK₁ hK₂ hΦ₁_M0 (hAms ⌊y⌋₊) hsum_pr_y
  have hE45 : |S4 - S5| ≤ K₁ * C_in * (1 + A_pr) := by
    have hdiff : S4 - S5 = ∑ p ∈ Pset,
        ((Real.log (p : ℝ) / (p : ℝ)) * (kh₁.eval (Real.log (p : ℝ) / ly) / ly))
          * ((∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
                (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
                  * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
              - ly * Φ₂ (Real.log (p : ℝ) / ly)) := by
      simp only [S4, S5, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp
    rw [hdiff]
    have hin_p : ∀ p ∈ Pset,
        |(∑ q ∈ (Finset.Icc 1 (⌊y⌋₊ / p)).filter Nat.Prime,
              (Real.log (q : ℝ) / (q : ℝ)) * (kh₂.eval (Real.log (q : ℝ) / ly)
                * Φ₁ (Real.log (p : ℝ) / ly + Real.log (q : ℝ) / ly)))
            - ly * Φ₂ (Real.log (p : ℝ) / ly)| ≤ C_in := fun p hp =>
      sqfree_sum2_hin_p kh₂ Φ₁ hΦ₁_c hApC10 hK₂0 hK₂'0 hMΦ₀ hMΦ₁ hpC1 hK₂ hK₂' hΦ₁0 hΦ₁1 hy
        (Finset.mem_filter.mp hp).2 (hup_mem p hp)
    calc |∑ p ∈ Pset, _|
        ≤ ∑ p ∈ Pset, (K₁ * C_in / ly) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlp0 (Nat.cast_nonneg p)),
            abs_div, abs_of_pos hly0]
          have h1 := mul_le_mul (div_le_div_of_nonneg_right (hK₁ _ (hup_mem p hp)) hly0.le)
            (hin_p p hp) (abs_nonneg _) (by positivity)
          calc (Real.log (p : ℝ) / (p : ℝ)) * (|kh₁.eval (Real.log (p : ℝ) / ly)| / ly) * |_ - _|
              = (Real.log (p : ℝ) / (p : ℝ)) * ((|kh₁.eval (Real.log (p : ℝ) / ly)| / ly) * |_ - _|) := by ring
            _ ≤ (Real.log (p : ℝ) / (p : ℝ)) * ((K₁ / ly) * C_in) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg hlp0 (Nat.cast_nonneg p))
            _ = _ := by ring
      _ = (K₁ * C_in / ly) * ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (K₁ * C_in / ly) * (ly * (1 + A_pr)) := mul_le_mul_of_nonneg_left hsum_pr_y (by positivity)
      _ = K₁ * C_in * (1 + A_pr) := by field_simp
  have hE56 : |S5 - ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v| ≤ C_out := by
    have h := hout y hy2 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, Real.exp_log hy0] at h
    exact h
  have hoff_bd : |S0 - ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v| ≤ C_off := by
    have ht : S0 - ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v
        = ((S0 - S1) + (S1 - S2) + (S2 - S3))
          + ((S3 - S4) + (S4 - S5) + (S5 - ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v)) := by
      ring
    rw [ht]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) (abs_add_three _ _ _)).trans ?_)
    linarith
  rw [hsplit_n, hrew_off, hoff_int_eq, mul_add]
  have hfin : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly)
          * kapSum (X * kh₁ * kh₂) y n + S0)
        - (ly * (∫ v in (0 : ℝ)..1, v * kh₁.eval v * kh₂.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w))
          + ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v)
      = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n) * Ψ (Real.log (n : ℝ) / ly)
            * kapSum (X * kh₁ * kh₂) y n)
          - ly * ∫ v in (0 : ℝ)..1, v * kh₁.eval v * kh₂.eval v * ∫ w in (0 : ℝ)..(1 - v), Ψ (v + w))
        + (S0 - ly * ∫ v in (0 : ℝ)..1, kh₁.eval v * Φ₂ v) := by ring
  rw [hfin]
  exact (abs_add_le _ _).trans (add_le_add hdiag_bd hoff_bd)
def errFac (y : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2
    + 1 / Real.log y ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ)
theorem errFac_nonneg {y : ℝ} (hy : 2 ≤ y) (n : ℕ) : 0 ≤ errFac y n := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  unfold errFac
  positivity
theorem sum_primeFactors_log_div_le_log {y : ℝ} {n : ℕ} (hsq : Squarefree n) (hny : (n : ℝ) ≤ y) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log y := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
        exact div_le_self (Real.log_natCast_nonneg p) hp1
    _ = Real.log (n : ℝ) := sum_primeFactors_log_eq_of_squarefree hsq
    _ ≤ Real.log y := Real.log_le_log hn0 hny
theorem errFac_le {y : ℝ} (hy : 3 ≤ y) {n : ℕ} (hsq : Squarefree n) (hny : (n : ℝ) ≤ y) :
    errFac y n ≤ 3 / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := BHB.M2.one_le_log hy
  have hly0 : 0 < Real.log y := by linarith
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ≤ 1 / Real.log y :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_one (div_nonneg hn0.le hy0.le) ((div_le_one hy0).mpr hny) (by norm_num))
      hly0.le
  have h2 : 1 / Real.log y ^ 2 ≤ 1 / Real.log y :=
    one_div_le_one_div_of_le hly0 (by nlinarith)
  have h3 : 1 / Real.log y ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ 1 / Real.log y := by
    calc _ ≤ 1 / Real.log y ^ 2 * Real.log y :=
          mul_le_mul_of_nonneg_left (sum_primeFactors_log_div_le_log hsq hny) (by positivity)
      _ = 1 / Real.log y := by field_simp
  unfold errFac
  have hsum : 1 / Real.log y + 1 / Real.log y + 1 / Real.log y = 3 / Real.log y := by ring
  linarith
theorem Tsum_std_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) (r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |Tsum (fun k => QrPoly P r (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
          - (n : ℝ) / φ n * (-dFPoly P r (Real.log (n : ℝ) / Real.log y)) / Real.log y|
        ≤ A * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨B, hB0, hB⟩ := exists_C2_bound_QrPoly P r
  refine ⟨|A| * B, by positivity, fun y hy n hsq hny => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  rw [Tsum_eq_LLsum (QrPoly P r) hy0.le hn1]
  have h := (hA (QrPoly P r) B (contDiff_QrPoly P r) (QrPoly_zero hP0 r) hB y hy n
    (by exact_mod_cast hn1) hny n hn1).1
  have e : 1 - Real.log (y / n) / Real.log y = Real.log (n : ℝ) / Real.log y := by
    rw [Real.log_div hy0.ne' hn0.ne', sub_div, div_self hly.ne']; ring
  rw [deriv_QrPoly, e] at h
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hN : 1 ≤ (n : ℝ) / φ n := one_le_div_totient hn1
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hE1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2 ≤ errFac y n := by
    unfold errFac; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log y ^ 2) hSp]
  have hE0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2 := by positivity
  calc _ ≤ A * B * mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := h
    _ ≤ (|A| * B) * mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hB0) hF.le) hE0
    _ ≤ (|A| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
        have hNF : mobiusF (1 / 32) n ≤ (n : ℝ) / φ n * mobiusF (1 / 32) n :=
          le_mul_of_one_le_left hF.le hN
        exact mul_le_mul (mul_le_mul_of_nonneg_left hNF (by positivity)) hE1 hE0 (by positivity)
theorem Tsum_mk_eq (Q : ℝ → ℝ) (kh : Polynomial ℝ) {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    Tsum (fun k => Q (Real.log (y / k) / Real.log y) * kapSum kh y k) ⌊y⌋₊ n
      = kapSum kh y n * LLsum Q y n n 0
        - ∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            ((Real.log (p : ℝ) / Real.log y) * kh.eval (Real.log (p : ℝ) / Real.log y) / (p : ℝ))
              * LLsum Q y ((n * p : ℕ) : ℝ) (n * p) 0 := by
  have hn0 : n ≠ 0 := by omega
  have hsplit : Tsum (fun k => Q (Real.log (y / k) / Real.log y) * kapSum kh y k) ⌊y⌋₊ n
      = kapSum kh y n * Tsum (fun k => Q (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
        + ∑ a ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun a => Nat.Coprime a n),
            ((μ a : ℝ) / a * Q (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y)) * kapSum kh y a := by
    unfold Tsum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha1, hcop⟩ := Finset.mem_filter.mp ha
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha1).1; omega
    have hdisj : Disjoint n.primeFactors a.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpn hpa
      have hp := Nat.prime_of_mem_primeFactors hpn
      have hd1 : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
      have hd2 : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hd2))
    have hkap : kapSum kh y (n * a) = kapSum kh y n + kapSum kh y a := by
      unfold kapSum
      rw [Nat.primeFactors_mul hn0 ha0, Finset.sum_union hdisj]
    dsimp only
    rw [hkap]
    ring
  rw [hsplit, Tsum_eq_LLsum Q hy hn, sub_eq_add_neg]
  congr 1
  set Nn := ⌊y⌋₊ / n
  have hcomm : ∀ (a p : ℕ),
      a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n) ∧ p ∈ a.primeFactors ↔
      a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n ∧ p ∣ a)
        ∧ p ∈ (Finset.Icc 1 Nn).filter (fun p => p.Prime ∧ ¬ p ∣ n) := by
    intro a p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨ha1, haN⟩, hcop⟩, hp, hpa, -⟩
      refine ⟨⟨⟨ha1, haN⟩, hcop, hpa⟩, ⟨hp.pos, (Nat.le_of_dvd ha1 hpa).trans haN⟩, hp, ?_⟩
      intro hpn
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpn))
    · rintro ⟨⟨⟨ha1, haN⟩, hcop, hpa⟩, -, hp, -⟩
      exact ⟨⟨⟨ha1, haN⟩, hcop⟩, hp, hpa, by omega⟩
  have h1 : ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n),
        ((μ a : ℝ) / a * Q (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y)) * kapSum kh y a
      = ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n), ∑ p ∈ a.primeFactors,
        ((μ a : ℝ) / a * Q (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y))
          * ((Real.log (p : ℝ) / Real.log y) * kh.eval (Real.log (p : ℝ) / Real.log y)) :=
    Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm' hcomm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hp).2.2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hbij : ∑ a ∈ (Finset.Icc 1 Nn).filter (fun a => Nat.Coprime a n ∧ p ∣ a),
        ((μ a : ℝ) / a * Q (Real.log (y / ((n * a : ℕ) : ℝ)) / Real.log y))
          * ((Real.log (p : ℝ) / Real.log y) * kh.eval (Real.log (p : ℝ) / Real.log y))
      = ∑ b ∈ (Finset.Icc 1 (Nn / p)).filter (fun b => Nat.Coprime b n),
        ((μ (p * b) : ℝ) / ((p * b : ℕ) : ℝ) * Q (Real.log (y / ((n * (p * b) : ℕ) : ℝ)) / Real.log y))
          * ((Real.log (p : ℝ) / Real.log y) * kh.eval (Real.log (p : ℝ) / Real.log y)) := by
    refine Finset.sum_nbij' (fun a => a / p) (fun b => p * b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha1, hcop, hpa⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha1
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hpa) hpp.pos, Nat.div_le_div_right haN⟩, ?_⟩
      exact hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
    · intro b hb
      obtain ⟨hb1, hcop⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb1
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hcop_p : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn
      refine ⟨⟨Nat.mul_pos hpp.pos hb1, ?_⟩, hcop_p.mul_left hcop, dvd_mul_right p b⟩
      have := (Nat.le_div_iff_mul_le hpp.pos).mp hbN
      rwa [mul_comm]
    · intro a ha
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2
    · intro b _
      exact Nat.mul_div_cancel_left b hpp.pos
    · intro a ha
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2.2]
  rw [hbij]
  have hfl : ⌊y / ((n * p : ℕ) : ℝ)⌋₊ = Nn / p := by
    rw [Nat.floor_div_natCast, Nat.div_div_eq_div_mul]
  unfold LLsum
  rw [hfl, ← neg_mul, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hb).1; omega)
  split_ifs with hcb hcop_np hcop_np
  · have hcop_bp : Nat.Coprime b p := hcop_np.coprime_dvd_right (dvd_mul_left p n)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_bp.symm,
      ArithmeticFunction.moebius_apply_prime hpp]
    simp only [pow_zero, mul_one, Int.cast_mul, Int.cast_neg, Int.cast_one, Nat.cast_mul, mul_assoc]
    field_simp
  · have hpb : p ∣ b := by
      by_contra hnpb
      exact hcop_np (hcb.mul_right ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnpb).symm)
    have hnsq : ¬ Squarefree (p * b) := fun h =>
      hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpb)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  · exact absurd (hcop_np.coprime_dvd_right (dvd_mul_right n p)) hcb
  · rfl
theorem Tsum_mk_h2c3 (t : MarkTerm) (r : ℕ) {A_pC1 K K' D₀ D₁ : ℝ}
    (hApC10 : 0 ≤ A_pC1) (hK0 : 0 ≤ K) (hK'0 : 0 ≤ K') (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hpC1 : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V → ∀ M₀ M₁ : ℝ,
      (∀ s ∈ Set.Icc 0 V, |G s| ≤ M₀) → (∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ M₁) →
      |∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ) / (p : ℝ)) * G (Real.log (p : ℝ)) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A_pC1 * (M₀ + V * M₁))
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t.kh.eval x| ≤ K)
    (hK' : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t.kh.derivative.eval x| ≤ K')
    (hdF0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dFPoly t.q r x| ≤ D₀)
    (hdF1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (dFPoly t.q r) x| ≤ D₁)
    {y : ℝ} (hy : 3 ≤ y) {n : ℕ} (hn1 : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    |(∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter Nat.Prime,
          (Real.log (p : ℝ) / (p : ℝ)) * (t.kh.eval (Real.log (p : ℝ) / Real.log y) / Real.log y
            * dFPoly t.q r (Real.log (n : ℝ) / Real.log y + Real.log (p : ℝ) / Real.log y)))
        - Hmk t.q t.kh r (Real.log (n : ℝ) / Real.log y)|
      ≤ A_pC1 * (K * D₀ + (K' * D₀ + K * D₁)) / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  set ly := Real.log y
  set wn := Real.log (n : ℝ) / ly with hwn_def
  have hwn_mem : wn ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_natCast_nonneg n) hly0.le,
      (div_le_one hly0).mpr (Real.log_le_log hn0 hny)⟩
  set V : ℝ := (1 - wn) * ly with hV_def
  have hV : 0 ≤ V := mul_nonneg (by linarith [hwn_mem.2]) hly0.le
  have hfl : ⌊Real.exp V⌋₊ = ⌊y⌋₊ / n := by
    have he : Real.exp V = y / (n : ℝ) := by
      have e1 : V = ly - Real.log (n : ℝ) := by rw [hV_def, hwn_def]; field_simp
      rw [e1, Real.exp_sub, Real.exp_log hy0, Real.exp_log hn0]
    rw [he, Nat.floor_div_natCast]
  set G : ℝ → ℝ := fun s => t.kh.eval (s / ly) / ly * dFPoly t.q r (wn + s / ly) with hG_def
  have hG : ContDiff ℝ 1 G :=
    (((poly_contDiff t.kh 1).comp (contDiff_id.div_const _)).div_const ly).mul
      ((contDiff_dFPoly t.q r).comp (contDiff_const.add (contDiff_id.div_const _)))
  have hdG : ∀ s : ℝ, deriv G s
      = (t.kh.derivative.eval (s / ly) * dFPoly t.q r (wn + s / ly)
          + t.kh.eval (s / ly) * deriv (dFPoly t.q r) (wn + s / ly)) / ly ^ 2 := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => t.kh.eval (u / ly) / ly)
        (t.kh.derivative.eval (s / ly) * (1 / ly) / ly) s := by
      simpa [Function.comp_def] using
        ((Polynomial.hasDerivAt t.kh (s / ly)).comp s ((hasDerivAt_id' s).div_const ly)).div_const ly
    have h2 : HasDerivAt (fun u : ℝ => dFPoly t.q r (wn + u / ly))
        (deriv (dFPoly t.q r) (wn + s / ly) * (1 / ly)) s := by
      have hin : HasDerivAt (fun u : ℝ => wn + u / ly) (1 / ly) s := by
        simpa using ((hasDerivAt_id' s).div_const ly).const_add wn
      simpa [Function.comp_def] using
        (((contDiff_dFPoly t.q r).differentiable one_ne_zero _).hasDerivAt).comp s hin
    have h3 := h1.mul h2
    rw [show G = (fun u => t.kh.eval (u / ly) / ly) * (fun u => dFPoly t.q r (wn + u / ly)) from rfl,
      h3.deriv]
    ring
  have hG0 : ∀ s ∈ Set.Icc 0 V, |G s| ≤ K * D₀ / ly := fun s hs => by
    have h1 : s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hly0.le, (div_le_one hly0).mpr (hs.2.trans (by nlinarith [hwn_mem.1]))⟩
    have h2 : wn + s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hwn_mem.1, h1.1], by
        have : s / ly ≤ 1 - wn := (div_le_iff₀ hly0).mpr hs.2; linarith⟩
    rw [hG_def, abs_mul, abs_div, abs_of_pos hly0]
    have := mul_le_mul (div_le_div_of_nonneg_right (hK _ h1) hly0.le)
      (hdF0 _ h2) (abs_nonneg _) (by positivity)
    refine this.trans (le_of_eq ?_); ring
  have hG1 : ∀ s ∈ Set.Icc 0 V, |deriv G s| ≤ (K' * D₀ + K * D₁) / ly ^ 2 := fun s hs => by
    have h1 : s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hly0.le, (div_le_one hly0).mpr (hs.2.trans (by nlinarith [hwn_mem.1]))⟩
    have h2 : wn + s / ly ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hwn_mem.1, h1.1], by
        have : s / ly ≤ 1 - wn := (div_le_iff₀ hly0).mpr hs.2; linarith⟩
    rw [hdG, abs_div, abs_of_pos (pow_pos hly0 2)]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hly0 2).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hK' _ h1) (hdF0 _ h2) (abs_nonneg _) hK'0
    · rw [abs_mul]; exact mul_le_mul (hK _ h1) (hdF1 _ h2) (abs_nonneg _) hK0
  have hint : ∫ s in (0 : ℝ)..V, G s = Hmk t.q t.kh r wn := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := V)
      (f := fun v : ℝ => t.kh.eval v / ly * dFPoly t.q r (wn + v)) hly0.ne'
    rw [zero_div, hV_def, mul_div_cancel_right₀ (1 - wn) hly0.ne', smul_eq_mul] at h
    rw [h]
    unfold Hmk
    have hdiv : (∫ v in (0 : ℝ)..(1 - wn), t.kh.eval v / ly * dFPoly t.q r (wn + v))
        = (1 / ly) * ∫ v in (0 : ℝ)..(1 - wn), t.kh.eval v * dFPoly t.q r (wn + v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => by ring
    rw [hdiv]
    field_simp
  have hmain := hpC1 G hG V hV (K * D₀ / ly) ((K' * D₀ + K * D₁) / ly ^ 2) hG0 hG1
  rw [hfl, hint] at hmain
  refine hmain.trans ?_
  have hVM : V * ((K' * D₀ + K * D₁) / ly ^ 2) = (1 - wn) * (K' * D₀ + K * D₁) / ly := by
    rw [hV_def]; field_simp
  rw [hVM]
  have hle : K * D₀ / ly + (1 - wn) * (K' * D₀ + K * D₁) / ly
      ≤ (K * D₀ + (K' * D₀ + K * D₁)) / ly := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hly0.le
    have hprod : 0 ≤ wn * (K' * D₀ + K * D₁) := mul_nonneg hwn_mem.1 (by positivity)
    linarith
  calc A_pC1 * (K * D₀ / ly + (1 - wn) * (K' * D₀ + K * D₁) / ly)
      ≤ A_pC1 * ((K * D₀ + (K' * D₀ + K * D₁)) / ly) := mul_le_mul_of_nonneg_left hle hApC10
    _ = A_pC1 * (K * D₀ + (K' * D₀ + K * D₁)) / ly := by ring
theorem Tsum_mk_hP2a (t : MarkTerm) (r : ℕ) {A_ll B K A_pr : ℝ}
    (hB0 : 0 ≤ B) (hK0 : 0 ≤ K) (hApr0 : 0 ≤ A_pr)
    (hAll : ∀ (Q : ℝ → ℝ) (B' : ℝ), ContDiff ℝ 2 Q → Q 0 = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |Q x| + |deriv Q x| + |deriv (deriv Q) x| ≤ B') →
      ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ, 1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
        |LLsum Q y kk d 0 - (d : ℝ) / φ d * deriv Q (Real.log (y / kk) / Real.log y) / Real.log y|
          ≤ A_ll * B' * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2))
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |QrPoly t.q r x| + |deriv (QrPoly t.q r) x| + |deriv (deriv (QrPoly t.q r)) x| ≤ B)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t.kh.eval x| ≤ K)
    (hApr : ∀ x : ℝ, 1 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x + A_pr)
    {y : ℝ} (hy : 3 ≤ y) {n : ℕ} (hn1 : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    |∑ p ∈ (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ((Real.log (p : ℝ) / Real.log y) * t.kh.eval (Real.log (p : ℝ) / Real.log y) / (p : ℝ))
          * (LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
              + ((n * p : ℕ) : ℝ) / φ (n * p)
                  * dFPoly t.q r (Real.log (n : ℝ) / Real.log y + Real.log (p : ℝ) / Real.log y)
                  / Real.log y)|
      ≤ 3 * K * (|A_ll| * B) * ((1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4)) + 1 + A_pr)
          * mobiusF (1 / 32) n / Real.log y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ly := Real.log y
  have hly1 : 1 ≤ ly := BHB.M2.one_le_log hy
  have hly0 : 0 < ly := by linarith
  set wn := Real.log (n : ℝ) / ly with hwn_def
  have hwn_mem : wn ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_natCast_nonneg n) hly0.le, (div_le_one hly0).mpr (Real.log_le_log hn0 hny)⟩
  have hF0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  set C_rp : ℝ := 1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4)
  set Qset := (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n)
  set Pyn := (Finset.Icc 1 (⌊y⌋₊ / n)).filter Nat.Prime
  have hQ_up : ∀ p ∈ Pyn,
      Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      wn + Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      ((n * p : ℕ) : ℝ) ≤ y := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_le : p ≤ ⌊y⌋₊ / n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    have hnp_nat : n * p ≤ ⌊y⌋₊ := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hp_le
      rwa [mul_comm]
    have hnp_le : ((n * p : ℕ) : ℝ) ≤ y := (Nat.cast_le.mpr hnp_nat).trans (Nat.floor_le hy0.le)
    have hsum_le : wn + Real.log (p : ℝ) / ly ≤ 1 := by
      rw [hwn_def, ← add_div, ← Real.log_mul hn0.ne' hp0.ne', div_le_one hly0]
      exact Real.log_le_log (mul_pos hn0 hp0) (by simpa [Nat.cast_mul] using hnp_le)
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    exact ⟨⟨div_nonneg hlp0 hly0.le, by linarith [hwn_mem.1]⟩,
      ⟨by linarith [hwn_mem.1, div_nonneg hlp0 hly0.le], hsum_le⟩, hnp_le⟩
  have hfl_yn : ⌊y / (n : ℝ)⌋₊ = ⌊y⌋₊ / n := Nat.floor_div_natCast y n
  have hyn1 : 1 ≤ y / (n : ℝ) := (one_le_div hn0).mpr hny
  have hrp := BHB.MTP.AQ.sum_prime_log_rpow_le (δ := 1 / 32) (by norm_num) hyn1
  have hlog_yn : Real.log (y / (n : ℝ)) ≤ ly :=
    Real.log_le_log (by linarith) (div_le_self hy0.le (by exact_mod_cast hn1))
  have hpr_yn : ∑ p ∈ Pyn, Real.log (p : ℝ) / (p : ℝ) ≤ ly + A_pr := by
    dsimp only [Pyn]
    rw [← hfl_yn]
    exact (hApr (y / (n : ℝ)) hyn1).trans (by linarith)
  calc |∑ p ∈ Qset, _|
      ≤ ∑ p ∈ Qset, (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2)
          * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))
              + (Real.log (p : ℝ) / (p : ℝ)) / ly) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hp).2.2
        have hp_in : p ∈ Pyn := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpp⟩
        obtain ⟨hpmem, _, hnp_le⟩ := hQ_up p hp_in
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hnp1 : 1 ≤ n * p := Nat.mul_pos hn1 hpp.pos
        have hll := hAll (QrPoly t.q r) B (contDiff_QrPoly t.q r) (QrPoly_zero t.q_zero r) hB
          y hy2 ((n * p : ℕ) : ℝ) (by exact_mod_cast hnp1) hnp_le (n * p) hnp1
        have e : 1 - Real.log (y / ((n * p : ℕ) : ℝ)) / ly = wn + Real.log (p : ℝ) / ly := by
          rw [Nat.cast_mul, Real.log_div hy0.ne' (mul_ne_zero hn0.ne' hp0.ne'),
            Real.log_mul hn0.ne' hp0.ne', hwn_def]
          field_simp; ring
        rw [deriv_QrPoly, e] at hll
        have e2 : LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
              + ((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly
            = LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
              - ((n * p : ℕ) : ℝ) / φ (n * p) * (-dFPoly t.q r (wn + Real.log (p : ℝ) / ly)) / ly := by
          ring
        rw [e2, abs_mul]
        have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have hfac : |(Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ)|
            ≤ K * (Real.log (p : ℝ) / (ly * (p : ℝ))) := by
          rw [abs_div, abs_mul, abs_div, abs_of_nonneg hlp0, abs_of_pos hly0, abs_of_pos hp0]
          have h1 : Real.log (p : ℝ) / ly * |t.kh.eval (Real.log (p : ℝ) / ly)| / (p : ℝ)
              ≤ Real.log (p : ℝ) / ly * K / (p : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK _ hpmem) (div_nonneg hlp0 hly0.le)) hp0.le
          refine h1.trans (le_of_eq ?_); field_simp
        have hFnp : mobiusF (1 / 32) (n * p) ≤ 3 * mobiusF (1 / 32) n :=
          BHB.MT.mobiusF_mul_prime_le hn1 hpp hpn
        have hll' : |LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
              - ((n * p : ℕ) : ℝ) / φ (n * p) * (-dFPoly t.q r (wn + Real.log (p : ℝ) / ly)) / ly|
            ≤ 3 * (|A_ll| * B) * mobiusF (1 / 32) n
              * ((((n * p : ℕ) : ℝ) / y) ^ (1 / 32 : ℝ) / ly + 1 / ly ^ 2) := by
          refine hll.trans ?_
          have hAB : A_ll * B ≤ |A_ll| * B := mul_le_mul_of_nonneg_right (le_abs_self A_ll) hB0
          have hFnp0 : 0 < mobiusF (1 / 32) (n * p) := mobiusF_pos (by norm_num) _
          have h1 : A_ll * B * mobiusF (1 / 32) (n * p) ≤ 3 * (|A_ll| * B) * mobiusF (1 / 32) n := by
            calc A_ll * B * mobiusF (1 / 32) (n * p)
                ≤ (|A_ll| * B) * mobiusF (1 / 32) (n * p) := mul_le_mul_of_nonneg_right hAB hFnp0.le
              _ ≤ (|A_ll| * B) * (3 * mobiusF (1 / 32) n) :=
                  mul_le_mul_of_nonneg_left hFnp (by positivity)
              _ = 3 * (|A_ll| * B) * mobiusF (1 / 32) n := by ring
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hrpow_id : (Real.log (p : ℝ) / (ly * (p : ℝ))) * ((((n * p : ℕ) : ℝ) / y) ^ (1 / 32 : ℝ) / ly)
            = (1 / ly ^ 2) * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ))
                * (Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))) := by
          have e_ratio : ((n * p : ℕ) : ℝ) / y = (p : ℝ) * (y / (n : ℝ))⁻¹ := by
            rw [Nat.cast_mul]; field_simp
          rw [e_ratio, Real.mul_rpow hp0.le (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), Real.rpow_sub_one hp0.ne']
          field_simp
        calc |(Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ)| * |LLsum _ _ _ _ _ - _|
            ≤ (K * (Real.log (p : ℝ) / (ly * (p : ℝ))))
                * (3 * (|A_ll| * B) * mobiusF (1 / 32) n
                    * ((((n * p : ℕ) : ℝ) / y) ^ (1 / 32 : ℝ) / ly + 1 / ly ^ 2)) :=
              mul_le_mul hfac hll' (abs_nonneg _) (by positivity)
          _ = (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n)
                * ((Real.log (p : ℝ) / (ly * (p : ℝ))) * ((((n * p : ℕ) : ℝ) / y) ^ (1 / 32 : ℝ) / ly)
                  + (Real.log (p : ℝ) / (ly * (p : ℝ))) * (1 / ly ^ 2)) := by ring
          _ = _ := by rw [hrpow_id]; field_simp
    _ ≤ ∑ p ∈ Pyn, (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2)
          * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))
              + (Real.log (p : ℝ) / (p : ℝ)) / ly) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
          fun p _ _ => by
            have := Real.log_natCast_nonneg p
            have := Real.rpow_nonneg (Nat.cast_nonneg p) ((1 / 32 : ℝ) - 1)
            have := Real.rpow_nonneg (div_nonneg hy0.le hn0.le) (-(1 / 32 : ℝ))
            positivity
    _ = (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2)
          * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ))
                * (∑ p ∈ Pyn, Real.log (p : ℝ) * (p : ℝ) ^ ((1 / 32 : ℝ) - 1))
              + (∑ p ∈ Pyn, Real.log (p : ℝ) / (p : ℝ)) / ly) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2)
          * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (C_rp * (y / (n : ℝ)) ^ (1 / 32 : ℝ))
              + (ly + A_pr) / ly) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          dsimp only [Pyn]
          rw [← hfl_yn]
          exact hrp
        · exact div_le_div_of_nonneg_right hpr_yn hly0.le
    _ ≤ 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) * mobiusF (1 / 32) n / ly ^ 2 := by
        have hcancel : (y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (C_rp * (y / (n : ℝ)) ^ (1 / 32 : ℝ)) = C_rp := by
          have h1 : (y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (y / (n : ℝ)) ^ (1 / 32 : ℝ) = 1 := by
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          calc (y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (C_rp * (y / (n : ℝ)) ^ (1 / 32 : ℝ))
              = C_rp * ((y / (n : ℝ)) ^ (-(1 / 32 : ℝ)) * (y / (n : ℝ)) ^ (1 / 32 : ℝ)) := by ring
            _ = C_rp * 1 := by rw [h1]
            _ = C_rp := mul_one _
        have hdiv : (ly + A_pr) / ly ≤ 1 + A_pr := by
          rw [add_div, div_self hly0.ne']
          linarith [div_le_self hApr0 hly1]
        rw [hcancel]
        calc (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2) * (C_rp + (ly + A_pr) / ly)
            ≤ (3 * K * (|A_ll| * B) * mobiusF (1 / 32) n / ly ^ 2) * (C_rp + 1 + A_pr) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
theorem Tsum_mk_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t : MarkTerm) (r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |Tsum (fun k => QrPoly t.q r (Real.log (y / k) / Real.log y) * kapSum t.kh y k) ⌊y⌋₊ n
          - (n : ℝ) / φ n
              * (-kapSum t.kh y n * dFPoly t.q r (Real.log (n : ℝ) / Real.log y)
                  + Hmk t.q t.kh r (Real.log (n : ℝ) / Real.log y)) / Real.log y|
        ≤ A * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
  obtain ⟨A_ll, hAll⟩ := LLsum_asymp hM
  obtain ⟨B, hB0, hB⟩ := exists_C2_bound_QrPoly t.q r
  obtain ⟨K_cap, hKcap0, hKcap⟩ := abs_kapSum_le t.kh
  obtain ⟨K, hK0, hK⟩ := exists_bound_Icc_one (fun u => t.kh.eval u) t.kh.continuous
  obtain ⟨K', hK'0, hK'⟩ := exists_bound_Icc_one (fun u => t.kh.derivative.eval u)
    t.kh.derivative.continuous
  obtain ⟨D₀, D₁, hD₀, hD₁, hdF0, hdF1⟩ := exists_C1_bound_Icc (dFPoly t.q r) (contDiff_dFPoly t.q r)
  obtain ⟨A_ms, hAms0, hAms⟩ := sum_prime_log_div_mul_sub_one_le
  obtain ⟨A_pr, hApr0, hApr⟩ := BHB.MTP.sum_prime_log_div_le
  obtain ⟨A_pC1, hApC10, hpC1⟩ := sum_prime_log_div_C1
  set C_rp : ℝ := 1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4) with hCrp_def
  have hCrp0 : 0 ≤ C_rp := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  set C_mert : ℝ := A_pC1 * (K * D₀ + (K' * D₀ + K * D₁)) with hCmert_def
  have hCmert0 : 0 ≤ C_mert := by positivity
  set A_tot : ℝ := K_cap * (|A_ll| * B)
      + 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr)
      + K * D₀ * A_ms
      + K * D₀
      + C_mert
  refine ⟨A_tot, by positivity, fun y hy n hsq hny => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := BHB.M2.one_le_log hy
  have hly0 : 0 < Real.log y := by linarith
  set ly := Real.log y with hly_def
  set wn := Real.log (n : ℝ) / ly with hwn_def
  have hwn_mem : wn ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_natCast_nonneg n) hly0.le,
      (div_le_one hly0).mpr (Real.log_le_log hn0 hny)⟩
  have hF0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hF1 : 1 ≤ mobiusF (1 / 32) n := one_le_mobiusF (by norm_num) n
  have hN1 : 1 ≤ (n : ℝ) / φ n := one_le_div_totient hn1
  have hNF0 : 0 < (n : ℝ) / φ n * mobiusF (1 / 32) n := mul_pos (by linarith) hF0
  have hSp0 : 0 ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [Tsum_mk_eq (QrPoly t.q r) t.kh hy0.le hn1]
  have hP1 : |kapSum t.kh y n * (LLsum (QrPoly t.q r) y n n 0
        + (n : ℝ) / φ n * dFPoly t.q r wn / ly)|
      ≤ K_cap * (|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
    have hll := (hAll (QrPoly t.q r) B (contDiff_QrPoly t.q r) (QrPoly_zero t.q_zero r) hB
      y hy2 n (by exact_mod_cast hn1) hny n hn1).1
    have e : 1 - Real.log (y / n) / ly = wn := by
      rw [Real.log_div hy0.ne' hn0.ne', sub_div, div_self hly0.ne', hwn_def]; ring
    rw [deriv_QrPoly, e] at hll
    have e2 : LLsum (QrPoly t.q r) y n n 0 + (n : ℝ) / φ n * dFPoly t.q r wn / ly
        = LLsum (QrPoly t.q r) y n n 0 - (n : ℝ) / φ n * (-dFPoly t.q r wn) / ly := by ring
    rw [e2, abs_mul]
    have hE1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / ly + 1 / ly ^ 2 ≤ errFac y n := by
      unfold errFac; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly ^ 2) hSp0]
    have hll' : |LLsum (QrPoly t.q r) y n n 0 - (n : ℝ) / φ n * (-dFPoly t.q r wn) / ly|
        ≤ (|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
      refine hll.trans ?_
      have h1 : A_ll * B * mobiusF (1 / 32) n ≤ (|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) := by
        calc A_ll * B * mobiusF (1 / 32) n
            ≤ (|A_ll| * B) * mobiusF (1 / 32) n :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A_ll) hB0) hF0.le
          _ ≤ (|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hF0.le hN1) (by positivity)
      exact mul_le_mul h1 hE1 (by positivity) (by positivity)
    calc |kapSum t.kh y n| * |LLsum (QrPoly t.q r) y n n 0 - _|
        ≤ K_cap * ((|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n) :=
          mul_le_mul (hKcap y hy2 n hsq hny) hll' (abs_nonneg _) hKcap0
      _ = _ := by ring
  set Qset := (Finset.Icc 1 (⌊y⌋₊ / n)).filter (fun p => p.Prime ∧ ¬ p ∣ n)
  set Pyn := (Finset.Icc 1 (⌊y⌋₊ / n)).filter Nat.Prime
  have hQ_up : ∀ p ∈ Pyn, Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      wn + Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 ∧
      ((n * p : ℕ) : ℝ) ≤ y := by
    intro p hp
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hnp_le : ((n * p : ℕ) : ℝ) ≤ y := by
      have : n * p ≤ ⌊y⌋₊ := (Nat.mul_le_mul_left n h1.2).trans (Nat.mul_div_le ⌊y⌋₊ n)
      exact ((Nat.cast_le (α := ℝ)).mpr this).trans (Nat.floor_le hy0.le)
    have hsum_le : wn + Real.log (p : ℝ) / ly ≤ 1 := by
      rw [hwn_def, ← add_div, ← Real.log_mul hn0.ne' hp0.ne', div_le_one hly0]
      exact Real.log_le_log (mul_pos hn0 hp0) (by simpa [Nat.cast_mul] using hnp_le)
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    exact ⟨⟨div_nonneg hlp0 hly0.le, by linarith [hwn_mem.1]⟩,
      ⟨by linarith [hwn_mem.1, div_nonneg hlp0 hly0.le], hsum_le⟩, hnp_le⟩
  have hP2a : |∑ p ∈ Qset,
        ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
          * (LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
              + ((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly)|
      ≤ 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) * mobiusF (1 / 32) n / ly ^ 2 :=
    Tsum_mk_hP2a t r hB0 hK0 hApr0
      (fun Q B' hQ hQ0 hQB y' hy' kk hkk hkky d hd =>
        (hAll Q B' hQ hQ0 hQB y' hy' kk hkk hkky d hd).1)
      hB hK hApr hy hn1 hny
  have hP2_main_rew : -(∑ p ∈ Qset,
        ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
          * (-(((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly)))
      = ((n : ℝ) / φ n / ly) * ∑ p ∈ Qset,
          (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (t.kh.eval (Real.log (p : ℝ) / ly) / ly
            * dFPoly t.q r (wn + Real.log (p : ℝ) / ly)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hp).2.2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
    rw [BHB.MT.div_totient_mul_prime hn1 hpp hpn]
    field_simp
  set S_Q : ℝ := ∑ p ∈ Qset, (Real.log (p : ℝ) / ((p : ℝ) - 1))
      * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly))
  set S_Qp : ℝ := ∑ p ∈ Qset, (Real.log (p : ℝ) / (p : ℝ))
      * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly))
  set S_all : ℝ := ∑ p ∈ Pyn, (Real.log (p : ℝ) / (p : ℝ))
      * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly))
  have h2c1 : |S_Q - S_Qp| ≤ K * D₀ * A_ms / ly := by
    have hdiff : S_Q - S_Qp = ∑ p ∈ Qset,
        (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
          * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly)) := by
      simp only [S_Q, S_Qp, ← Finset.sum_sub_distrib, ← sub_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      congr 1; field_simp; ring
    rw [hdiff]
    calc |∑ p ∈ Qset, _|
        ≤ ∑ p ∈ Qset, (K * D₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          have hp_in : p ∈ Pyn := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpp⟩
          obtain ⟨hpmem, hsum_mem, _⟩ := hQ_up p hp_in
          rw [abs_mul, abs_of_nonneg (div_nonneg hlp0 (by nlinarith)), abs_mul,
            abs_div, abs_of_pos hly0]
          have h1 := mul_le_mul (div_le_div_of_nonneg_right (hK _ hpmem) hly0.le)
            (hdF0 _ hsum_mem) (abs_nonneg _) (by positivity)
          calc (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * ((|t.kh.eval _| / ly) * |dFPoly _ _ _|)
              ≤ (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * ((K / ly) * D₀) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg hlp0 (by nlinarith))
            _ = _ := by ring
      _ ≤ ∑ p ∈ Pyn, (K * D₀ / ly) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
            fun p hp _ => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              have := Real.log_natCast_nonneg p
              positivity
      _ = (K * D₀ / ly) * ∑ p ∈ Pyn, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ (K * D₀ / ly) * A_ms := mul_le_mul_of_nonneg_left (hAms (⌊y⌋₊ / n)) (by positivity)
      _ = K * D₀ * A_ms / ly := by ring
  have h2c2 : |S_Qp - S_all| ≤ K * D₀ / ly * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
    have hsplit : S_all = S_Qp + ∑ p ∈ Pyn.filter (fun p => p ∣ n),
        (Real.log (p : ℝ) / (p : ℝ))
          * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Pyn (fun p => ¬ p ∣ n)
        (fun p => (Real.log (p : ℝ) / (p : ℝ))
          * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly)))
      have hf1 : Pyn.filter (fun p => ¬ p ∣ n) = Qset := by ext p; simp [Pyn, Qset, and_assoc]
      have hf2 : Pyn.filter (fun p => ¬ ¬ p ∣ n) = Pyn.filter (fun p => p ∣ n) := by ext p; simp
      rw [hf1, hf2] at h1
      exact h1.symm
    have hsub : S_Qp - S_all = -(∑ p ∈ Pyn.filter (fun p => p ∣ n),
        (Real.log (p : ℝ) / (p : ℝ))
          * (t.kh.eval (Real.log (p : ℝ) / ly) / ly * dFPoly t.q r (wn + Real.log (p : ℝ) / ly))) := by
      linarith
    rw [hsub, abs_neg]
    have hsub_pf : Pyn.filter (fun p => p ∣ n) ⊆ n.primeFactors := fun p hp => by
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp.1).2, hp.2, hsq.ne_zero⟩
    calc |∑ p ∈ Pyn.filter (fun p => p ∣ n), _|
        ≤ ∑ p ∈ Pyn.filter (fun p => p ∣ n), (K * D₀ / ly) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hp_in : p ∈ Pyn := (Finset.mem_filter.mp hp).1
          obtain ⟨hpmem, hsum_mem, _⟩ := hQ_up p hp_in
          have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          rw [abs_mul, abs_of_nonneg (div_nonneg hlp0 (Nat.cast_nonneg p)), abs_mul,
            abs_div, abs_of_pos hly0]
          have h1 := mul_le_mul (div_le_div_of_nonneg_right (hK _ hpmem) hly0.le)
            (hdF0 _ hsum_mem) (abs_nonneg _) (by positivity)
          calc (Real.log (p : ℝ) / (p : ℝ)) * ((|t.kh.eval _| / ly) * |dFPoly _ _ _|)
              ≤ (Real.log (p : ℝ) / (p : ℝ)) * ((K / ly) * D₀) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg hlp0 (Nat.cast_nonneg p))
            _ = _ := by ring
      _ ≤ ∑ p ∈ n.primeFactors, (K * D₀ / ly) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun p _ _ =>
            mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      _ = K * D₀ / ly * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum]
  have h2c3 : |S_all - Hmk t.q t.kh r wn| ≤ C_mert / ly :=
    Tsum_mk_h2c3 t r hApC10 hK0 hK'0 hD₀ hD₁ hpC1 hK hK' hdF0 hdF1 hy hn1 hny
  have hP2_id : -(∑ p ∈ Qset,
        ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
          * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
        - (n : ℝ) / φ n * Hmk t.q t.kh r wn / ly
      = -(∑ p ∈ Qset,
          ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
            * (LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
                + ((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly))
        + ((n : ℝ) / φ n / ly) * ((S_Q - S_Qp) + (S_Qp - S_all) + (S_all - Hmk t.q t.kh r wn)) := by
    have h0 : -(∑ p ∈ Qset,
          ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
            * (LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
                + ((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly))
        = -(∑ p ∈ Qset,
            ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
              * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
          - ((n : ℝ) / φ n / ly) * S_Q := by
      have hneg := hP2_main_rew
      have hadd : ∑ p ∈ Qset,
          ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
            * (LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0
                + ((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly)
          = (∑ p ∈ Qset,
              ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
                * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
            - (∑ p ∈ Qset,
              ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
                * (-(((n * p : ℕ) : ℝ) / φ (n * p) * dFPoly t.q r (wn + Real.log (p : ℝ) / ly) / ly))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hadd]
      linarith
    rw [h0]
    ring
  have h1_le_err : 1 / ly ^ 2 ≤ errFac y n := by
    unfold errFac
    have h1 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / ly := by positivity
    have h2 : 0 ≤ 1 / ly ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by positivity
    linarith
  have hSp_le_err : 1 / ly ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ errFac y n := by
    unfold errFac
    have h1 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / ly := by positivity
    have h2 : 0 ≤ 1 / ly ^ 2 := by positivity
    linarith
  have hP2 : |-(∑ p ∈ Qset,
        ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
          * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
        - (n : ℝ) / φ n * Hmk t.q t.kh r wn / ly|
      ≤ (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) + K * D₀ * A_ms + K * D₀ + C_mert)
          * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
    rw [hP2_id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) / φ n) hly0)]
    have hA : 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) * mobiusF (1 / 32) n / ly ^ 2
        ≤ (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr))
            * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
      have h1 : mobiusF (1 / 32) n / ly ^ 2 ≤ ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (le_mul_of_one_le_left hF0.le hN1) h1_le_err (by positivity) hNF0.le
      have hcoeff : 0 ≤ 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) := by positivity
      calc 3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) * mobiusF (1 / 32) n / ly ^ 2
          = (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr)) * (mobiusF (1 / 32) n / ly ^ 2) := by ring
        _ ≤ (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr))
              * (((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n) :=
            mul_le_mul_of_nonneg_left h1 hcoeff
        _ = (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr))
              * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by ring
    have hB_tri : |(S_Q - S_Qp) + (S_Qp - S_all) + (S_all - Hmk t.q t.kh r wn)|
        ≤ (K * D₀ * A_ms + C_mert) / ly
          + K * D₀ / ly * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
      refine (abs_add_three _ _ _).trans ?_
      have : K * D₀ * A_ms / ly + C_mert / ly = (K * D₀ * A_ms + C_mert) / ly := by ring
      linarith [h2c1, h2c2, h2c3]
    have hB' : ((n : ℝ) / φ n / ly) * |(S_Q - S_Qp) + (S_Qp - S_all) + (S_all - Hmk t.q t.kh r wn)|
        ≤ (K * D₀ * A_ms + K * D₀ + C_mert) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by
      have h1 : ((n : ℝ) / φ n / ly)
            * ((K * D₀ * A_ms + C_mert) / ly
                + K * D₀ / ly * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ))
          = (K * D₀ * A_ms + C_mert) * ((n : ℝ) / φ n * (1 / ly ^ 2))
            + (K * D₀) * ((n : ℝ) / φ n
                * (1 / ly ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ))) := by
        field_simp
      have hNF_ge : (n : ℝ) / φ n ≤ (n : ℝ) / φ n * mobiusF (1 / 32) n :=
        le_mul_of_one_le_right (by linarith) hF1
      have h2 : (n : ℝ) / φ n * (1 / ly ^ 2) ≤ ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n :=
        mul_le_mul hNF_ge h1_le_err (by positivity) hNF0.le
      have h3 : (n : ℝ) / φ n * (1 / ly ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ))
          ≤ ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n :=
        mul_le_mul hNF_ge hSp_le_err (by positivity) hNF0.le
      calc ((n : ℝ) / φ n / ly) * |_ + _ + _|
          ≤ ((n : ℝ) / φ n / ly) * ((K * D₀ * A_ms + C_mert) / ly
                + K * D₀ / ly * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_tri (by positivity)
        _ = (K * D₀ * A_ms + C_mert) * ((n : ℝ) / φ n * (1 / ly ^ 2))
            + (K * D₀) * ((n : ℝ) / φ n
                * (1 / ly ^ 2 * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ))) := h1
        _ ≤ (K * D₀ * A_ms + C_mert) * (((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n)
            + (K * D₀) * (((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n) :=
            add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
              (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by ring
    linarith [hP2a]
  have hcomb : kapSum t.kh y n * LLsum (QrPoly t.q r) y n n 0
        - (∑ p ∈ Qset, ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
            * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
        - (n : ℝ) / φ n * (-kapSum t.kh y n * dFPoly t.q r wn + Hmk t.q t.kh r wn) / ly
      = kapSum t.kh y n * (LLsum (QrPoly t.q r) y n n 0 + (n : ℝ) / φ n * dFPoly t.q r wn / ly)
        + (-(∑ p ∈ Qset, ((Real.log (p : ℝ) / ly) * t.kh.eval (Real.log (p : ℝ) / ly) / (p : ℝ))
              * LLsum (QrPoly t.q r) y ((n * p : ℕ) : ℝ) (n * p) 0)
            - (n : ℝ) / φ n * Hmk t.q t.kh r wn / ly) := by ring
  rw [hcomb]
  refine (abs_add_le _ _).trans ?_
  have hsum_eq : K_cap * (|A_ll| * B) * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n
        + (3 * K * (|A_ll| * B) * (C_rp + 1 + A_pr) + K * D₀ * A_ms + K * D₀ + C_mert)
            * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n
      = A_tot * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n := by ring
  linarith [hP1, hP2]
theorem term_core_mk {ψ ph σ n N F w m₁ m₂ T₁ T₂ ly E x Sp A B : ℝ}
    (hn : 0 < n) (hph : 0 < ph) (hN : N = n / ph) (hN1 : 1 ≤ N) (hF : 1 ≤ F) (hσ : 0 ≤ σ)
    (hly : 1 ≤ ly) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm₁ : |m₁| ≤ B) (hm₂ : |m₂| ≤ B)
    (hx0 : 0 ≤ x) (hSp : 0 ≤ Sp) (hE : E = x / ly + 1 / ly ^ 2 + 1 / ly ^ 2 * Sp)
    (hE3 : E ≤ 3 / ly)
    (hT₁ : |T₁ - N * m₁ / ly| ≤ A * (N * F) * E)
    (hT₂ : |T₂ - N * m₂ / ly| ≤ A * (N * F) * E)
    (hρ : |ψ - ph * w| ≤ 3 / ly * σ * Sp) (hψ : |ψ| ≤ σ) :
    |ψ / n ^ 2 * T₁ * T₂ - 1 / ph * (m₁ * m₂ * w) / ly ^ 2|
      ≤ (3 * B ^ 2 + 2 * A * B + 3 * A ^ 2) * (σ / n * N ^ 2 * F ^ 2 / n)
        * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp) := by
  have hly0 : 0 < ly := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hFF : F ≤ F ^ 2 := by nlinarith
  have hF21 : 1 ≤ F ^ 2 := by nlinarith
  set R₁ := T₁ - N * m₁ / ly with hR₁
  set R₂ := T₂ - N * m₂ / ly with hR₂
  set ρ := ψ - ph * w with hρd
  set K := σ / n * N ^ 2 * F ^ 2 / n with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ψ / n ^ 2 * T₁ * T₂ - 1 / ph * (m₁ * m₂ * w) / ly ^ 2
      = ρ * (N ^ 2 * (m₁ * m₂) / (n ^ 2 * ly ^ 2))
        + ψ / n ^ 2 * (R₁ * R₂ + N * m₁ / ly * R₂ + R₁ * (N * m₂ / ly)) := by
    rw [hR₁, hR₂, hρd, hN]
    field_simp
    ring
  have ha : |ρ * (N ^ 2 * (m₁ * m₂) / (n ^ 2 * ly ^ 2))| ≤ 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp) := by
    have hnl : 0 < n ^ 2 * ly ^ 2 := by positivity
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N ^ 2),
      abs_of_pos hnl]
    have h12 : |m₁| * |m₂| ≤ B * B := mul_le_mul hm₁ hm₂ (abs_nonneg _) hB
    have h3 : N ^ 2 * (|m₁| * |m₂|) / (n ^ 2 * ly ^ 2) ≤ N ^ 2 * (B * B) / (n ^ 2 * ly ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) hnl.le
    calc |ρ| * (N ^ 2 * (|m₁| * |m₂|) / (n ^ 2 * ly ^ 2))
        ≤ (3 / ly * σ * Sp) * (N ^ 2 * (B * B) / (n ^ 2 * ly ^ 2)) :=
          mul_le_mul hρ h3 (by positivity) (by positivity)
      _ = 3 * B ^ 2 * (σ / n * N ^ 2 * 1 / n) * (1 / ly ^ 3 * Sp) := by field_simp
      _ ≤ 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp) := by
          rw [hK]
          have h6 : σ / n * N ^ 2 * 1 / n ≤ σ / n * N ^ 2 * F ^ 2 / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF21 (by positivity)) hn.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)
  have hM₁ : |N * m₁ / ly| ≤ N * B / ly := by
    rw [abs_div, abs_mul, abs_of_pos hN0, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ hN0.le) hly0.le
  have hM₂ : |N * m₂ / ly| ≤ N * B / ly := by
    rw [abs_div, abs_mul, abs_of_pos hN0, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm₂ hN0.le) hly0.le
  have hEly : 0 ≤ E / ly := by positivity
  have hin : |R₁ * R₂ + N * m₁ / ly * R₂ + R₁ * (N * m₂ / ly)|
      ≤ (3 * A ^ 2 + 2 * A * B) * (N ^ 2 * F ^ 2) * (E / ly) := by
    have h1 : |R₁ * R₂| ≤ 3 * A ^ 2 * (N ^ 2 * F ^ 2) * (E / ly) := by
      rw [abs_mul]
      calc |R₁| * |R₂| ≤ (A * (N * F) * E) * (A * (N * F) * E) :=
            mul_le_mul hT₁ hT₂ (abs_nonneg _) (by positivity)
        _ = A ^ 2 * (N ^ 2 * F ^ 2) * E * E := by ring
        _ ≤ A ^ 2 * (N ^ 2 * F ^ 2) * E * (3 / ly) := mul_le_mul_of_nonneg_left hE3 (by positivity)
        _ = 3 * A ^ 2 * (N ^ 2 * F ^ 2) * (E / ly) := by ring
    have h2 : |N * m₁ / ly * R₂| ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) := by
      rw [abs_mul]
      calc |N * m₁ / ly| * |R₂| ≤ (N * B / ly) * (A * (N * F) * E) :=
            mul_le_mul hM₁ hT₂ (abs_nonneg _) (by positivity)
        _ = A * B * (N ^ 2 * F) * (E / ly) := by ring
        _ ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFF (by positivity)) (by positivity))
              hEly
    have h3 : |R₁ * (N * m₂ / ly)| ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) := by
      rw [abs_mul]
      calc |R₁| * |N * m₂ / ly| ≤ (A * (N * F) * E) * (N * B / ly) :=
            mul_le_mul hT₁ hM₂ (abs_nonneg _) (by positivity)
        _ = A * B * (N ^ 2 * F) * (E / ly) := by ring
        _ ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFF (by positivity)) (by positivity))
              hEly
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have hb : |ψ / n ^ 2 * (R₁ * R₂ + N * m₁ / ly * R₂ + R₁ * (N * m₂ / ly))|
      ≤ (3 * A ^ 2 + 2 * A * B) * K * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp) := by
    have hn2 : (0 : ℝ) < n ^ 2 := by positivity
    rw [abs_mul, abs_div, abs_of_pos hn2]
    calc |ψ| / n ^ 2 * |R₁ * R₂ + N * m₁ / ly * R₂ + R₁ * (N * m₂ / ly)|
        ≤ σ / n ^ 2 * ((3 * A ^ 2 + 2 * A * B) * (N ^ 2 * F ^ 2) * (E / ly)) :=
          mul_le_mul (div_le_div_of_nonneg_right hψ hn2.le) hin (abs_nonneg _) (by positivity)
      _ = (3 * A ^ 2 + 2 * A * B) * K * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp) := by
          rw [hE, hK]; field_simp
  rw [key]
  have p1 : 0 ≤ K * (x / ly ^ 2 + 1 / ly ^ 3) := by positivity
  have h := abs_add_le (ρ * (N ^ 2 * (m₁ * m₂) / (n ^ 2 * ly ^ 2)))
    (ψ / n ^ 2 * (R₁ * R₂ + N * m₁ / ly * R₂ + R₁ * (N * m₂ / ly)))
  have h3B : 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp)
      ≤ 3 * B ^ 2 * K * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp) := by
    nlinarith [sq_nonneg B]
  linarith
theorem sum_T_prod_asymp (A₁ A₂ : ℝ → ℕ → ℝ) (m₁ m₂ : ℝ → ℕ → ℝ) (r₃ : ℕ) (hr₃ : r₃ ≤ 3)
    (B A_err : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A_err)
    (hm₁ : ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → |m₁ y n| ≤ B)
    (hm₂ : ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → |m₂ y n| ≤ B)
    (hT₁ : ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |Tsum (A₁ y) ⌊y⌋₊ n - (n : ℝ) / φ n * m₁ y n / Real.log y|
        ≤ A_err * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n)
    (hT₂ : ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |Tsum (A₂ y) ⌊y⌋₊ n - (n : ℝ) / φ n * m₂ y n / Real.log y|
        ≤ A_err * ((n : ℝ) / φ n * mobiusF (1 / 32) n) * errFac y n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
              * Tsum (A₁ y) ⌊y⌋₊ n * Tsum (A₂ y) ⌊y⌋₊ n
          - (1 / Real.log y ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
              ((μ n : ℝ) ^ 2 / φ n) * (m₁ y n * m₂ y n * (Real.log (n : ℝ) / Real.log y) ^ r₃)|
        ≤ C / Real.log y ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := BHB.M2.sum_tw_rpow_le
  obtain ⟨C₂, hC₂⟩ := BHB.M2.sum_tw_le
  obtain ⟨C₃, hC₃⟩ := BHB.M2.sum_tw_additive_le
  set K := 3 * B ^ 2 + 2 * A_err * B + 3 * A_err ^ 2 with hK_def
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * (|C₁| + 2 * |C₂| + 2 * |C₃|), by positivity, fun y hy => ?_⟩
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := BHB.M2.one_le_log hy
  have hly0 : 0 < Real.log y := by linarith
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  have hl3 : 0 < Real.log y ^ 3 := by positivity
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * Tsum (A₁ y) ⌊y⌋₊ n * Tsum (A₂ y) ⌊y⌋₊ n)
        - (1 / Real.log y ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ((μ n : ℝ) ^ 2 / φ n) * (m₁ y n * m₂ y n * (Real.log (n : ℝ) / Real.log y) ^ r₃)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
                * Tsum (A₁ y) ⌊y⌋₊ n * Tsum (A₂ y) ⌊y⌋₊ n
              - 1 / (φ n : ℝ) * (m₁ y n * m₂ y n * (Real.log (n : ℝ) / Real.log y) ^ r₃)
                  / Real.log y ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdiff]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      |(μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * Tsum (A₁ y) ⌊y⌋₊ n * Tsum (A₂ y) ⌊y⌋₊ n
          - 1 / (φ n : ℝ) * (m₁ y n * m₂ y n * (Real.log (n : ℝ) / Real.log y) ^ r₃)
              / Real.log y ^ 2)|
      ≤ K * ((μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
          + (μ n : ℝ) ^ 2 * tw n / n / Real.log y ^ 3
          + (μ n : ℝ) ^ 2 * tw n / n * (∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ))
              / Real.log y ^ 3) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hn).2
    by_cases hsq : Squarefree n
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
      obtain ⟨hρ, hψ⟩ := BHB.M2.psi_approx hy2 hsq hny hr₃
      have hσ : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) := Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
      have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) :=
        Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
      have core := term_core_mk (ψ := psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n)
        (w := (Real.log (n : ℝ) / Real.log y) ^ r₃)
        (T₁ := Tsum (A₁ y) ⌊y⌋₊ n) (T₂ := Tsum (A₂ y) ⌊y⌋₊ n)
        hn0 hφ rfl (one_le_div_totient hn1) (one_le_mobiusF (by norm_num) n) hσ hly hA hB
        (hm₁ y hy n hsq hny) (hm₂ y hy n hsq hny) hx0 hSp rfl (errFac_le hy hsq hny)
        (hT₁ y hy n hsq hny) (hT₂ y hy n hsq hny) hρ hψ
      have etw : tw n / n = (∑ d ∈ n.divisors, (d : ℝ)) / n * ((n : ℝ) / φ n) ^ 2
          * mobiusF (1 / 32) n ^ 2 / n := by
        unfold tw
        rw [BHB.M2.DG.sum_divisors_inv hn1]
      rw [← etw] at core
      refine core.trans (le_of_eq ?_)
      rw [hK_def]
      ring
    · rw [TA.moebius_sq_of_not_squarefree hsq]
      simp
  have hS₁ := hC₁ y hy2
  have hS₂ := hC₂ y hy2
  have hS₃ := hC₃ y hy2
  have h1ly : (1 + Real.log y) / Real.log y ^ 3 ≤ 2 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hl3 hl2]
    nlinarith [mul_pos hl2 hly0, mul_nonneg hl2.le (by linarith : (0 : ℝ) ≤ Real.log y - 1)]
  calc |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, _|
      ≤ K * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ))
              / Real.log y ^ 2
            + (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n) / Real.log y ^ 3
            + (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n
                * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / (p : ℝ)) / Real.log y ^ 3) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ K * (|C₁| / Real.log y ^ 2 + 2 * |C₂| / Real.log y ^ 2 + 2 * |C₃| / Real.log y ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hK0
        · exact div_le_div_of_nonneg_right (hS₁.trans (le_abs_self _)) hl2.le
        · calc _ ≤ |C₂| * (1 + Real.log y) / Real.log y ^ 3 :=
                div_le_div_of_nonneg_right (hS₂.trans
                  (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
            _ = |C₂| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
            _ ≤ |C₂| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
            _ = 2 * |C₂| / Real.log y ^ 2 := by ring
        · calc _ ≤ |C₃| * (1 + Real.log y) / Real.log y ^ 3 :=
                div_le_div_of_nonneg_right (hS₃.trans
                  (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
            _ = |C₃| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
            _ ≤ |C₃| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
            _ = 2 * |C₃| / Real.log y ^ 2 := by ring
    _ = K * (|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2 := by ring
def SmonoPair (a₁ a₂ : ℝ → ℕ → ℝ) (y : ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (μ k₁ : ℝ) * (μ k₂ : ℝ) * a₁ y k₁ * a₂ y k₂
      * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
      * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃
def aStd (P : Polynomial ℝ) (y : ℝ) (k : ℕ) : ℝ :=
  P.eval (Real.log (y / k) / Real.log y)
def aMk (t : MarkTerm) (y : ℝ) (k : ℕ) : ℝ :=
  t.q.eval (Real.log (y / k) / Real.log y) * kapSum t.kh y k
theorem SmonoPair_swap (a₁ a₂ : ℝ → ℕ → ℝ) (y : ℝ) (r₁ r₂ r₃ : ℕ) :
    SmonoPair a₁ a₂ y r₁ r₂ r₃ = SmonoPair a₂ a₁ y r₂ r₁ r₃ := by
  unfold SmonoPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Nat.gcd_comm k₁ k₂]
  ring
theorem aStd_mul_pow (P : Polynomial ℝ) {y : ℝ} (hy : 2 ≤ y) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    aStd P y k * (Real.log (k : ℝ) / Real.log y) ^ r
      = QrPoly P r (Real.log (y / k) / Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have e : 1 - Real.log (y / k) / Real.log y = Real.log (k : ℝ) / Real.log y := by
    rw [Real.log_div hy0.ne' hk0.ne', sub_div, div_self hly.ne']; ring
  unfold aStd QrPoly
  rw [e]
theorem aMk_mul_pow (t : MarkTerm) {y : ℝ} (hy : 2 ≤ y) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    aMk t y k * (Real.log (k : ℝ) / Real.log y) ^ r
      = QrPoly t.q r (Real.log (y / k) / Real.log y) * kapSum t.kh y k := by
  have e := aStd_mul_pow t.q hy hk r
  unfold aStd at e
  unfold aMk
  calc t.q.eval (Real.log (y / k) / Real.log y) * kapSum t.kh y k * (Real.log (k : ℝ) / Real.log y) ^ r
      = (t.q.eval (Real.log (y / k) / Real.log y) * (Real.log (k : ℝ) / Real.log y) ^ r)
          * kapSum t.kh y k := by ring
    _ = QrPoly t.q r (Real.log (y / k) / Real.log y) * kapSum t.kh y k := by rw [e]
theorem SmonoPair_eq_gcd_sum (a₁ a₂ A₁ A₂ : ℝ → ℕ → ℝ) {y : ℝ} (r₁ r₂ r₃ : ℕ)
    (h1 : ∀ k ∈ Finset.Icc 1 ⌊y⌋₊, a₁ y k * (Real.log (k : ℝ) / Real.log y) ^ r₁ = A₁ y k)
    (h2 : ∀ k ∈ Finset.Icc 1 ⌊y⌋₊, a₂ y k * (Real.log (k : ℝ) / Real.log y) ^ r₂ = A₂ y k) :
    SmonoPair a₁ a₂ y r₁ r₂ r₃
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * Tsum (A₁ y) ⌊y⌋₊ n * Tsum (A₂ y) ⌊y⌋₊ n := by
  rw [← mk_gcd_sum_eq ⌊y⌋₊ (A₁ y) (A₂ y) (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃)]
  unfold SmonoPair
  refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [← h1 k₁ hk₁, ← h2 k₂ hk₂]
  ring
theorem abs_mStd_le (P : Polynomial ℝ) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |-dFPoly P r (Real.log (n : ℝ) / Real.log y)| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_Icc_one (dFPoly P r) (contDiff_dFPoly P r).continuous
  refine ⟨B, hB0, fun y hy n hsq hny => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  rw [abs_neg]
  exact hB _ ⟨div_nonneg (Real.log_natCast_nonneg n) hly0.le,
    (div_le_one hly0).mpr (Real.log_le_log hn0 hny)⟩
theorem abs_mMk_le (t : MarkTerm) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 3 ≤ y → ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
      |-kapSum t.kh y n * dFPoly t.q r (Real.log (n : ℝ) / Real.log y)
          + Hmk t.q t.kh r (Real.log (n : ℝ) / Real.log y)| ≤ B := by
  obtain ⟨K, hK0, hK⟩ := abs_kapSum_le t.kh
  obtain ⟨D, hD0, hD⟩ := exists_bound_Icc_one (dFPoly t.q r) (contDiff_dFPoly t.q r).continuous
  obtain ⟨H, hH0, hH⟩ := exists_bound_Icc_one (Hmk t.q t.kh r) (contDiff_Hmk t.q t.kh r).continuous
  refine ⟨K * D + H, by positivity, fun y hy n hsq hny => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hmem : Real.log (n : ℝ) / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_natCast_nonneg n) hly0.le,
      (div_le_one hly0).mpr (Real.log_le_log hn0 hny)⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ (hH _ hmem))
  rw [abs_mul, abs_neg]
  exact mul_le_mul (hK y (by linarith) n hsq hny) (hD _ hmem) (abs_nonneg _) hK0
theorem SmonoUU_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P₁ P₂ : Polynomial ℝ)
    (hP₁ : P₁.eval 0 = 0) (hP₂ : P₂.eval 0 = 0) (r₁ r₂ r₃ : ℕ) (hr₃ : r₃ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |SmonoPair (aStd P₁) (aStd P₂) y r₁ r₂ r₃ - (1 / Real.log y) * I_UU P₁ P₂ r₁ r₂ r₃|
        ≤ C / Real.log y ^ 2 := by
  obtain ⟨A₁, hA₁0, hT₁⟩ := Tsum_std_asymp hM P₁ hP₁ r₁
  obtain ⟨A₂, hA₂0, hT₂⟩ := Tsum_std_asymp hM P₂ hP₂ r₂
  obtain ⟨B₁, hB₁0, hm₁⟩ := abs_mStd_le P₁ r₁
  obtain ⟨B₂, hB₂0, hm₂⟩ := abs_mStd_le P₂ r₂
  set B := max B₁ B₂
  set A := max A₁ A₂
  obtain ⟨C₁, hC₁0, hprod⟩ := sum_T_prod_asymp
    (fun y k => QrPoly P₁ r₁ (Real.log (y / k) / Real.log y))
    (fun y k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y))
    (fun y n => -dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y))
    (fun y n => -dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y))
    r₃ hr₃ B A (le_trans hB₁0 (le_max_left _ _)) (le_trans hA₁0 (le_max_left _ _))
    (fun y hy n hsq hny => (hm₁ y hy n hsq hny).trans (le_max_left _ _))
    (fun y hy n hsq hny => (hm₂ y hy n hsq hny).trans (le_max_right _ _))
    (fun y hy n hsq hny => (hT₁ y (by linarith) n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
    (fun y hy n hsq hny => (hT₂ y (by linarith) n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
  have hΨ : ContDiff ℝ 1 (fun u : ℝ => dFPoly P₁ r₁ u * dFPoly P₂ r₂ u * u ^ r₃) :=
    ((contDiff_dFPoly P₁ r₁).mul (contDiff_dFPoly P₂ r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨C₂, hC₂0, hmain⟩ := sqfree_sum0_asymp _ hΨ
  refine ⟨C₁ + C₂, by positivity, fun y hy => ?_⟩
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  rw [SmonoPair_eq_gcd_sum _ _
    (fun y k => QrPoly P₁ r₁ (Real.log (y / k) / Real.log y))
    (fun y k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) r₁ r₂ r₃
    (fun k hk => aStd_mul_pow P₁ (by linarith) (Finset.mem_Icc.mp hk).1 r₁)
    (fun k hk => aStd_mul_pow P₂ (by linarith) (Finset.mem_Icc.mp hk).1 r₂)]
  have hp := hprod y hy
  have hm := hmain y (by linarith)
  have heq_m : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * ((-dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y))
            * (-dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y))
            * (Real.log (n : ℝ) / Real.log y) ^ r₃)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
            * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
            * (Real.log (n : ℝ) / Real.log y) ^ r₃) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [heq_m] at hp
  have hm_div : |(1 / Real.log y ^ 2) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
            * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
            * (Real.log (n : ℝ) / Real.log y) ^ r₃))
      - (1 / Real.log y) * I_UU P₁ P₂ r₁ r₂ r₃| ≤ C₂ / Real.log y ^ 2 := by
    unfold I_UU
    have e : (1 / Real.log y ^ 2) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
          * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
              * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
              * (Real.log (n : ℝ) / Real.log y) ^ r₃))
        - (1 / Real.log y) * (∫ w in (0 : ℝ)..1, dFPoly P₁ r₁ w * dFPoly P₂ r₂ w * w ^ r₃)
        = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
            * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
                * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
                * (Real.log (n : ℝ) / Real.log y) ^ r₃))
          - Real.log y * ∫ w in (0 : ℝ)..1, dFPoly P₁ r₁ w * dFPoly P₂ r₂ w * w ^ r₃)
          / Real.log y ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos hl2]
    exact div_le_div_of_nonneg_right hm hl2.le
  have htri := abs_add_le
    ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
          * Tsum (fun k => QrPoly P₁ r₁ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
          * Tsum (fun k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n)
      - (1 / Real.log y ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
          * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
              * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
              * (Real.log (n : ℝ) / Real.log y) ^ r₃))
    ((1 / Real.log y ^ 2) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
          * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
              * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
              * (Real.log (n : ℝ) / Real.log y) ^ r₃))
      - (1 / Real.log y) * I_UU P₁ P₂ r₁ r₂ r₃)
  have hsub_eq : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
          * Tsum (fun k => QrPoly P₁ r₁ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
          * Tsum (fun k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n)
      - (1 / Real.log y) * I_UU P₁ P₂ r₁ r₂ r₃
      = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
              * Tsum (fun k => QrPoly P₁ r₁ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
              * Tsum (fun k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n)
          - (1 / Real.log y ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
              * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
                  * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
                  * (Real.log (n : ℝ) / Real.log y) ^ r₃))
        + ((1 / Real.log y ^ 2) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
              * (dFPoly P₁ r₁ (Real.log (n : ℝ) / Real.log y)
                  * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
                  * (Real.log (n : ℝ) / Real.log y) ^ r₃))
          - (1 / Real.log y) * I_UU P₁ P₂ r₁ r₂ r₃) := by ring
  rw [hsub_eq, add_div]
  exact htri.trans (add_le_add hp hm_div)
theorem SmonoMU_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t₁ : MarkTerm) (P₂ : Polynomial ℝ)
    (hP₂ : P₂.eval 0 = 0) (r₁ r₂ r₃ : ℕ) (hr₃ : r₃ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |-(SmonoPair (aMk t₁) (aStd P₂) y r₁ r₂ r₃) - (1 / Real.log y) * I_MU t₁ P₂ r₁ r₂ r₃|
        ≤ C / Real.log y ^ 2 := by
  obtain ⟨A₁, hA₁0, hT₁⟩ := Tsum_mk_asymp hM t₁ r₁
  obtain ⟨A₂, hA₂0, hT₂⟩ := Tsum_std_asymp hM P₂ hP₂ r₂
  obtain ⟨B₁, hB₁0, hm₁⟩ := abs_mMk_le t₁ r₁
  obtain ⟨B₂, hB₂0, hm₂⟩ := abs_mStd_le P₂ r₂
  set B := max B₁ B₂
  set A := max A₁ A₂
  obtain ⟨C₁, hC₁0, hprod⟩ := sum_T_prod_asymp
    (fun y k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k)
    (fun y k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y))
    (fun y n => -kapSum t₁.kh y n * dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
        + Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y))
    (fun y n => -dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y))
    r₃ hr₃ B A (le_trans hB₁0 (le_max_left _ _)) (le_trans hA₁0 (le_max_left _ _))
    (fun y hy n hsq hny => (hm₁ y hy n hsq hny).trans (le_max_left _ _))
    (fun y hy n hsq hny => (hm₂ y hy n hsq hny).trans (le_max_right _ _))
    (fun y hy n hsq hny => (hT₁ y hy n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
    (fun y hy n hsq hny => (hT₂ y (by linarith) n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
  have hΨ0 : ContDiff ℝ 1 (fun u : ℝ => Hmk t₁.q t₁.kh r₁ u * dFPoly P₂ r₂ u * u ^ r₃) :=
    ((contDiff_Hmk t₁.q t₁.kh r₁).mul (contDiff_dFPoly P₂ r₂)).mul (contDiff_id.pow r₃)
  have hΨ1 : ContDiff ℝ 1 (fun u : ℝ => dFPoly t₁.q r₁ u * dFPoly P₂ r₂ u * u ^ r₃) :=
    ((contDiff_dFPoly t₁.q r₁).mul (contDiff_dFPoly P₂ r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨C₂, hC₂0, hmain0⟩ := sqfree_sum0_asymp _ hΨ0
  obtain ⟨C₃, hC₃0, hmain1⟩ := sqfree_sum1_asymp t₁.kh _ hΨ1
  refine ⟨C₁ + C₂ + C₃, by positivity, fun y hy => ?_⟩
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  rw [SmonoPair_eq_gcd_sum _ _
    (fun y k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k)
    (fun y k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) r₁ r₂ r₃
    (fun k hk => aMk_mul_pow t₁ (by linarith) (Finset.mem_Icc.mp hk).1 r₁)
    (fun k hk => aStd_mul_pow P₂ (by linarith) (Finset.mem_Icc.mp hk).1 r₂)]
  have hp := hprod y hy
  have hm0 := hmain0 y (by linarith)
  have hm1 := hmain1 y hy
  set S_tot := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
        * Tsum (fun k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k) ⌊y⌋₊ n
        * Tsum (fun k => QrPoly P₂ r₂ (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n
  set Sm0 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y)
          * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃)
  set Sm1 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
          * dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃) * kapSum t₁.kh y n
  have hneg_m : -(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * ((-kapSum t₁.kh y n * dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
            + Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y))
          * (-dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y))
          * (Real.log (n : ℝ) / Real.log y) ^ r₃)) = Sm0 - Sm1 := by
    simp only [Sm0, Sm1, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  set J0 := ∫ w in (0 : ℝ)..1, Hmk t₁.q t₁.kh r₁ w * dFPoly P₂ r₂ w * w ^ r₃
  set J1 := ∫ v in (0 : ℝ)..1, t₁.kh.eval v
      * ∫ w in (0 : ℝ)..(1 - v), dFPoly t₁.q r₁ (v + w) * dFPoly P₂ r₂ (v + w) * (v + w) ^ r₃
  have hI : I_MU t₁ P₂ r₁ r₂ r₃ = J0 - J1 := rfl
  have hid : -S_tot - (1 / Real.log y) * (J0 - J1)
      = -(S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1)))
        + (Sm0 - Real.log y * J0) / Real.log y ^ 2
        - (Sm1 - Real.log y * J1) / Real.log y ^ 2 := by
    field_simp
    ring
  have hp' : |S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1))| ≤ C₁ / Real.log y ^ 2 := by
    have : -(Sm0 - Sm1) = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * ((-kapSum t₁.kh y n * dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
            + Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y))
          * (-dFPoly P₂ r₂ (Real.log (n : ℝ) / Real.log y))
          * (Real.log (n : ℝ) / Real.log y) ^ r₃) := by linarith [hneg_m]
    rw [this]
    exact hp
  rw [hI, hid]
  have htri : |-(S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1)))
        + (Sm0 - Real.log y * J0) / Real.log y ^ 2
        - (Sm1 - Real.log y * J1) / Real.log y ^ 2|
      ≤ |S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1))|
        + |(Sm0 - Real.log y * J0) / Real.log y ^ 2|
        + |(Sm1 - Real.log y * J1) / Real.log y ^ 2| := by
    have h1 := abs_sub (-(S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1)))
        + (Sm0 - Real.log y * J0) / Real.log y ^ 2)
      ((Sm1 - Real.log y * J1) / Real.log y ^ 2)
    have h2 := abs_add_le (-(S_tot - (1 / Real.log y ^ 2) * (-(Sm0 - Sm1))))
      ((Sm0 - Real.log y * J0) / Real.log y ^ 2)
    rw [abs_neg] at h2
    linarith
  have hd0 : |(Sm0 - Real.log y * J0) / Real.log y ^ 2| ≤ C₂ / Real.log y ^ 2 := by
    rw [abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right hm0 hl2.le
  have hd1 : |(Sm1 - Real.log y * J1) / Real.log y ^ 2| ≤ C₃ / Real.log y ^ 2 := by
    rw [abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right hm1 hl2.le
  calc _ ≤ C₁ / Real.log y ^ 2 + C₂ / Real.log y ^ 2 + C₃ / Real.log y ^ 2 := by linarith
    _ = (C₁ + C₂ + C₃) / Real.log y ^ 2 := by ring
theorem SmonoMM_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t₁ t₂ : MarkTerm)
    (r₁ r₂ r₃ : ℕ) (hr₃ : r₃ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃ - (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃|
        ≤ C / Real.log y ^ 2 := by
  obtain ⟨A₁, hA₁0, hT₁⟩ := Tsum_mk_asymp hM t₁ r₁
  obtain ⟨A₂, hA₂0, hT₂⟩ := Tsum_mk_asymp hM t₂ r₂
  obtain ⟨B₁, hB₁0, hm₁⟩ := abs_mMk_le t₁ r₁
  obtain ⟨B₂, hB₂0, hm₂⟩ := abs_mMk_le t₂ r₂
  set B := max B₁ B₂
  set A := max A₁ A₂
  obtain ⟨C₁, hC₁0, hprod⟩ := sum_T_prod_asymp
    (fun y k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k)
    (fun y k => QrPoly t₂.q r₂ (Real.log (y / k) / Real.log y) * kapSum t₂.kh y k)
    (fun y n => -kapSum t₁.kh y n * dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
        + Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y))
    (fun y n => -kapSum t₂.kh y n * dFPoly t₂.q r₂ (Real.log (n : ℝ) / Real.log y)
        + Hmk t₂.q t₂.kh r₂ (Real.log (n : ℝ) / Real.log y))
    r₃ hr₃ B A (le_trans hB₁0 (le_max_left _ _)) (le_trans hA₁0 (le_max_left _ _))
    (fun y hy n hsq hny => (hm₁ y hy n hsq hny).trans (le_max_left _ _))
    (fun y hy n hsq hny => (hm₂ y hy n hsq hny).trans (le_max_right _ _))
    (fun y hy n hsq hny => (hT₁ y hy n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
    (fun y hy n hsq hny => (hT₂ y hy n hsq hny).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (by positivity) (mobiusF_pos (by norm_num) n).le))
        (errFac_nonneg (by linarith) n)))
  have hΨa : ContDiff ℝ 1 (fun u : ℝ => Hmk t₁.q t₁.kh r₁ u * Hmk t₂.q t₂.kh r₂ u * u ^ r₃) :=
    ((contDiff_Hmk t₁.q t₁.kh r₁).mul (contDiff_Hmk t₂.q t₂.kh r₂)).mul (contDiff_id.pow r₃)
  have hΨb : ContDiff ℝ 1 (fun u : ℝ => dFPoly t₁.q r₁ u * Hmk t₂.q t₂.kh r₂ u * u ^ r₃) :=
    ((contDiff_dFPoly t₁.q r₁).mul (contDiff_Hmk t₂.q t₂.kh r₂)).mul (contDiff_id.pow r₃)
  have hΨc : ContDiff ℝ 1 (fun u : ℝ => Hmk t₁.q t₁.kh r₁ u * dFPoly t₂.q r₂ u * u ^ r₃) :=
    ((contDiff_Hmk t₁.q t₁.kh r₁).mul (contDiff_dFPoly t₂.q r₂)).mul (contDiff_id.pow r₃)
  have hΨd : ContDiff ℝ 1 (fun u : ℝ => dFPoly t₁.q r₁ u * dFPoly t₂.q r₂ u * u ^ r₃) :=
    ((contDiff_dFPoly t₁.q r₁).mul (contDiff_dFPoly t₂.q r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨Ca, hCa0, hma⟩ := sqfree_sum0_asymp _ hΨa
  obtain ⟨Cb, hCb0, hmb⟩ := sqfree_sum1_asymp t₁.kh _ hΨb
  obtain ⟨Cc, hCc0, hmc⟩ := sqfree_sum1_asymp t₂.kh _ hΨc
  obtain ⟨Cd, hCd0, hmd⟩ := sqfree_sum2_asymp t₁.kh t₂.kh _ hΨd
  refine ⟨C₁ + Ca + Cb + Cc + Cd, by positivity, fun y hy => ?_⟩
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  rw [SmonoPair_eq_gcd_sum _ _
    (fun y k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k)
    (fun y k => QrPoly t₂.q r₂ (Real.log (y / k) / Real.log y) * kapSum t₂.kh y k) r₁ r₂ r₃
    (fun k hk => aMk_mul_pow t₁ (by linarith) (Finset.mem_Icc.mp hk).1 r₁)
    (fun k hk => aMk_mul_pow t₂ (by linarith) (Finset.mem_Icc.mp hk).1 r₂)]
  have hp := hprod y hy
  have ha := hma y (by linarith)
  have hb := hmb y hy
  have hc := hmc y hy
  have hd := hmd y hy
  set S_tot := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log (d : ℝ) / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
        * Tsum (fun k => QrPoly t₁.q r₁ (Real.log (y / k) / Real.log y) * kapSum t₁.kh y k) ⌊y⌋₊ n
        * Tsum (fun k => QrPoly t₂.q r₂ (Real.log (y / k) / Real.log y) * kapSum t₂.kh y k) ⌊y⌋₊ n
  set Sma := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y)
          * Hmk t₂.q t₂.kh r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃)
  set Smb := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
          * Hmk t₂.q t₂.kh r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃) * kapSum t₁.kh y n
  set Smc := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y)
          * dFPoly t₂.q r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃) * kapSum t₂.kh y n
  set Smd := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
      * (dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
          * dFPoly t₂.q r₂ (Real.log (n : ℝ) / Real.log y)
          * (Real.log (n : ℝ) / Real.log y) ^ r₃) * kapSum t₁.kh y n * kapSum t₂.kh y n
  have hsplit_m : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2 / φ n)
        * ((-kapSum t₁.kh y n * dFPoly t₁.q r₁ (Real.log (n : ℝ) / Real.log y)
              + Hmk t₁.q t₁.kh r₁ (Real.log (n : ℝ) / Real.log y))
          * (-kapSum t₂.kh y n * dFPoly t₂.q r₂ (Real.log (n : ℝ) / Real.log y)
              + Hmk t₂.q t₂.kh r₂ (Real.log (n : ℝ) / Real.log y))
          * (Real.log (n : ℝ) / Real.log y) ^ r₃)
      = Sma - Smb - Smc + Smd := by
    simp only [Sma, Smb, Smc, Smd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit_m] at hp
  set Ja := ∫ w in (0 : ℝ)..1, Hmk t₁.q t₁.kh r₁ w * Hmk t₂.q t₂.kh r₂ w * w ^ r₃
  set Jb := ∫ v in (0 : ℝ)..1, t₁.kh.eval v
      * ∫ w in (0 : ℝ)..(1 - v), dFPoly t₁.q r₁ (v + w) * Hmk t₂.q t₂.kh r₂ (v + w) * (v + w) ^ r₃
  set Jc := ∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
      * ∫ w in (0 : ℝ)..(1 - w'), Hmk t₁.q t₁.kh r₁ (w' + w) * dFPoly t₂.q r₂ (w' + w) * (w' + w) ^ r₃
  set Jd := (∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), dFPoly t₁.q r₁ (v + w) * dFPoly t₂.q r₂ (v + w) * (v + w) ^ r₃)
      + (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'),
              dFPoly t₁.q r₁ (v + w' + w) * dFPoly t₂.q r₂ (v + w' + w) * (v + w' + w) ^ r₃)
  have hI : I_MM t₁ t₂ r₁ r₂ r₃ = Ja - Jb - Jc + Jd := by unfold I_MM; ring
  have hid : S_tot - (1 / Real.log y) * (Ja - Jb - Jc + Jd)
      = (S_tot - (1 / Real.log y ^ 2) * (Sma - Smb - Smc + Smd))
        + ((Sma - Real.log y * Ja) / Real.log y ^ 2
          - (Smb - Real.log y * Jb) / Real.log y ^ 2)
        + (-(Smc - Real.log y * Jc) / Real.log y ^ 2
          + (Smd - Real.log y * Jd) / Real.log y ^ 2) := by
    field_simp
    ring
  rw [hI, hid]
  have h1 := abs_add_three
    (S_tot - (1 / Real.log y ^ 2) * (Sma - Smb - Smc + Smd))
    ((Sma - Real.log y * Ja) / Real.log y ^ 2 - (Smb - Real.log y * Jb) / Real.log y ^ 2)
    (-(Smc - Real.log y * Jc) / Real.log y ^ 2 + (Smd - Real.log y * Jd) / Real.log y ^ 2)
  have h2 := abs_sub ((Sma - Real.log y * Ja) / Real.log y ^ 2) ((Smb - Real.log y * Jb) / Real.log y ^ 2)
  have h3 := abs_add_le (-(Smc - Real.log y * Jc) / Real.log y ^ 2) ((Smd - Real.log y * Jd) / Real.log y ^ 2)
  have hda : |(Sma - Real.log y * Ja) / Real.log y ^ 2| ≤ Ca / Real.log y ^ 2 := by
    rw [abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right ha hl2.le
  have hdb : |(Smb - Real.log y * Jb) / Real.log y ^ 2| ≤ Cb / Real.log y ^ 2 := by
    rw [abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right hb hl2.le
  have hdc : |-(Smc - Real.log y * Jc) / Real.log y ^ 2| ≤ Cc / Real.log y ^ 2 := by
    rw [neg_div, abs_neg, abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right hc hl2.le
  have hdd : |(Smd - Real.log y * Jd) / Real.log y ^ 2| ≤ Cd / Real.log y ^ 2 := by
    rw [abs_div, abs_of_pos hl2]; exact div_le_div_of_nonneg_right hd hl2.le
  calc _ ≤ C₁ / Real.log y ^ 2 + Ca / Real.log y ^ 2 + Cb / Real.log y ^ 2
          + Cc / Real.log y ^ 2 + Cd / Real.log y ^ 2 := by linarith
    _ = (C₁ + Ca + Cb + Cc + Cd) / Real.log y ^ 2 := by ring
theorem list_sum_finset_sum2 {α : Type*} (s₁ s₂ : Finset ℕ) (l : List α) (F : α → ℕ → ℕ → ℝ) :
    ∑ k₁ ∈ s₁, ∑ k₂ ∈ s₂, (l.map fun a => F a k₁ k₂).sum
      = (l.map fun a => ∑ k₁ ∈ s₁, ∑ k₂ ∈ s₂, F a k₁ k₂).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
theorem list_sum_neg {α : Type*} (l : List α) (f : α → ℝ) :
    -(l.map f).sum = (l.map fun a => -(f a)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]
theorem Smono_marked_expand (g : MarkedTap) (θ T : ℝ) (r₁ r₂ r₃ : ℕ) :
    MK.BHB.M2.Smono g θ T r₁ r₂ r₃
      = SmonoPair (aStd g.f) (aStd g.f) (BHB.ymol θ T) r₁ r₂ r₃
        + (g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) (BHB.ymol θ T) r₁ r₂ r₃)).sum
        + (g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) (BHB.ymol θ T) r₂ r₁ r₃)).sum
        + (g.marks.map fun t₁ =>
            (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) (BHB.ymol θ T) r₁ r₂ r₃).sum).sum := by
  set y := BHB.ymol θ T
  have hpt : ∀ k₁ k₂ : ℕ,
      let W := (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
        * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃
      bMarked g y k₁ * bMarked g y k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃
        = W * aStd g.f y k₁ * aStd g.f y k₂
          + (g.marks.map fun t₁ => -(W * aMk t₁ y k₁ * aStd g.f y k₂)).sum
          + (g.marks.map fun t₂ => -(W * aStd g.f y k₁ * aMk t₂ y k₂)).sum
          + (g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => W * aMk t₁ y k₁ * aMk t₂ y k₂).sum).sum := by
    intro k₁ k₂ W
    have hb1 : bMarked g y k₁ = (μ k₁ : ℝ) * (aStd g.f y k₁ - (g.marks.map fun t => aMk t y k₁).sum) := rfl
    have hb2 : bMarked g y k₂ = (μ k₂ : ℝ) * (aStd g.f y k₂ - (g.marks.map fun t => aMk t y k₂).sum) := rfl
    set S₁ := (g.marks.map fun t => aMk t y k₁).sum with hS₁_def
    set S₂ := (g.marks.map fun t => aMk t y k₂).sum with hS₂_def
    have h1 : bMarked g y k₁ * bMarked g y k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃
        = W * aStd g.f y k₁ * aStd g.f y k₂ - W * S₁ * aStd g.f y k₂
          - W * aStd g.f y k₁ * S₂ + W * S₁ * S₂ := by
      rw [hb1, hb2]; simp only [W]; ring
    have h2 : -(W * S₁ * aStd g.f y k₂) = (g.marks.map fun t₁ => -(W * aMk t₁ y k₁ * aStd g.f y k₂)).sum := by
      rw [show -(W * S₁ * aStd g.f y k₂) = -(S₁ * (W * aStd g.f y k₂)) by ring, hS₁_def,
        ← list_sum_map_mul_const, list_sum_neg]
      congr 1; apply List.map_congr_left; intro t₁ _; ring
    have h3 : -(W * aStd g.f y k₁ * S₂) = (g.marks.map fun t₂ => -(W * aStd g.f y k₁ * aMk t₂ y k₂)).sum := by
      rw [show -(W * aStd g.f y k₁ * S₂) = -((W * aStd g.f y k₁) * S₂) by ring, hS₂_def,
        ← list_sum_map_const_mul, list_sum_neg]
    have h4 : W * S₁ * S₂
        = (g.marks.map fun t₁ => (g.marks.map fun t₂ => W * aMk t₁ y k₁ * aMk t₂ y k₂).sum).sum := by
      rw [show W * S₁ * S₂ = S₁ * (W * S₂) by ring, hS₁_def, ← list_sum_map_mul_const]
      congr 1; apply List.map_congr_left; intro t₁ _
      rw [show aMk t₁ y k₁ * (W * S₂) = (W * aMk t₁ y k₁) * S₂ by ring, hS₂_def,
        ← list_sum_map_const_mul]
    rw [h1]
    linarith
  have hSmono_def : MK.BHB.M2.Smono g θ T r₁ r₂ r₃
      = ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
          bMarked g y k₁ * bMarked g y k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
            * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
            * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃ := rfl
  rw [hSmono_def]
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib]
  have hUU : (∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        ((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aStd g.f y k₁ * aStd g.f y k₂)
      = SmonoPair (aStd g.f) (aStd g.f) y r₁ r₂ r₃ := by
    unfold SmonoPair
    exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  have hMU : (∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        (g.marks.map fun t₁ => -(((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aMk t₁ y k₁ * aStd g.f y k₂)).sum)
      = (g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃)).sum := by
    rw [list_sum_finset_sum2 (F := fun t₁ k₁ k₂ =>
      -(((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aMk t₁ y k₁ * aStd g.f y k₂))]
    congr 1; apply List.map_congr_left; intro t₁ _
    unfold SmonoPair
    simp only [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  have hUM : (∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        (g.marks.map fun t₂ => -(((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aStd g.f y k₁ * aMk t₂ y k₂)).sum)
      = (g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃)).sum := by
    rw [list_sum_finset_sum2 (F := fun t₂ k₁ k₂ =>
      -(((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aStd g.f y k₁ * aMk t₂ y k₂))]
    congr 1; apply List.map_congr_left; intro t₂ _
    rw [← SmonoPair_swap (aStd g.f) (aMk t₂) y r₁ r₂ r₃]
    unfold SmonoPair
    simp only [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  have hMM : (∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        (g.marks.map fun t₁ => (g.marks.map fun t₂ =>
          ((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
            * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
            * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aMk t₁ y k₁ * aMk t₂ y k₂).sum).sum)
      = (g.marks.map fun t₁ =>
          (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃).sum).sum := by
    rw [list_sum_finset_sum2 (F := fun t₁ k₁ k₂ =>
      (g.marks.map fun t₂ =>
        ((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
          * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aMk t₁ y k₁ * aMk t₂ y k₂).sum)]
    congr 1; apply List.map_congr_left; intro t₁ _
    rw [list_sum_finset_sum2 (F := fun t₂ k₁ k₂ =>
      ((μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * (Real.log (k₁ : ℝ) / Real.log y) ^ r₁ * (Real.log (k₂ : ℝ) / Real.log y) ^ r₂
        * (Real.log (Nat.gcd k₁ k₂ : ℝ) / Real.log y) ^ r₃) * aMk t₁ y k₁ * aMk t₂ y k₂)]
    congr 1; apply List.map_congr_left; intro t₂ _
    unfold SmonoPair
    exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hUU, hMU, hUM, hMM]
theorem list_asymp_sum {α : Type*} (l : List α) (F G : α → ℝ → ℝ)
    (h : ∀ a ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y → |F a y - G a y| ≤ C / Real.log y ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      |(l.map fun a => F a y).sum - (l.map fun a => G a y).sum| ≤ C / Real.log y ^ 2 := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun y _ => by simp⟩
  | cons a as ih =>
    obtain ⟨C₁, hC₁0, h1⟩ := h a (by simp)
    obtain ⟨C₂, hC₂0, h2⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨C₁ + C₂, by positivity, fun y hy => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    have e : F a y + (as.map fun b => F b y).sum - (G a y + (as.map fun b => G b y).sum)
        = (F a y - G a y) + ((as.map fun b => F b y).sum - (as.map fun b => G b y).sum) := by ring
    rw [e, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h1 y hy) (h2 y hy))
theorem SmonoMarked_asymp_fixed (g : MarkedTap) {C₀ : ℝ} (hM : MobiusHyp C₀)
    (r₁ r₂ r₃ : ℕ) (hr₃ : r₃ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ T : ℝ, 3 ≤ BHB.ymol θ T →
      |MK.BHB.M2.Smono g θ T r₁ r₂ r₃ - (1 / Real.log (BHB.ymol θ T)) * I_marked g r₁ r₂ r₃|
        ≤ C / Real.log (BHB.ymol θ T) ^ 2 := by
  obtain ⟨C_UU, hCUU0, hUU⟩ := SmonoUU_asymp hM g.f g.f g.f_zero g.f_zero r₁ r₂ r₃ hr₃
  obtain ⟨C_MU, hCMU0, hMU⟩ := list_asymp_sum g.marks
    (fun t₁ y => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃))
    (fun t₁ y => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃)
    (fun t₁ _ => SmonoMU_asymp hM t₁ g.f g.f_zero r₁ r₂ r₃ hr₃)
  obtain ⟨C_UM, hCUM0, hUM⟩ := list_asymp_sum g.marks
    (fun t₂ y => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃))
    (fun t₂ y => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃)
    (fun t₂ _ => SmonoMU_asymp hM t₂ g.f g.f_zero r₂ r₁ r₃ hr₃)
  obtain ⟨C_MM, hCMM0, hMM⟩ := list_asymp_sum g.marks
    (fun t₁ y => (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃).sum)
    (fun t₁ y => (g.marks.map fun t₂ => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃).sum)
    (fun t₁ _ => list_asymp_sum g.marks
      (fun t₂ y => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃)
      (fun t₂ y => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃)
      (fun t₂ _ => SmonoMM_asymp hM t₁ t₂ r₁ r₂ r₃ hr₃))
  refine ⟨C_UU + C_MU + C_UM + C_MM, by positivity, fun θ T hy3 => ?_⟩
  rw [Smono_marked_expand]
  set y := BHB.ymol θ T
  have hI_scale : (1 / Real.log y) * I_marked g r₁ r₂ r₃
      = (1 / Real.log y) * I_UU g.f g.f r₁ r₂ r₃
        + (g.marks.map fun t₁ => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃).sum
        + (g.marks.map fun t₂ => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃).sum
        + (g.marks.map fun t₁ =>
            (g.marks.map fun t₂ => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃).sum).sum := by
    unfold I_marked
    simp only [mul_add, list_sum_map_const_mul]
  rw [hI_scale]
  have hid : (SmonoPair (aStd g.f) (aStd g.f) y r₁ r₂ r₃
          + (g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃)).sum
          + (g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃)).sum
          + (g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃).sum).sum)
        - ((1 / Real.log y) * I_UU g.f g.f r₁ r₂ r₃
          + (g.marks.map fun t₁ => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃).sum
          + (g.marks.map fun t₂ => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃).sum
          + (g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃).sum).sum)
      = (SmonoPair (aStd g.f) (aStd g.f) y r₁ r₂ r₃ - (1 / Real.log y) * I_UU g.f g.f r₁ r₂ r₃)
        + ((g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃)).sum
            - (g.marks.map fun t₁ => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃).sum)
        + ((g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃)).sum
            - (g.marks.map fun t₂ => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃).sum)
        + ((g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃).sum).sum
            - (g.marks.map fun t₁ =>
              (g.marks.map fun t₂ => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃).sum).sum) := by ring
  rw [hid]
  have h1 := abs_add_le
    ((SmonoPair (aStd g.f) (aStd g.f) y r₁ r₂ r₃ - (1 / Real.log y) * I_UU g.f g.f r₁ r₂ r₃)
      + ((g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃)).sum
          - (g.marks.map fun t₁ => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃).sum)
      + ((g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃)).sum
          - (g.marks.map fun t₂ => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃).sum))
    ((g.marks.map fun t₁ =>
          (g.marks.map fun t₂ => SmonoPair (aMk t₁) (aMk t₂) y r₁ r₂ r₃).sum).sum
      - (g.marks.map fun t₁ =>
          (g.marks.map fun t₂ => (1 / Real.log y) * I_MM t₁ t₂ r₁ r₂ r₃).sum).sum)
  have h2 := abs_add_three
    (SmonoPair (aStd g.f) (aStd g.f) y r₁ r₂ r₃ - (1 / Real.log y) * I_UU g.f g.f r₁ r₂ r₃)
    ((g.marks.map fun t₁ => -(SmonoPair (aMk t₁) (aStd g.f) y r₁ r₂ r₃)).sum
        - (g.marks.map fun t₁ => (1 / Real.log y) * I_MU t₁ g.f r₁ r₂ r₃).sum)
    ((g.marks.map fun t₂ => -(SmonoPair (aMk t₂) (aStd g.f) y r₂ r₁ r₃)).sum
        - (g.marks.map fun t₂ => (1 / Real.log y) * I_MU t₂ g.f r₂ r₁ r₃).sum)
  have a1 := hUU y hy3
  have a2 := hMU y hy3
  have a3 := hUM y hy3
  have a4 := hMM y hy3
  have e : (C_UU + C_MU + C_UM + C_MM) / Real.log y ^ 2
      = C_UU / Real.log y ^ 2 + C_MU / Real.log y ^ 2
        + C_UM / Real.log y ^ 2 + C_MM / Real.log y ^ 2 := by ring
  linarith
end T2D
theorem SmonoMarked_asymp (g : MarkedTap) {C₀ : ℝ} (hM : BHB.MT.MobiusHyp C₀)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |MK.BHB.M2.Smono g θ T r₁ r₂ r₃
          - (1 / Real.log (BHB.ymol θ T)) * I_marked g r₁ r₂ r₃|
        ≤ C / Real.log (BHB.ymol θ T) ^ 2 := by
  classical
  set S : Finset (ℕ × ℕ × ℕ) := Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4
  have hex : ∀ p ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 3 ≤ BHB.ymol θ T →
      |MK.BHB.M2.Smono g θ T p.1 p.2.1 p.2.2
          - (1 / Real.log (BHB.ymol θ T)) * I_marked g p.1 p.2.1 p.2.2|
        ≤ C / Real.log (BHB.ymol θ T) ^ 2 := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨C, hC0, hC⟩ := T2D.SmonoMarked_asymp_fixed g hM p.1 p.2.1 p.2.2 (by omega)
    exact ⟨C, hC0, fun T hy3 => hC θ T hy3⟩
  have hfin : ∀ s : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 3 ≤ BHB.ymol θ T →
        |MK.BHB.M2.Smono g θ T p.1 p.2.1 p.2.2
            - (1 / Real.log (BHB.ymol θ T)) * I_marked g p.1 p.2.1 p.2.2|
          ≤ C / Real.log (BHB.ymol θ T) ^ 2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ s, ∀ T : ℝ, 3 ≤ BHB.ymol θ T →
        |MK.BHB.M2.Smono g θ T p.1 p.2.1 p.2.2
            - (1 / Real.log (BHB.ymol θ T)) * I_marked g p.1 p.2.1 p.2.2|
          ≤ C / Real.log (BHB.ymol θ T) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨C₁, hC₁0, h1⟩ := hs a (Finset.mem_insert_self a s)
      obtain ⟨C₂, hC₂0, h2⟩ := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun p hp T hy3 => ?_⟩
      have hl2 : 0 ≤ Real.log (BHB.ymol θ T) ^ 2 := sq_nonneg _
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact (h1 T hy3).trans (div_le_div_of_nonneg_right (le_max_left _ _) hl2)
      · exact (h2 p hp' T hy3).trans (div_le_div_of_nonneg_right (le_max_right _ _) hl2)
  obtain ⟨C, hC0, hC⟩ := hfin S hex
  refine ⟨C, max 3 ((3 : ℝ) ^ (1 / θ)), hC0, fun T hT r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hy3 : 3 ≤ BHB.ymol θ T := by
    unfold BHB.ymol
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
      _ ≤ T ^ θ := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hT) hθ.le
  have hmem : (r₁, r₂, r₃) ∈ S := by
    simp only [S, Finset.mem_product, Finset.mem_range]; omega
  exact hC (r₁, r₂, r₃) hmem T hy3
end Distinct67.MarkedGram
end
end Src_MarkedMainT2Diag
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
