/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Gram
import Submission.Marked.Delta
set_option maxHeartbeats 4000000
section Src_SoundMarkedGram

open MeasureTheory Filter Topology Polynomial
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedGram
open Distinct67.MarkedMixed
private theorem fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]
private theorem choose_eq_natChoose (n k : ℕ) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [choose, Nat.choose_succ_succ, ih]
private theorem sumRange_cast (n : ℕ) (f : ℕ → ℚ) :
    ((sumRange n f : ℚ) : ℝ) = ∑ k ∈ Finset.range n, ((f k : ℚ) : ℝ) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, Finset.sum_range_succ, ih]
private theorem qpow_cast (q : ℚ) (n : ℕ) :
    ((qpow q n : ℚ) : ℝ) = (q : ℝ) ^ n := by
  induction n with
  | zero => simp [qpow]
  | succ n ih => simp [qpow, pow_succ', ih]
private theorem qdivNat_cast (a b : ℕ) :
    ((qdivNat a b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  simp [qdivNat]
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) = ((beta01_q a b : ℚ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, beta01_q, qdivNat_cast, fact_eq_factorial, Nat.add_zero,
      Nat.factorial_zero, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    have ha : ((a.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha, ha1]
  | succ b ih =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (a + 1) / ((a : ℝ) + 1) * (1 - x) ^ (b + 1))
          (x ^ a * (1 - x) ^ (b + 1)
            - (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b)) x := by
      intro x _
      have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => x ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
        have h := ((hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1))
        refine h.congr_deriv ?_
        push_cast; field_simp [ha1]
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
          (-(((b : ℝ) + 1) * (1 - x) ^ b)) x := by
        have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) x := (hasDerivAt_id' x).const_sub 1
        have hp := (hasDerivAt_pow (b + 1) (1 - x)).comp x hsub
        refine hp.congr_deriv ?_
        push_cast; ring
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hcont : Continuous (fun x : ℝ => x ^ a * (1 - x) ^ (b + 1)
        - (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b)) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero, zero_pow (Nat.succ_ne_zero a),
      zero_div, zero_mul, sub_zero] at hftc
    have c1 : Continuous (fun x : ℝ => x ^ a * (1 - x) ^ (b + 1)) := by fun_prop
    have c2 : Continuous (fun x : ℝ => (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b)) := by fun_prop
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, ih (a + 1)] at hftc
    have hstep : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1))
        = (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ((beta01_q (a + 1) b : ℚ) : ℝ) := by linarith
    rw [hstep]
    simp only [beta01_q, qdivNat_cast, fact_eq_factorial]
    have heq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1, hden]
theorem integral_pow_mul_sub_pow (a b : ℕ) (c : ℝ) :
    (∫ x in (0 : ℝ)..c, x ^ a * (c - x) ^ b) = ((beta01_q a b : ℚ) : ℝ) * c ^ (a + b + 1) := by
  by_cases hc : c = 0
  · subst hc; simp [zero_pow (by omega : a + b + 1 ≠ 0)]
  · have h := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => x ^ a * (c - x) ^ b) (a := (0 : ℝ)) (b := 1) hc
    rw [mul_zero, mul_one, smul_eq_mul] at h
    have hin : (∫ u in (0 : ℝ)..1, (c * u) ^ a * (c - c * u) ^ b)
        = c ^ (a + b) * ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_pow, show c - c * u = c * (1 - u) by ring, mul_pow, pow_add]; ring
    rw [hin, integral_pow_mul_one_sub_pow] at h
    have h1 : c * (c ^ (a + b) * ((beta01_q a b : ℚ) : ℝ))
        = ∫ x in (0 : ℝ)..c, x ^ a * (c - x) ^ b := by
      calc c * (c ^ (a + b) * ((beta01_q a b : ℚ) : ℝ))
          = c * (c⁻¹ * ∫ x in (0 : ℝ)..c, x ^ a * (c - x) ^ b) := by rw [h]
        _ = (c * c⁻¹) * ∫ x in (0 : ℝ)..c, x ^ a * (c - x) ^ b := by ring
        _ = ∫ x in (0 : ℝ)..c, x ^ a * (c - x) ^ b := by rw [mul_inv_cancel₀ hc, one_mul]
    rw [← h1, pow_succ']; ring
def I_mono (p q : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max s₁ s₂), (1 - s₁ - u) ^ p * (1 - s₂ - u) ^ q
theorem I_mono_comm (p q : ℕ) (s₁ s₂ : ℝ) : I_mono p q s₁ s₂ = I_mono q p s₂ s₁ := by
  unfold I_mono
  rw [max_comm]
  exact intervalIntegral.integral_congr fun u _ => mul_comm _ _
theorem I_mono_diag (p q : ℕ) (s : ℝ) :
    I_mono p q s s = (1 - s) ^ (p + q + 1) / ((p + q + 1 : ℕ) : ℝ) := by
  unfold I_mono
  rw [max_self]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun t : ℝ => t ^ (p + q)) (a := (0 : ℝ)) (b := 1 - s) (1 - s)
  rw [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at hsub
  have heq : (∫ u in (0 : ℝ)..(1 - s), (1 - s - u) ^ p * (1 - s - u) ^ q)
      = ∫ u in (0 : ℝ)..(1 - s), (1 - s - u) ^ (p + q) :=
    intervalIntegral.integral_congr fun u _ => (pow_add _ p q).symm
  rw [heq, hsub]; push_cast; rfl
theorem I_mono_zero (p q : ℕ) :
    I_mono p q 0 0 = 1 / ((p + q + 1 : ℕ) : ℝ) := by
  rw [I_mono_diag, sub_zero, one_pow]
theorem I_mono_of_ge (p q : ℕ) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    I_mono p q s₁ s₂ =
      ∑ m ∈ Finset.range (q + 1),
        (q.choose m : ℝ) * (s₁ - s₂) ^ (q - m) * (1 - s₁) ^ (p + m + 1) / ((p + m + 1 : ℕ) : ℝ) := by
  unfold I_mono
  rw [max_eq_left h]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun t : ℝ => t ^ p * (t + (s₁ - s₂)) ^ q) (a := (0 : ℝ)) (b := 1 - s₁) (1 - s₁)
  rw [sub_self, sub_zero] at hcomp
  have hrew : (∫ u in (0 : ℝ)..(1 - s₁), (1 - s₁ - u) ^ p * (1 - s₂ - u) ^ q)
      = ∫ t in (0 : ℝ)..(1 - s₁), t ^ p * (t + (s₁ - s₂)) ^ q := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 2; ring
  rw [hrew]
  have hexp : (∫ t in (0 : ℝ)..(1 - s₁), t ^ p * (t + (s₁ - s₂)) ^ q)
      = ∫ t in (0 : ℝ)..(1 - s₁), ∑ m ∈ Finset.range (q + 1),
          ((q.choose m : ℝ) * (s₁ - s₂) ^ (q - m)) * t ^ (p + m) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add]; ring
  rw [hexp, intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; ring
private theorem sep_triangle_swap_upper {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ v in (0 : ℝ)..1, ∫ w in v..1, f v * g w)
      = ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..w, f v * g w := by
  set F : ℝ → ℝ := fun s => ∫ v in (0 : ℝ)..s, f v
  set G : ℝ → ℝ := fun s => ∫ w in s..1, g w
  have hF : ∀ s, HasDerivAt F (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      (hf.stronglyMeasurableAtFilter volume (nhds s)) hf.continuousAt
  have hG : ∀ s, HasDerivAt G (-g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable s 1)
      (hg.stronglyMeasurableAtFilter volume (nhds s)) hg.continuousAt
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  set φ : ℝ → ℝ := fun s =>
    (∫ v in (0 : ℝ)..s, f v * G v) - (∫ w in (0 : ℝ)..s, g w * F w) - F s * G s
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s => by
    have d1 : HasDerivAt (fun s => ∫ v in (0 : ℝ)..s, f v * G v) (f s * G s) s :=
      intervalIntegral.integral_hasDerivAt_right ((hf.mul hGcont).intervalIntegrable 0 s)
        ((hf.mul hGcont).stronglyMeasurableAtFilter volume (nhds s)) (hf.mul hGcont).continuousAt
    have d2 : HasDerivAt (fun s => ∫ w in (0 : ℝ)..s, g w * F w) (g s * F s) s :=
      intervalIntegral.integral_hasDerivAt_right ((hg.mul hFcont).intervalIntegrable 0 s)
        ((hg.mul hFcont).stronglyMeasurableAtFilter volume (nhds s)) (hg.mul hFcont).continuousAt
    have d3 := (hF s).mul (hG s)
    exact ((d1.sub d2).sub d3).congr_deriv (by ring)
  have hconst : φ 1 = φ 0 := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
    (fun s => (hφ s).deriv) 1 0
  have h0 : φ 0 = 0 := by simp [φ, F]
  have h1 : φ 1 = (∫ v in (0 : ℝ)..1, f v * G v) - ∫ w in (0 : ℝ)..1, g w * F w := by
    simp [φ, G]
  have heq : (∫ v in (0 : ℝ)..1, f v * G v) = ∫ w in (0 : ℝ)..1, g w * F w := by linarith
  have hL : (∫ v in (0 : ℝ)..1, ∫ w in v..1, f v * g w) = ∫ v in (0 : ℝ)..1, f v * G v :=
    intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_const_mul _ _
  have hR : (∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..w, f v * g w) = ∫ w in (0 : ℝ)..1, g w * F w :=
    intervalIntegral.integral_congr fun w _ => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => mul_comm _ _
  rw [hL, hR, heq]
private theorem sep_simplex_swap {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), f v * g w)
      = ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - w), f v * g w := by
  set F : ℝ → ℝ := fun s => ∫ v in (0 : ℝ)..s, f v
  set G : ℝ → ℝ := fun s => ∫ w in (0 : ℝ)..(1 - s), g w
  have hF : ∀ s, HasDerivAt F (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      (hf.stronglyMeasurableAtFilter volume (nhds s)) hf.continuousAt
  have hG : ∀ s, HasDerivAt G (-g (1 - s)) s := fun s => by
    have h1 : HasDerivAt (fun t => ∫ w in (0 : ℝ)..t, g w) (g (1 - s)) (1 - s) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (1 - s))
        (hg.stronglyMeasurableAtFilter volume (nhds (1 - s))) hg.continuousAt
    have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) s := (hasDerivAt_id' s).const_sub 1
    exact (h1.comp s hsub).congr_deriv (by ring)
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
  set H : ℝ → ℝ := fun s => ∫ w in (1 - s)..1, g w * F (1 - w)
  have hH : ∀ s, HasDerivAt H (g (1 - s) * F s) s := fun s => by
    have hcg : Continuous (fun w : ℝ => g w * F (1 - w)) :=
      hg.mul (hFcont.comp (continuous_const.sub continuous_id))
    have h1 : HasDerivAt (fun t => ∫ w in t..1, g w * F (1 - w)) (-(g (1 - s) * F (1 - (1 - s)))) (1 - s) :=
      intervalIntegral.integral_hasDerivAt_left (hcg.intervalIntegrable (1 - s) 1)
        (hcg.stronglyMeasurableAtFilter volume (nhds (1 - s))) hcg.continuousAt
    have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) s := (hasDerivAt_id' s).const_sub 1
    exact (h1.comp s hsub).congr_deriv (by rw [sub_sub_cancel]; ring)
  set φ : ℝ → ℝ := fun s => (∫ v in (0 : ℝ)..s, f v * G v) - H s - F s * G s
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s => by
    have d1 : HasDerivAt (fun s => ∫ v in (0 : ℝ)..s, f v * G v) (f s * G s) s :=
      intervalIntegral.integral_hasDerivAt_right ((hf.mul hGcont).intervalIntegrable 0 s)
        ((hf.mul hGcont).stronglyMeasurableAtFilter volume (nhds s)) (hf.mul hGcont).continuousAt
    have d3 := (hF s).mul (hG s)
    exact ((d1.sub (hH s)).sub d3).congr_deriv (by ring)
  have hconst : φ 1 = φ 0 := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
    (fun s => (hφ s).deriv) 1 0
  have h0 : φ 0 = 0 := by simp [φ, F, H]
  have h1 : φ 1 = (∫ v in (0 : ℝ)..1, f v * G v) - ∫ w in (0 : ℝ)..1, g w * F (1 - w) := by
    simp [φ, G, H]
  have heq : (∫ v in (0 : ℝ)..1, f v * G v) = ∫ w in (0 : ℝ)..1, g w * F (1 - w) := by linarith
  have hL : (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), f v * g w) = ∫ v in (0 : ℝ)..1, f v * G v :=
    intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_const_mul _ _
  have hR : (∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - w), f v * g w) = ∫ w in (0 : ℝ)..1, g w * F (1 - w) :=
    intervalIntegral.integral_congr fun w _ => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => mul_comm _ _
  rw [hL, hR, heq]
theorem int_B_diag (a p q : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ a * I_mono p q v v) = ((B_diag a p q 1 : ℚ) : ℝ) := by
  have heq : (∫ v in (0 : ℝ)..1, v ^ a * I_mono p q v v)
      = (1 / ((p + q + 1 : ℕ) : ℝ)) * ∫ v in (0 : ℝ)..1, v ^ a * (1 - v) ^ (p + q + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [I_mono_diag]; ring
  rw [heq, integral_pow_mul_one_sub_pow]
  simp only [B_diag, beta01_q, Rat.cast_mul, qdivNat_cast, qpow_cast, Rat.cast_one, one_pow, mul_one,
    fact_eq_factorial]
  have he1 : a + (p + q + 1) + 1 = a + p + q + 2 := by omega
  rw [he1, Nat.factorial_succ (p + q)]
  push_cast
  have hpq : ((p + q : ℝ) + 1) ≠ 0 := by positivity
  have hden : (((a + p + q + 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpq, hden]
theorem int_B_left (a p q : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ a * I_mono p q v 0) = ((B_left a p q 1 : ℚ) : ℝ) := by
  have heq : (∫ v in (0 : ℝ)..1, v ^ a * I_mono p q v 0)
      = ∫ v in (0 : ℝ)..1, ∑ m ∈ Finset.range (q + 1),
          ((q.choose m : ℝ) / ((p + m + 1 : ℕ) : ℝ)) * (v ^ (a + q - m) * (1 - v) ^ (p + m + 1)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    rw [I_mono_of_ge p q hv.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [sub_zero, show a + q - m = a + (q - m) by omega, pow_add]; ring
  rw [heq, intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable 0 1]
  simp only [B_left, Rat.cast_mul, qpow_cast, Rat.cast_one, one_pow, mul_one, sumRange_cast,
    qdivNat_cast, choose_eq_natChoose, fact_eq_factorial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  simp only [beta01_q, qdivNat_cast, fact_eq_factorial]
  have he1 : a + q - m + (p + m + 1) + 1 = a + p + q + 2 := by omega
  rw [he1, Nat.factorial_succ (p + m)]
  push_cast
  have hpm : ((p + m : ℝ) + 1) ≠ 0 := by positivity
  have hden : (((a + p + q + 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpm, hden]
theorem int_B_right (b p q : ℕ) :
    (∫ w in (0 : ℝ)..1, w ^ b * I_mono p q 0 w) = ((B_right b p q 1 : ℚ) : ℝ) := by
  simp_rw [I_mono_comm p q 0]
  exact int_B_left b q p
theorem int_B_A1 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w)
      = ((B_A1 a b p q 1 : ℚ) : ℝ) := by
  have hinner : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      (∫ w in (0 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w)
        = ∑ m ∈ Finset.range (q + 1),
            ((q.choose m : ℝ) * ((beta01_q b (q - m) : ℚ) : ℝ) / ((p + m + 1 : ℕ) : ℝ))
              * (v ^ (a + b + q - m + 1) * (1 - v) ^ (p + m + 1)) := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have heq : (∫ w in (0 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w)
        = ∫ w in (0 : ℝ)..v, ∑ m ∈ Finset.range (q + 1),
            ((q.choose m : ℝ) * v ^ a * (1 - v) ^ (p + m + 1) / ((p + m + 1 : ℕ) : ℝ))
              * (w ^ b * (v - w) ^ (q - m)) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hv.1] at hw
      rw [I_mono_of_ge p q hw.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable 0 v]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow]
    rw [show a + b + q - m + 1 = a + (b + (q - m) + 1) by omega, pow_add]; ring
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable 0 1]
  simp only [B_A1, Rat.cast_mul, qpow_cast, Rat.cast_one, one_pow, mul_one, sumRange_cast,
    qdivNat_cast, choose_eq_natChoose, fact_eq_factorial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  simp only [beta01_q, qdivNat_cast, fact_eq_factorial]
  have he1 : a + b + q - m + 1 + (p + m + 1) + 1 = a + b + p + q + 3 := by omega
  have he2 : b + (q - m) + 1 = b + q - m + 1 := by omega
  rw [he1, he2, Nat.factorial_succ (p + m)]
  push_cast
  have hpm : ((p + m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (((b + q - m + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((a + b + p + q + 3).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpm, h1, h2]
theorem int_B_A2 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
      = ((B_A2 a b p q 1 : ℚ) : ℝ) := by
  have hswap : (∫ v in (0 : ℝ)..1, ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
      = ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..w, w ^ b * v ^ a * I_mono q p w v := by
    have hL : (∫ v in (0 : ℝ)..1, ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
        = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
            ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
              * ∫ v in (0 : ℝ)..1, ∫ w in v..1, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)) := by
      have hin : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
          (∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
            = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
                ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ∫ w in v..1, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)) := by
        intro v hv
        rw [Set.uIcc_of_le zero_le_one] at hv
        have h1 : (∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
            = ∫ w in v..1, ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
                ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
                  * (v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le hv.2] at hw
          rw [I_mono_comm p q v w, I_mono_of_ge q p hw.1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show w - v = w + (-v) by ring, add_pow, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [neg_pow, pow_add, pow_add]; ring
        rw [h1, intervalIntegral.integral_finsetSum fun m _ =>
            (continuous_finsetSum _ fun t _ => by fun_prop).intervalIntegrable v 1]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum fun t _ => (by fun_prop : Continuous _).intervalIntegrable v 1]
        refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
      have hc_t : ∀ m t, Continuous (fun v : ℝ =>
          ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ w in v..1, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) := fun m t => by
        have hneg : Continuous (fun v : ℝ => -(∫ w in (1 : ℝ)..v,
            v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)))) :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (f := fun v w => v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)))
            (by fun_prop) continuous_id).neg
        have hsym : (fun v : ℝ => ∫ w in v..1, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)))
            = fun v : ℝ => -(∫ w in (1 : ℝ)..v, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) :=
          funext fun v => intervalIntegral.integral_symm 1 v
        exact continuous_const.mul (by rw [hsym]; exact hneg)
      have hc_m : ∀ m, Continuous (fun v : ℝ => ∑ t ∈ Finset.range (p - m + 1),
          ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ w in v..1, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) :=
        fun m => continuous_finsetSum _ fun t _ => hc_t m t
      rw [intervalIntegral.integral_congr hin,
        intervalIntegral.integral_finsetSum fun m _ => (hc_m m).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t _ => (hc_t m t).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
    have hR : (∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..w, w ^ b * v ^ a * I_mono q p w v)
        = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
            ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
              * ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..w, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)) := by
      have hin : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
          (∫ v in (0 : ℝ)..w, w ^ b * v ^ a * I_mono q p w v)
            = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
                ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ∫ v in (0 : ℝ)..w, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)) := by
        intro w hw
        rw [Set.uIcc_of_le zero_le_one] at hw
        have h1 : (∫ v in (0 : ℝ)..w, w ^ b * v ^ a * I_mono q p w v)
            = ∫ v in (0 : ℝ)..w, ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p - m + 1),
                ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
                  * (v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le hw.1] at hv
          rw [I_mono_of_ge q p hv.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show w - v = w + (-v) by ring, add_pow, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [neg_pow, pow_add, pow_add]; ring
        rw [h1, intervalIntegral.integral_finsetSum fun m _ =>
            (continuous_finsetSum _ fun t _ => by fun_prop).intervalIntegrable 0 w]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum fun t _ => (by fun_prop : Continuous _).intervalIntegrable 0 w]
        refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
      have hc_t : ∀ m t, Continuous (fun w : ℝ =>
          ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ v in (0 : ℝ)..w, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) := fun m t =>
        continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun w v => v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1)))
          (by fun_prop) continuous_id)
      have hc_m : ∀ m, Continuous (fun w : ℝ => ∑ t ∈ Finset.range (p - m + 1),
          ((p.choose m : ℝ) * ((p - m).choose t : ℝ) * (-1 : ℝ) ^ (p - m - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ v in (0 : ℝ)..w, v ^ (a + (p - m - t)) * (w ^ (b + t) * (1 - w) ^ (q + m + 1))) :=
        fun m => continuous_finsetSum _ fun t _ => hc_t m t
      rw [intervalIntegral.integral_congr hin,
        intervalIntegral.integral_finsetSum fun m _ => (hc_m m).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t _ => (hc_t m t).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact sep_triangle_swap_upper (f := fun v => v ^ (a + (p - m - t)))
      (g := fun w => w ^ (b + t) * (1 - w) ^ (q + m + 1)) (by fun_prop) (by fun_prop)
  rw [hswap]
  exact int_B_A1 b a q p
theorem int_B_A12 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, v ^ a * w ^ b * I_mono p q v w)
      = ((B_A1 a b p q 1 : ℚ) : ℝ) + ((B_A2 a b p q 1 : ℚ) : ℝ) := by
  have hc_in : Continuous (fun r : ℝ × ℝ => r.1 ^ a * r.2 ^ b * I_mono p q r.1 r.2) := by
    have hI : Continuous (fun r : ℝ × ℝ => I_mono p q r.1 r.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (r : ℝ × ℝ) u => (1 - r.1 - u) ^ p * (1 - r.2 - u) ^ q)
        (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
    exact ((continuous_fst.pow a).mul (continuous_snd.pow b)).mul hI
  have hsplit : ∀ v : ℝ,
      (∫ w in (0 : ℝ)..1, v ^ a * w ^ b * I_mono p q v w)
        = (∫ w in (0 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w)
          + ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w := fun v =>
    (intervalIntegral.integral_add_adjacent_intervals
      ((hc_in.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 v)
      ((hc_in.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v 1)).symm
  have c1 : Continuous (fun v : ℝ => ∫ w in (0 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun v w => v ^ a * w ^ b * I_mono p q v w) hc_in continuous_id
  have c2 : Continuous (fun v : ℝ => ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w) := by
    have hsym : (fun v : ℝ => ∫ w in v..1, v ^ a * w ^ b * I_mono p q v w)
        = fun v : ℝ => -(∫ w in (1 : ℝ)..v, v ^ a * w ^ b * I_mono p q v w) :=
      funext fun v => intervalIntegral.integral_symm 1 v
    rw [hsym]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun v w => v ^ a * w ^ b * I_mono p q v w) hc_in continuous_id).neg
  rw [intervalIntegral.integral_congr fun v _ => hsplit v,
    intervalIntegral.integral_add (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1),
    int_B_A1, int_B_A2]
theorem int_B_B1 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) w)
      = ((B_B1 a b p q 1 : ℚ) : ℝ) := by
  have hinner : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) w)
        = ∑ m ∈ Finset.range (q + 1),
            ((q.choose m : ℝ) * ((beta01_q b (p + m + 1) : ℚ) : ℝ) / ((p + m + 1 : ℕ) : ℝ))
              * (v ^ (a + q - m) * (1 - v) ^ (b + p + m + 2)) := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have heq : (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) w)
        = ∫ w in (0 : ℝ)..(1 - v), ∑ m ∈ Finset.range (q + 1),
            ((q.choose m : ℝ) * v ^ (a + q - m) / ((p + m + 1 : ℕ) : ℝ))
              * (w ^ b * ((1 - v) - w) ^ (p + m + 1)) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      have hge : w ≤ v + w := by linarith [hv.1]
      rw [I_mono_of_ge p q hge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show v + w - w = v by ring, show 1 - (v + w) = (1 - v) - w by ring,
        show a + q - m = a + (q - m) by omega, pow_add]; ring
    rw [heq, intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable 0 (1 - v)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow]
    have he : b + (p + m + 1) + 1 = b + p + m + 2 := by omega
    rw [he]; ring
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable 0 1]
  simp only [B_B1, Rat.cast_mul, qpow_cast, Rat.cast_one, one_pow, mul_one, sumRange_cast,
    qdivNat_cast, choose_eq_natChoose, fact_eq_factorial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmq : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  simp only [beta01_q, qdivNat_cast, fact_eq_factorial]
  have he1 : a + q - m + (b + p + m + 2) + 1 = a + b + p + q + 3 := by omega
  have he2 : b + (p + m + 1) + 1 = b + p + m + 2 := by omega
  rw [he1, he2, Nat.factorial_succ (p + m)]
  push_cast
  have hpm : ((p + m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (((b + p + m + 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((a + b + p + q + 3).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpm, h1, h2]
theorem int_B_B2 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q v (v + w))
      = ((B_B2 a b p q 1 : ℚ) : ℝ) := by
  have hswap : (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q v (v + w))
      = ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - w), w ^ b * v ^ a * I_mono q p (w + v) v := by
    have hL : (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q v (v + w))
        = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
            ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
              * ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v),
                  (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)) := by
      have hin : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
          (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q v (v + w))
            = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
                ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ∫ w in (0 : ℝ)..(1 - v),
                      (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)) := by
        intro v hv
        rw [Set.uIcc_of_le zero_le_one] at hv
        have h1 : (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q v (v + w))
            = ∫ w in (0 : ℝ)..(1 - v), ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
                ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ((v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le (by linarith [hv.2] : 0 ≤ 1 - v)] at hw
          have hge : v ≤ v + w := by linarith [hw.1]
          rw [I_mono_comm p q v (v + w), I_mono_of_ge q p hge, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show v + w - v = w by ring, show 1 - (v + w) = (1 - v) + (-w) by ring,
            add_pow, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [neg_pow, pow_add, pow_add]; ring
        rw [h1, intervalIntegral.integral_finsetSum fun m _ =>
            (continuous_finsetSum _ fun t _ => by fun_prop).intervalIntegrable 0 (1 - v)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum fun t _ => (by fun_prop : Continuous _).intervalIntegrable 0 (1 - v)]
        refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
      have hc_t : ∀ m t, Continuous (fun v : ℝ =>
          ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ w in (0 : ℝ)..(1 - v), (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) := fun m t =>
        continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun v w => (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)))
          (by fun_prop) (continuous_const.sub continuous_id))
      have hc_m : ∀ m, Continuous (fun v : ℝ => ∑ t ∈ Finset.range (q + m + 2),
          ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ w in (0 : ℝ)..(1 - v), (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) :=
        fun m => continuous_finsetSum _ fun t _ => hc_t m t
      rw [intervalIntegral.integral_congr hin,
        intervalIntegral.integral_finsetSum fun m _ => (hc_m m).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t _ => (hc_t m t).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
    have hR : (∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - w), w ^ b * v ^ a * I_mono q p (w + v) v)
        = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
            ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
              * ∫ w in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - w),
                  (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)) := by
      have hin : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
          (∫ v in (0 : ℝ)..(1 - w), w ^ b * v ^ a * I_mono q p (w + v) v)
            = ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
                ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ∫ v in (0 : ℝ)..(1 - w),
                      (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)) := by
        intro w hw
        rw [Set.uIcc_of_le zero_le_one] at hw
        have h1 : (∫ v in (0 : ℝ)..(1 - w), w ^ b * v ^ a * I_mono q p (w + v) v)
            = ∫ v in (0 : ℝ)..(1 - w), ∑ m ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (q + m + 2),
                ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
                  * ((v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          have hge : v ≤ w + v := by linarith [hw.1]
          rw [I_mono_of_ge q p hge, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show w + v - v = w by ring, show 1 - (w + v) = (1 - v) + (-w) by ring,
            add_pow, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [neg_pow, pow_add, pow_add]; ring
        rw [h1, intervalIntegral.integral_finsetSum fun m _ =>
            (continuous_finsetSum _ fun t _ => by fun_prop).intervalIntegrable 0 (1 - w)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum fun t _ => (by fun_prop : Continuous _).intervalIntegrable 0 (1 - w)]
        refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
      have hc_t : ∀ m t, Continuous (fun w : ℝ =>
          ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ v in (0 : ℝ)..(1 - w), (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) := fun m t =>
        continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun w v => (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t)))
          (by fun_prop) (continuous_const.sub continuous_id))
      have hc_m : ∀ m, Continuous (fun w : ℝ => ∑ t ∈ Finset.range (q + m + 2),
          ((p.choose m : ℝ) * ((q + m + 1).choose t : ℝ) * (-1 : ℝ) ^ (q + m + 1 - t) / ((q + m + 1 : ℕ) : ℝ))
            * ∫ v in (0 : ℝ)..(1 - w), (v ^ a * (1 - v) ^ t) * w ^ (b + (p - m) + (q + m + 1 - t))) :=
        fun m => continuous_finsetSum _ fun t _ => hc_t m t
      rw [intervalIntegral.integral_congr hin,
        intervalIntegral.integral_finsetSum fun m _ => (hc_m m).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t _ => (hc_t m t).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun t _ => intervalIntegral.integral_const_mul _ _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact sep_simplex_swap (f := fun v => v ^ a * (1 - v) ^ t)
      (g := fun w => w ^ (b + (p - m) + (q + m + 1 - t))) (by fun_prop) (by fun_prop)
  rw [hswap]
  exact int_B_B1 b a q p
theorem int_B_B3 (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) (v + w))
      = ((B_B3 a b p q 1 : ℚ) : ℝ) := by
  have hinner : ∀ v : ℝ,
      (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) (v + w))
        = (((beta01_q b (p + q + 1) : ℚ) : ℝ) / ((p + q + 1 : ℕ) : ℝ))
            * (v ^ a * (1 - v) ^ (b + p + q + 2)) := fun v => by
    have heq : (∫ w in (0 : ℝ)..(1 - v), v ^ a * w ^ b * I_mono p q (v + w) (v + w))
        = (v ^ a / ((p + q + 1 : ℕ) : ℝ)) * ∫ w in (0 : ℝ)..(1 - v), w ^ b * ((1 - v) - w) ^ (p + q + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      rw [I_mono_diag, show 1 - (v + w) = (1 - v) - w by ring]; ring
    rw [heq, integral_pow_mul_sub_pow]
    have he : b + (p + q + 1) + 1 = b + p + q + 2 := by omega
    rw [he]; ring
  rw [intervalIntegral.integral_congr fun v _ => hinner v,
    intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  simp only [B_B3, beta01_q, Rat.cast_mul, qdivNat_cast, qpow_cast, Rat.cast_one, one_pow, mul_one,
    fact_eq_factorial]
  have he1 : a + (b + p + q + 2) + 1 = a + b + p + q + 3 := by omega
  have he2 : b + (p + q + 1) + 1 = b + p + q + 2 := by omega
  rw [he1, he2, Nat.factorial_succ (p + q)]
  push_cast
  have hpq : ((p + q : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (((b + p + q + 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((a + b + p + q + 3).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpq, h1, h2]
private theorem DeltaPoly_X_pow_zero {j : ℕ} (_hj : 1 ≤ j) (k : ℕ) (u : ℝ) :
    DeltaPoly (Polynomial.X ^ j) k u 0 = ((DP0_coeff j k : ℚ) : ℝ) * (1 - u) ^ (DP0_pow j k) := by
  unfold DeltaPoly DP0_coeff DP0_pow
  rcases k with _ | k'
  · simp [derivative_X_pow]
  · rcases k' with _ | k''
    · simp
    · simp [zero_pow (Nat.succ_ne_zero _)]
private theorem HDelta_X_pow {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c) (k : ℕ) (u : ℝ) :
    HDelta (Polynomial.X ^ j) (Polynomial.X ^ (c - 1)) k u
      = ((HDelta_coeff j c k : ℚ) : ℝ) * (1 - u) ^ (HDelta_pow j c k) := by
  unfold HDelta DeltaPoly HDelta_coeff HDelta_pow
  have hc1 : Continuous (fun v : ℝ => -(j : ℝ) * (v ^ (c - 1 + k) * ((1 - u) - v) ^ (j - 1))) := by fun_prop
  have hc2 : Continuous (fun v : ℝ => (k : ℝ) * (v ^ (c - 1 + (k - 1)) * ((1 - u) - v) ^ j)) := by fun_prop
  have hrew : (∫ v in (0 : ℝ)..(1 - u),
        (Polynomial.X ^ (c - 1) : Polynomial ℝ).eval v *
          (-((Polynomial.X ^ j : Polynomial ℝ).derivative.eval (1 - (u + v))) * v ^ k
            + (k : ℝ) * (Polynomial.X ^ j : Polynomial ℝ).eval (1 - (u + v)) * v ^ (k - 1)))
      = (∫ v in (0 : ℝ)..(1 - u), -(j : ℝ) * (v ^ (c - 1 + k) * ((1 - u) - v) ^ (j - 1)))
        + ∫ v in (0 : ℝ)..(1 - u), (k : ℝ) * (v ^ (c - 1 + (k - 1)) * ((1 - u) - v) ^ j) := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rw [show 1 - (u + v) = (1 - u) - v by ring, pow_add, pow_add]; ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_mul_sub_pow, integral_pow_mul_sub_pow]
  have he1 : c - 1 + k + (j - 1) + 1 = j + c + k - 1 := by omega
  rw [he1]
  rcases k with _ | k'
  · simp; ring
  · have he2 : c - 1 + (k' + 1 - 1) + j + 1 = j + c + (k' + 1) - 1 := by omega
    have he3 : c - 1 + (k' + 1 - 1) = c + (k' + 1) - 2 := by omega
    rw [he2, he3]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_natCast]
    ring
private theorem int_one_sub_pow (n : ℕ) :
    (∫ w in (0 : ℝ)..1, (1 - w) ^ n) = 1 / ((n + 1 : ℕ) : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ n) (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at h
  rw [h]; push_cast; rfl
private theorem int_pow_sub_int (a p : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ a * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ p)
      = ((B_diag a p 0 1 : ℚ) : ℝ) := by
  have hin : ∀ v : ℝ, (∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ p) = I_mono p 0 v v := fun v => by
    unfold I_mono
    rw [max_self]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [pow_zero, mul_one, show 1 - (v + w) = 1 - v - w by ring]
  simp_rw [hin]
  exact int_B_diag a p 0
private theorem int_B_diag_split (a p q : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ a * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ p * (1 - (v + w)) ^ q)
      = ((B_diag a p q 1 : ℚ) : ℝ) := by
  have hin : ∀ v : ℝ, (∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ p * (1 - (v + w)) ^ q) = I_mono p q v v :=
    fun v => by
      unfold I_mono; rw [max_self]
      refine intervalIntegral.integral_congr fun w _ => by rw [show 1 - (v + w) = 1 - v - w by ring]
  simp_rw [hin]
  exact int_B_diag a p q
private theorem int_B_B3_split (a b p q : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ a * ∫ w' in (0 : ℝ)..(1 - v), w' ^ b *
        ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ p * (1 - (v + w' + w)) ^ q)
      = ((B_B3 a b p q 1 : ℚ) : ℝ) := by
  have hin : ∀ v : ℝ, (∫ w' in (0 : ℝ)..(1 - v), w' ^ b *
        ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ p * (1 - (v + w' + w)) ^ q)
      = ∫ w' in (0 : ℝ)..(1 - v), w' ^ b * I_mono p q (v + w') (v + w') := fun v => by
    refine intervalIntegral.integral_congr fun w' _ => ?_
    congr 1; unfold I_mono; rw [max_self, show 1 - (v + w') = 1 - v - w' by ring]
    refine intervalIntegral.integral_congr fun w _ => by rw [show 1 - (v + w' + w) = 1 - v - w' - w by ring]
  have hpull : (∫ v in (0 : ℝ)..1, v ^ a * ∫ w' in (0 : ℝ)..(1 - v), w' ^ b * I_mono p q (v + w') (v + w'))
      = ∫ v in (0 : ℝ)..1, ∫ w' in (0 : ℝ)..(1 - v), v ^ a * w' ^ b * I_mono p q (v + w') (v + w') := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w' _ => by ring
  simp_rw [hin]
  rw [hpull]
  exact int_B_B3 a b p q
private def normDen (j c : ℕ) : ℝ :=
  if c = 0 then (j : ℝ) + 1 else 6 * ((j : ℝ) + 1)
private theorem normDen_ne_zero (j c : ℕ) : normDen j c ≠ 0 := by
  unfold normDen; split_ifs <;> positivity
private theorem kapMarkedBil_markedTapOf {j₁ j₂ : ℕ} (c₁ c₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (i j : ℕ) :
    normDen j₁ c₁ * normDen j₂ c₂ * kapMarkedBil (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) i j
      = ((kap_q j₁ c₁ j₂ c₂ i j : ℚ) : ℝ) := by
  have hUU_eval : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      kapUU (Polynomial.X ^ a) (Polynomial.X ^ b) i j
        = ((DP0_coeff a j * DP0_coeff b i * qdivNat 1 (DP0_pow a j + DP0_pow b i + 1) : ℚ) : ℝ) := by
    intro a b ha hb
    unfold kapUU
    simp_rw [DeltaPoly_X_pow_zero ha j, DeltaPoly_X_pow_zero hb i]
    have h1 : (∫ w in (0 : ℝ)..1, ((DP0_coeff a j : ℚ) : ℝ) * (1 - w) ^ DP0_pow a j *
          (((DP0_coeff b i : ℚ) : ℝ) * (1 - w) ^ DP0_pow b i))
        = (((DP0_coeff a j : ℚ) : ℝ) * ((DP0_coeff b i : ℚ) : ℝ))
            * ∫ w in (0 : ℝ)..1, (1 - w) ^ (DP0_pow a j + DP0_pow b i) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [pow_add]; ring
    rw [h1, int_one_sub_pow]
    simp only [Rat.cast_mul, qdivNat_cast, Nat.cast_one]
  have hMU_eval : ∀ (t : MarkTerm) (s₁ s₂ : ℝ) (a c b : ℕ) (_ha : 1 ≤ a) (_hc : 1 ≤ c) (_hb : 1 ≤ b),
      t.q = s₁ • Polynomial.X ^ a → t.kh = Polynomial.X ^ (c - 1) →
      ∀ (p₁ p₂ : ℕ),
        kapMU t (s₂ • Polynomial.X ^ b) p₁ p₂
          = s₁ * s₂ * ((HDelta_coeff a c p₂ * DP0_coeff b p₁ * qdivNat 1 (HDelta_pow a c p₂ + DP0_pow b p₁ + 1)
              - DP0_coeff a p₂ * DP0_coeff b p₁ * B_diag (c - 1) (DP0_pow a p₂) (DP0_pow b p₁) 1 : ℚ) : ℝ) := by
    intro t s₁ s₂ a c b ha hc hb hq hkh p₁ p₂
    unfold kapMU
    rw [hq, hkh]
    have hh : ∀ w, HDelta (s₁ • Polynomial.X ^ a) (Polynomial.X ^ (c - 1)) p₂ w
        = s₁ * (((HDelta_coeff a c p₂ : ℚ) : ℝ) * (1 - w) ^ HDelta_pow a c p₂) := fun w => by
      rw [← HDelta_X_pow ha hc p₂ w]; unfold HDelta; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by
        unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    have hd1 : ∀ u, DeltaPoly (s₁ • Polynomial.X ^ a) p₂ u 0
        = s₁ * (((DP0_coeff a p₂ : ℚ) : ℝ) * (1 - u) ^ DP0_pow a p₂) := fun u => by
      rw [← DeltaPoly_X_pow_zero ha p₂ u]; unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    have hd2 : ∀ u, DeltaPoly (s₂ • Polynomial.X ^ b) p₁ u 0
        = s₂ * (((DP0_coeff b p₁ : ℚ) : ℝ) * (1 - u) ^ DP0_pow b p₁) := fun u => by
      rw [← DeltaPoly_X_pow_zero hb p₁ u]; unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    simp_rw [hh, hd1, hd2, eval_pow, eval_X]
    have h1 : (∫ w in (0 : ℝ)..1,
          s₁ * (((HDelta_coeff a c p₂ : ℚ) : ℝ) * (1 - w) ^ HDelta_pow a c p₂)
            * (s₂ * (((DP0_coeff b p₁ : ℚ) : ℝ) * (1 - w) ^ DP0_pow b p₁)))
        = s₁ * s₂ * (((HDelta_coeff a c p₂ : ℚ) : ℝ) * ((DP0_coeff b p₁ : ℚ) : ℝ)
            * (1 / ((HDelta_pow a c p₂ + DP0_pow b p₁ + 1 : ℕ) : ℝ))) := by
      rw [← int_one_sub_pow, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [pow_add]; ring
    have h2 : (∫ v in (0 : ℝ)..1, v ^ (c - 1)
          * ∫ w in (0 : ℝ)..(1 - v),
              s₁ * (((DP0_coeff a p₂ : ℚ) : ℝ) * (1 - (v + w)) ^ DP0_pow a p₂)
                * (s₂ * (((DP0_coeff b p₁ : ℚ) : ℝ) * (1 - (v + w)) ^ DP0_pow b p₁)))
        = s₁ * s₂ * (((DP0_coeff a p₂ : ℚ) : ℝ) * ((DP0_coeff b p₁ : ℚ) : ℝ)
            * ((B_diag (c - 1) (DP0_pow a p₂) (DP0_pow b p₁) 1 : ℚ) : ℝ)) := by
      rw [← int_B_diag_split, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [show s₁ * s₂ * (((DP0_coeff a p₂ : ℚ) : ℝ) * ((DP0_coeff b p₁ : ℚ) : ℝ))
            * (v ^ (c - 1) * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow a p₂ * (1 - (v + w)) ^ DP0_pow b p₁)
          = v ^ (c - 1) * ((s₁ * s₂ * (((DP0_coeff a p₂ : ℚ) : ℝ) * ((DP0_coeff b p₁ : ℚ) : ℝ)))
            * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow a p₂ * (1 - (v + w)) ^ DP0_pow b p₁) by ring]
      congr 1; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by ring
    rw [h1, h2]
    simp only [Rat.cast_sub, Rat.cast_mul, qdivNat_cast, Nat.cast_one]
    ring
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · subst hc1 hc2
      have htap1 : markedTapOf j₁ 0 = stdMonoTap j₁ hj₁ := by simp [markedTapOf, hj₁]
      have htap2 : markedTapOf j₂ 0 = stdMonoTap j₂ hj₂ := by simp [markedTapOf, hj₂]
      rw [htap1, htap2]
      unfold kapMarkedBil stdMonoTap normDen kap_q
      simp only [↓reduceIte, List.map_nil, List.sum_nil, add_zero, Bool.and_self, decide_true]
      have hsc : kapUU ((1 / ((j₁ : ℝ) + 1)) • Polynomial.X ^ j₁) ((1 / ((j₂ : ℝ) + 1)) • Polynomial.X ^ j₂) i j
          = (1 / ((j₁ : ℝ) + 1)) * (1 / ((j₂ : ℝ) + 1)) * kapUU (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) i j := by
        unfold kapUU
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ => ?_
        unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
      rw [hsc, hUU_eval j₁ j₂ hj₁ hj₂]
      have h1 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j₂ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
    · have hc2' : 1 ≤ c₂ := by omega
      subst hc1
      have htap1 : markedTapOf j₁ 0 = stdMonoTap j₁ hj₁ := by simp [markedTapOf, hj₁]
      have htap2 : markedTapOf j₂ c₂ = markedMonoTap j₂ c₂ hj₂ hc2' := by simp [markedTapOf, hj₂, hc2']
      rw [htap1, htap2]
      have hkap : kap_q j₁ 0 j₂ c₂ i j
          = HDelta_coeff j₂ c₂ i * DP0_coeff j₁ j * qdivNat 1 (HDelta_pow j₂ c₂ i + DP0_pow j₁ j + 1)
            - DP0_coeff j₂ i * DP0_coeff j₁ j * B_diag (c₂ - 1) (DP0_pow j₂ i) (DP0_pow j₁ j) 1 := by
        unfold kap_q
        have b1 : (decide (0 = 0) && decide (c₂ = 0)) = false := by simp [hc2]
        have b2 : (decide (0 > 0) && decide (c₂ = 0)) = false := by simp
        have b3 : (decide (0 = 0) && decide (c₂ > 0)) = true := by simp; omega
        rw [b1, b2, b3]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hkap]
      unfold kapMarkedBil stdMonoTap markedMonoTap normDen
      simp only [hc2, ↓reduceIte, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero]
      have huu0 : kapUU ((1 / ((j₁ : ℝ) + 1)) • Polynomial.X ^ j₁) 0 i j = 0 := by
        unfold kapUU DeltaPoly; simp
      rw [huu0, zero_add, hMU_eval _ (1 / (6 * ((j₂ : ℝ) + 1))) (1 / ((j₁ : ℝ) + 1)) j₂ c₂ j₁ hj₂ hc2' hj₁ rfl rfl j i]
      have h1 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j₂ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
  · have hc1' : 1 ≤ c₁ := by omega
    by_cases hc2 : c₂ = 0
    · subst hc2
      have htap1 : markedTapOf j₁ c₁ = markedMonoTap j₁ c₁ hj₁ hc1' := by simp [markedTapOf, hj₁, hc1']
      have htap2 : markedTapOf j₂ 0 = stdMonoTap j₂ hj₂ := by simp [markedTapOf, hj₂]
      rw [htap1, htap2]
      have hkap : kap_q j₁ c₁ j₂ 0 i j
          = HDelta_coeff j₁ c₁ j * DP0_coeff j₂ i * qdivNat 1 (HDelta_pow j₁ c₁ j + DP0_pow j₂ i + 1)
            - DP0_coeff j₁ j * DP0_coeff j₂ i * B_diag (c₁ - 1) (DP0_pow j₁ j) (DP0_pow j₂ i) 1 := by
        unfold kap_q
        have b1 : (decide (c₁ = 0) && decide (0 = 0)) = false := by simp [hc1]
        have b2 : (decide (c₁ > 0) && decide (0 = 0)) = true := by simp; omega
        rw [b1, b2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hkap]
      unfold kapMarkedBil stdMonoTap markedMonoTap normDen
      simp only [hc1, ↓reduceIte, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero]
      have huu0 : kapUU 0 ((1 / ((j₂ : ℝ) + 1)) • Polynomial.X ^ j₂) i j = 0 := by
        unfold kapUU DeltaPoly; simp
      rw [huu0, zero_add, hMU_eval _ (1 / (6 * ((j₁ : ℝ) + 1))) (1 / ((j₂ : ℝ) + 1)) j₁ c₁ j₂ hj₁ hc1' hj₂ rfl rfl i j]
      have h1 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j₂ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
    · have hc2' : 1 ≤ c₂ := by omega
      have htap1 : markedTapOf j₁ c₁ = markedMonoTap j₁ c₁ hj₁ hc1' := by simp [markedTapOf, hj₁, hc1']
      have htap2 : markedTapOf j₂ c₂ = markedMonoTap j₂ c₂ hj₂ hc2' := by simp [markedTapOf, hj₂, hc2']
      rw [htap1, htap2]
      have hkap : kap_q j₁ c₁ j₂ c₂ i j
          = HDelta_coeff j₁ c₁ j * HDelta_coeff j₂ c₂ i * qdivNat 1 (HDelta_pow j₁ c₁ j + HDelta_pow j₂ c₂ i + 1)
            - DP0_coeff j₁ j * HDelta_coeff j₂ c₂ i * B_diag (c₁ - 1) (DP0_pow j₁ j) (HDelta_pow j₂ c₂ i) 1
            - HDelta_coeff j₁ c₁ j * DP0_coeff j₂ i * B_diag (c₂ - 1) (HDelta_pow j₁ c₁ j) (DP0_pow j₂ i) 1
            + DP0_coeff j₁ j * DP0_coeff j₂ i * B_diag (c₁ + c₂ - 1) (DP0_pow j₁ j) (DP0_pow j₂ i) 1
            + DP0_coeff j₁ j * DP0_coeff j₂ i * B_B3 (c₁ - 1) (c₂ - 1) (DP0_pow j₁ j) (DP0_pow j₂ i) 1 := by
        unfold kap_q
        have b1 : (decide (c₁ = 0) && decide (c₂ = 0)) = false := by simp [hc1]
        have b2 : (decide (c₁ > 0) && decide (c₂ = 0)) = false := by simp [hc2]
        have b3 : (decide (c₁ = 0) && decide (c₂ > 0)) = false := by simp [hc1]
        rw [b1, b2, b3]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hkap]
      unfold kapMarkedBil markedMonoTap normDen
      simp only [hc1, hc2, ↓reduceIte, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero]
      have huu0 : kapUU 0 0 i j = 0 := by unfold kapUU DeltaPoly; simp
      have hmu0 : ∀ t : MarkTerm, ∀ a b, kapMU t 0 a b = 0 := fun t a b => by
        unfold kapMU DeltaPoly; simp
      rw [huu0, hmu0, hmu0, zero_add, zero_add, zero_add]
      unfold kapMM; dsimp only
      set s₁ : ℝ := 1 / (6 * ((j₁ : ℝ) + 1))
      set s₂ : ℝ := 1 / (6 * ((j₂ : ℝ) + 1))
      have hh1 : ∀ w, HDelta (s₁ • Polynomial.X ^ j₁) (Polynomial.X ^ (c₁ - 1)) j w
          = s₁ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * (1 - w) ^ HDelta_pow j₁ c₁ j) := fun w => by
        rw [← HDelta_X_pow hj₁ hc1' j w]; unfold HDelta; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ => by
          unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
      have hh2 : ∀ w, HDelta (s₂ • Polynomial.X ^ j₂) (Polynomial.X ^ (c₂ - 1)) i w
          = s₂ * (((HDelta_coeff j₂ c₂ i : ℚ) : ℝ) * (1 - w) ^ HDelta_pow j₂ c₂ i) := fun w => by
        rw [← HDelta_X_pow hj₂ hc2' i w]; unfold HDelta; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ => by
          unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
      have hd1p : ∀ u, DeltaPoly (s₁ • Polynomial.X ^ j₁) j u 0
          = s₁ * (((DP0_coeff j₁ j : ℚ) : ℝ) * (1 - u) ^ DP0_pow j₁ j) := fun u => by
        rw [← DeltaPoly_X_pow_zero hj₁ j u]; unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
      have hd2p : ∀ u, DeltaPoly (s₂ • Polynomial.X ^ j₂) i u 0
          = s₂ * (((DP0_coeff j₂ i : ℚ) : ℝ) * (1 - u) ^ DP0_pow j₂ i) := fun u => by
        rw [← DeltaPoly_X_pow_zero hj₂ i u]; unfold DeltaPoly; simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
      simp_rw [hh1, hh2, hd1p, hd2p, eval_pow, eval_X]
      have ht1 : (∫ w in (0 : ℝ)..1,
            s₁ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * (1 - w) ^ HDelta_pow j₁ c₁ j)
              * (s₂ * (((HDelta_coeff j₂ c₂ i : ℚ) : ℝ) * (1 - w) ^ HDelta_pow j₂ c₂ i)))
          = s₁ * s₂ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * ((HDelta_coeff j₂ c₂ i : ℚ) : ℝ)
              * (1 / ((HDelta_pow j₁ c₁ j + HDelta_pow j₂ c₂ i + 1 : ℕ) : ℝ))) := by
        rw [← int_one_sub_pow, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by rw [pow_add]; ring
      have ht2 : (∫ v in (0 : ℝ)..1, v ^ (c₁ - 1)
            * ∫ w in (0 : ℝ)..(1 - v),
                s₁ * (((DP0_coeff j₁ j : ℚ) : ℝ) * (1 - (v + w)) ^ DP0_pow j₁ j)
                  * (s₂ * (((HDelta_coeff j₂ c₂ i : ℚ) : ℝ) * (1 - (v + w)) ^ HDelta_pow j₂ c₂ i)))
          = s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((HDelta_coeff j₂ c₂ i : ℚ) : ℝ)
              * ((B_diag (c₁ - 1) (DP0_pow j₁ j) (HDelta_pow j₂ c₂ i) 1 : ℚ) : ℝ)) := by
        rw [← int_B_diag_split, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        rw [show s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((HDelta_coeff j₂ c₂ i : ℚ) : ℝ))
              * (v ^ (c₁ - 1) * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow j₁ j * (1 - (v + w)) ^ HDelta_pow j₂ c₂ i)
            = v ^ (c₁ - 1) * ((s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((HDelta_coeff j₂ c₂ i : ℚ) : ℝ)))
              * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow j₁ j * (1 - (v + w)) ^ HDelta_pow j₂ c₂ i) by ring]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      have ht3 : (∫ w' in (0 : ℝ)..1, w' ^ (c₂ - 1)
            * ∫ w in (0 : ℝ)..(1 - w'),
                s₁ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * (1 - (w' + w)) ^ HDelta_pow j₁ c₁ j)
                  * (s₂ * (((DP0_coeff j₂ i : ℚ) : ℝ) * (1 - (w' + w)) ^ DP0_pow j₂ i)))
          = s₁ * s₂ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)
              * ((B_diag (c₂ - 1) (HDelta_pow j₁ c₁ j) (DP0_pow j₂ i) 1 : ℚ) : ℝ)) := by
        rw [← int_B_diag_split, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w' _ => ?_
        rw [show s₁ * s₂ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ))
              * (w' ^ (c₂ - 1) * ∫ w in (0 : ℝ)..(1 - w'), (1 - (w' + w)) ^ HDelta_pow j₁ c₁ j * (1 - (w' + w)) ^ DP0_pow j₂ i)
            = w' ^ (c₂ - 1) * ((s₁ * s₂ * (((HDelta_coeff j₁ c₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)))
              * ∫ w in (0 : ℝ)..(1 - w'), (1 - (w' + w)) ^ HDelta_pow j₁ c₁ j * (1 - (w' + w)) ^ DP0_pow j₂ i) by ring]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      have ht4 : (∫ v in (0 : ℝ)..1, v * v ^ (c₁ - 1) * v ^ (c₂ - 1)
            * ∫ w in (0 : ℝ)..(1 - v),
                s₁ * (((DP0_coeff j₁ j : ℚ) : ℝ) * (1 - (v + w)) ^ DP0_pow j₁ j)
                  * (s₂ * (((DP0_coeff j₂ i : ℚ) : ℝ) * (1 - (v + w)) ^ DP0_pow j₂ i)))
          = s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)
              * ((B_diag (c₁ + c₂ - 1) (DP0_pow j₁ j) (DP0_pow j₂ i) 1 : ℚ) : ℝ)) := by
        rw [← int_B_diag_split, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        have hvp : v * v ^ (c₁ - 1) * v ^ (c₂ - 1) = v ^ (c₁ + c₂ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hc1', ← pow_add, show c₁ + (c₂ - 1) = c₁ + c₂ - 1 by omega]
        rw [hvp, show s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ))
              * (v ^ (c₁ + c₂ - 1) * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow j₁ j * (1 - (v + w)) ^ DP0_pow j₂ i)
            = v ^ (c₁ + c₂ - 1) * ((s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)))
              * ∫ w in (0 : ℝ)..(1 - v), (1 - (v + w)) ^ DP0_pow j₁ j * (1 - (v + w)) ^ DP0_pow j₂ i) by ring]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      have ht5 : (∫ v in (0 : ℝ)..1, v ^ (c₁ - 1)
            * ∫ w' in (0 : ℝ)..(1 - v), w' ^ (c₂ - 1)
                * ∫ w in (0 : ℝ)..(1 - v - w'),
                    s₁ * (((DP0_coeff j₁ j : ℚ) : ℝ) * (1 - (v + w' + w)) ^ DP0_pow j₁ j)
                      * (s₂ * (((DP0_coeff j₂ i : ℚ) : ℝ) * (1 - (v + w' + w)) ^ DP0_pow j₂ i)))
          = s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)
              * ((B_B3 (c₁ - 1) (c₂ - 1) (DP0_pow j₁ j) (DP0_pow j₂ i) 1 : ℚ) : ℝ)) := by
        rw [← int_B_B3_split, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        rw [show s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ))
              * (v ^ (c₁ - 1) * ∫ w' in (0 : ℝ)..(1 - v), w' ^ (c₂ - 1)
                  * ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ DP0_pow j₁ j * (1 - (v + w' + w)) ^ DP0_pow j₂ i)
            = v ^ (c₁ - 1) * ((s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)))
              * ∫ w' in (0 : ℝ)..(1 - v), w' ^ (c₂ - 1)
                  * ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ DP0_pow j₁ j * (1 - (v + w' + w)) ^ DP0_pow j₂ i) by ring]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w' _ => ?_
        rw [show s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ))
              * (w' ^ (c₂ - 1) * ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ DP0_pow j₁ j * (1 - (v + w' + w)) ^ DP0_pow j₂ i)
            = w' ^ (c₂ - 1) * ((s₁ * s₂ * (((DP0_coeff j₁ j : ℚ) : ℝ) * ((DP0_coeff j₂ i : ℚ) : ℝ)))
              * ∫ w in (0 : ℝ)..(1 - v - w'), (1 - (v + w' + w)) ^ DP0_pow j₁ j * (1 - (v + w' + w)) ^ DP0_pow j₂ i) by ring]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      rw [ht1, ht2, ht3, ht4, ht5]
      simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, qdivNat_cast, Nat.cast_one]
      have h1 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j₂ : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [s₁, s₂]
      field_simp [h1, h2]
private theorem cMMarkedBilCoeff_markedTapOf {j₁ j₂ : ℕ} (c₁ c₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (r : Fin 5) :
    normDen j₁ c₁ * normDen j₂ c₂
        * ((cMMarkedBilCoeff r (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)
          + cMMarkedBilCoeff r (markedTapOf j₂ c₂) (markedTapOf j₁ c₁)) / 2)
      = ((cM_hom_q r j₁ c₁ j₂ c₂ : ℚ) : ℝ) := by
  have hK : ∀ i j, normDen j₁ c₁ * normDen j₂ c₂
        * ((kapMarkedBil (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) i j
          + kapMarkedBil (markedTapOf j₂ c₂) (markedTapOf j₁ c₁) i j) / 2)
      = (((kap_q j₁ c₁ j₂ c₂ i j + kap_q j₂ c₂ j₁ c₁ i j) / 2 : ℚ) : ℝ) := fun i j => by
    have hk12 := kapMarkedBil_markedTapOf c₁ c₂ hj₁ hj₂ i j
    have hk21 := kapMarkedBil_markedTapOf c₂ c₁ hj₂ hj₁ i j
    rw [mul_comm (normDen j₂ c₂) (normDen j₁ c₁)] at hk21
    push_cast
    linarith
  fin_cases r <;>
    (unfold cMMarkedBilCoeff cM_hom_q; dsimp only;
     have h00 := hK 0 0; have h10 := hK 1 0; have h01 := hK 0 1; have h11 := hK 1 1;
     have h30 := hK 3 0; have h03 := hK 0 3; have h21 := hK 2 1; have h12 := hK 1 2;
     push_cast at h00 h10 h01 h11 h30 h03 h21 h12 ⊢; linarith)
private theorem PPPoly_X_pow (j : ℕ) (x : ℝ) :
    PPPoly (Polynomial.X ^ j) x = x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  unfold PPPoly
  simp only [eval_pow, eval_X]
  rw [integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
  push_cast; rfl
private theorem m00_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = ((j₁ * j₂ : ℕ) : ℝ) * I_mono (j₁ - 1) (j₂ - 1) σ₁ σ₂ := by
  unfold m00 I_mono
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_mul]; ring
private theorem m10_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = (j₂ : ℝ) * I_mono j₁ (j₂ - 1) σ₁ σ₂ := by
  unfold m10 I_mono
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]; ring
private theorem m01_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = (j₁ : ℝ) * I_mono (j₁ - 1) j₂ σ₁ σ₂ := by
  unfold m01 I_mono
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]; ring
private theorem m11_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = I_mono j₁ j₂ σ₁ σ₂ := by
  unfold m11 I_mono
  exact intervalIntegral.integral_congr fun u _ => by simp
private theorem m02_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = ((j₁ : ℝ) / ((j₂ + 1 : ℕ) : ℝ)) * I_mono (j₁ - 1) (j₂ + 1) σ₁ σ₂ := by
  unfold m02 I_mono
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, PPPoly_X_pow]; ring
private theorem m12_X_pow (j₁ j₂ : ℕ) (σ₁ σ₂ : ℝ) :
    m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) σ₁ σ₂
      = (1 / ((j₂ + 1 : ℕ) : ℝ)) * I_mono j₁ (j₂ + 1) σ₁ σ₂ := by
  unfold m12 I_mono
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [eval_pow, eval_X, PPPoly_X_pow]; ring
private def spatialOp (c₁ c₂ : ℕ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  if c₁ = 0 ∧ c₂ = 0 then F 0 0 0 0
  else if 1 ≤ c₁ ∧ c₂ = 0 then
    ∫ u in (0 : ℝ)..1, u ^ (c₁ - 1) * (F u 0 u 0 - F 0 0 u u)
  else if c₁ = 0 ∧ 1 ≤ c₂ then
    ∫ u in (0 : ℝ)..1, u ^ (c₂ - 1) * (F 0 u 0 u - F 0 0 u u)
  else
    (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * F u u' u u')
    + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
        * (F 0 0 (u + u') (u + u') - F u 0 (u + u') u' - F 0 u' u (u + u')))
    + (∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * F 0 0 u u)
private theorem continuous_spatial_I_mono (p q pa pb : ℕ) :
    Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.1 ^ pa * r.1.2 ^ pb * I_mono p q r.2.1 r.2.2) := by
  have hI : Continuous (fun s : ℝ × ℝ => I_mono p q s.1 s.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : ℝ × ℝ) u => (1 - s.1 - u) ^ p * (1 - s.2 - u) ^ q)
      (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
  have hIc : Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => I_mono p q r.2.1 r.2.2) := hI.comp continuous_snd
  exact (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul hIc
private theorem spatialOp_add (c₁ c₂ : ℕ) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => F r.1.1 r.1.2 r.2.1 r.2.2))
    (hG : Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => G r.1.1 r.1.2 r.2.1 r.2.2)) :
    spatialOp c₁ c₂ (fun a b s₁ s₂ => F a b s₁ s₂ + G a b s₁ s₂)
      = spatialOp c₁ c₂ F + spatialOp c₁ c₂ G := by
  unfold spatialOp
  split_ifs
  · rfl
  · have m1 : Continuous (fun u : ℝ => ((u, (0 : ℝ)), (u, (0 : ℝ)))) :=
      (continuous_id.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_const)
    have m2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have cF : Continuous (fun u : ℝ => u ^ (c₁ - 1) * (F u 0 u 0 - F 0 0 u u)) :=
      (continuous_id.pow _).mul ((hF.comp m1).sub (hF.comp m2))
    have cG : Continuous (fun u : ℝ => u ^ (c₁ - 1) * (G u 0 u 0 - G 0 0 u u)) :=
      (continuous_id.pow _).mul ((hG.comp m1).sub (hG.comp m2))
    rw [← intervalIntegral.integral_add (cF.intervalIntegrable 0 1) (cG.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · have m1 : Continuous (fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), u))) :=
      (continuous_const.prodMk continuous_id).prodMk (continuous_const.prodMk continuous_id)
    have m2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have cF : Continuous (fun u : ℝ => u ^ (c₂ - 1) * (F 0 u 0 u - F 0 0 u u)) :=
      (continuous_id.pow _).mul ((hF.comp m1).sub (hF.comp m2))
    have cG : Continuous (fun u : ℝ => u ^ (c₂ - 1) * (G 0 u 0 u - G 0 0 u u)) :=
      (continuous_id.pow _).mul ((hG.comp m1).sub (hG.comp m2))
    rw [← intervalIntegral.integral_add (cF.intervalIntegrable 0 1) (cG.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · have mA : Continuous (fun p : ℝ × ℝ => ((p.1, p.2), (p.1, p.2))) :=
      (continuous_fst.prodMk continuous_snd).prodMk (continuous_fst.prodMk continuous_snd)
    have mB1 : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), (p.1 + p.2, p.1 + p.2))) :=
      (continuous_const.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk (continuous_fst.add continuous_snd))
    have mB2 : Continuous (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), (p.1 + p.2, p.2))) :=
      (continuous_fst.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk continuous_snd)
    have mB3 : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), p.2), (p.1, p.1 + p.2))) :=
      (continuous_const.prodMk continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.add continuous_snd))
    have mD : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have cF1_in : Continuous (fun p : ℝ × ℝ => p.1 ^ (c₁ - 1) * p.2 ^ (c₂ - 1) * F p.1 p.2 p.1 p.2) :=
      ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul (hF.comp mA)
    have cG1_in : Continuous (fun p : ℝ × ℝ => p.1 ^ (c₁ - 1) * p.2 ^ (c₂ - 1) * G p.1 p.2 p.1 p.2) :=
      ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul (hG.comp mA)
    have cF1 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * F u u' u u') :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cF1_in continuous_const
    have cG1 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * G u u' u u') :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cG1_in continuous_const
    have hT1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (F u u' u u' + G u u' u u'))
        = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * F u u' u u')
          + ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * G u u' u u' := by
      rw [← intervalIntegral.integral_add (cF1.intervalIntegrable 0 1) (cG1.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have mu : Continuous (fun u' : ℝ => (u, u')) := continuous_const.prodMk continuous_id
      have iF : Continuous (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1) * F u u' u u') := cF1_in.comp mu
      have iG : Continuous (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1) * G u u' u u') := cG1_in.comp mu
      rw [← intervalIntegral.integral_add (iF.intervalIntegrable 0 1) (iG.intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun u' _ => by ring
    have cF2_in : Continuous (fun p : ℝ × ℝ => p.1 ^ (c₁ - 1) * p.2 ^ (c₂ - 1)
        * (F 0 0 (p.1 + p.2) (p.1 + p.2) - F p.1 0 (p.1 + p.2) p.2 - F 0 p.2 p.1 (p.1 + p.2))) := by
      have k1 := hF.comp mB1; have k2 := hF.comp mB2; have k3 := hF.comp mB3
      exact ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul ((k1.sub k2).sub k3)
    have cG2_in : Continuous (fun p : ℝ × ℝ => p.1 ^ (c₁ - 1) * p.2 ^ (c₂ - 1)
        * (G 0 0 (p.1 + p.2) (p.1 + p.2) - G p.1 0 (p.1 + p.2) p.2 - G 0 p.2 p.1 (p.1 + p.2))) := by
      have k1 := hG.comp mB1; have k2 := hG.comp mB2; have k3 := hG.comp mB3
      exact ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul ((k1.sub k2).sub k3)
    have cF2 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
        * (F 0 0 (u + u') (u + u') - F u 0 (u + u') u' - F 0 u' u (u + u'))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cF2_in (continuous_const.sub continuous_id)
    have cG2 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
        * (G 0 0 (u + u') (u + u') - G u 0 (u + u') u' - G 0 u' u (u + u'))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cG2_in (continuous_const.sub continuous_id)
    have hT2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
          * ((F 0 0 (u + u') (u + u') + G 0 0 (u + u') (u + u'))
            - (F u 0 (u + u') u' + G u 0 (u + u') u')
            - (F 0 u' u (u + u') + G 0 u' u (u + u'))))
        = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
            * (F 0 0 (u + u') (u + u') - F u 0 (u + u') u' - F 0 u' u (u + u')))
          + ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
            * (G 0 0 (u + u') (u + u') - G u 0 (u + u') u' - G 0 u' u (u + u')) := by
      rw [← intervalIntegral.integral_add (cF2.intervalIntegrable 0 1) (cG2.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have mu : Continuous (fun u' : ℝ => (u, u')) := continuous_const.prodMk continuous_id
      have iF : Continuous (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1)
          * (F 0 0 (u + u') (u + u') - F u 0 (u + u') u' - F 0 u' u (u + u'))) := cF2_in.comp mu
      have iG : Continuous (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1)
          * (G 0 0 (u + u') (u + u') - G u 0 (u + u') u' - G 0 u' u (u + u'))) := cG2_in.comp mu
      rw [← intervalIntegral.integral_add (iF.intervalIntegrable 0 (1 - u)) (iG.intervalIntegrable 0 (1 - u))]
      exact intervalIntegral.integral_congr fun u' _ => by ring
    have cF3 : Continuous (fun u : ℝ => (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * F 0 0 u u) :=
      ((continuous_id.mul (continuous_id.pow _)).mul (continuous_id.pow _)).mul (hF.comp mD)
    have cG3 : Continuous (fun u : ℝ => (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * G 0 0 u u) :=
      ((continuous_id.mul (continuous_id.pow _)).mul (continuous_id.pow _)).mul (hG.comp mD)
    have hT3 : (∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * (F 0 0 u u + G 0 0 u u))
        = (∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * F 0 0 u u)
          + ∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * G 0 0 u u := by
      rw [← intervalIntegral.integral_add (cF3.intervalIntegrable 0 1) (cG3.intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hT1, hT2, hT3]; ring
private theorem spatialOp_const_mul (c₁ c₂ : ℕ) (k : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    spatialOp c₁ c₂ (fun a b s₁ s₂ => k * F a b s₁ s₂) = k * spatialOp c₁ c₂ F := by
  unfold spatialOp
  split_ifs
  · rfl
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · have h1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (k * F u u' u u'))
        = k * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, u ^ (c₁ - 1) * u' ^ (c₂ - 1) * F u u' u u' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u' _ => by ring
    have h2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
          * (k * F 0 0 (u + u') (u + u') - k * F u 0 (u + u') u' - k * F 0 u' u (u + u')))
        = k * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
          * (F 0 0 (u + u') (u + u') - F u 0 (u + u') u' - F 0 u' u (u + u')) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u' _ => by ring
    have h3 : (∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * (k * F 0 0 u u))
        = k * ∫ u in (0 : ℝ)..1, (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * F 0 0 u u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [h1, h2, h3]; ring
private theorem spatialOp_I_mono (c₁ c₂ p q pa pb : ℕ) :
    spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * I_mono p q s₁ s₂)
      = ((lp_pair_q c₁ c₂ p q pa pb : ℚ) : ℝ) := by
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · subst hc1 hc2
      unfold spatialOp lp_pair_q
      simp only [and_self, ↓reduceIte, decide_true, Bool.and_self]
      by_cases hpa : pa = 0
      · by_cases hpb : pb = 0
        · subst hpa hpb
          simp only [pow_zero, one_mul, I_mono_zero, decide_true, Bool.and_self, ↓reduceIte,
            qdivNat_cast, Nat.cast_one]
        · simp [hpa, hpb, zero_pow hpb]
      · simp [hpa, zero_pow hpa]
    · have hc2' : 1 ≤ c₂ := by omega
      subst hc1
      have b1 : (decide (0 = 0) && decide (c₂ = 0)) = false := by simp [hc2]
      have b2 : (decide (0 > 0) && decide (c₂ = 0)) = false := by simp
      have b3 : (decide (0 = 0) && decide (c₂ > 0)) = true := by simp; omega
      have hlp : lp_pair_q 0 c₂ p q pa pb
          = (if pa = 0 then B_right (c₂ - 1 + pb) p q 1 else 0)
            - (if pa = 0 && pb = 0 then B_diag (c₂ - 1) p q 1 else 0) := by
        unfold lp_pair_q; rw [b1, b2, b3]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : spatialOp 0 c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * I_mono p q s₁ s₂)
          = ∫ u in (0 : ℝ)..1, u ^ (c₂ - 1)
              * ((0 : ℝ) ^ pa * u ^ pb * I_mono p q 0 u - (0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u) := by
        unfold spatialOp; simp only [hc2, hc2', and_false, true_and, ↓reduceIte]
      rw [hsp, hlp]
      have hsub : (∫ u in (0 : ℝ)..1, u ^ (c₂ - 1)
            * ((0 : ℝ) ^ pa * u ^ pb * I_mono p q 0 u - (0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u))
          = (∫ u in (0 : ℝ)..1, u ^ (c₂ - 1) * ((0 : ℝ) ^ pa * u ^ pb * I_mono p q 0 u))
            - ∫ u in (0 : ℝ)..1, u ^ (c₂ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u) := by
        have hI : Continuous (fun s : ℝ × ℝ => I_mono p q s.1 s.2) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (f := fun (s : ℝ × ℝ) t => (1 - s.1 - t) ^ p * (1 - s.2 - t) ^ q)
            (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
        have f1 : Continuous (fun u : ℝ => u ^ (c₂ - 1) * ((0 : ℝ) ^ pa * u ^ pb * I_mono p q 0 u)) :=
          (continuous_id.pow _).mul ((continuous_const.mul (continuous_id.pow _)).mul
            (hI.comp (continuous_const.prodMk continuous_id)))
        have f2 : Continuous (fun u : ℝ => u ^ (c₂ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u)) :=
          (continuous_id.pow _).mul (continuous_const.mul (hI.comp (continuous_id.prodMk continuous_id)))
        rw [← intervalIntegral.integral_sub (f1.intervalIntegrable 0 1) (f2.intervalIntegrable 0 1)]
        exact intervalIntegral.integral_congr fun u _ => by ring
      rw [hsub, Rat.cast_sub]
      congr 1
      · by_cases hpa : pa = 0
        · subst hpa
          simp only [pow_zero, one_mul, ↓reduceIte]
          have heq : (∫ u in (0 : ℝ)..1, u ^ (c₂ - 1) * (u ^ pb * I_mono p q 0 u))
              = ∫ u in (0 : ℝ)..1, u ^ (c₂ - 1 + pb) * I_mono p q 0 u :=
            intervalIntegral.integral_congr fun u _ => by rw [pow_add]; ring
          rw [heq, int_B_right]
        · simp [hpa, zero_pow hpa]
      · by_cases hpa : pa = 0
        · by_cases hpb : pb = 0
          · subst hpa hpb
            simp only [pow_zero, one_mul, decide_true, Bool.and_self, ↓reduceIte]
            exact int_B_diag (c₂ - 1) p q
          · simp [hpa, hpb, zero_pow hpb]
        · simp [hpa, zero_pow hpa]
  · have hc1' : 1 ≤ c₁ := by omega
    by_cases hc2 : c₂ = 0
    · subst hc2
      have b1 : (decide (c₁ = 0) && decide (0 = 0)) = false := by simp [hc1]
      have b2 : (decide (c₁ > 0) && decide (0 = 0)) = true := by simp; omega
      have hlp : lp_pair_q c₁ 0 p q pa pb
          = (if pb = 0 then B_left (c₁ - 1 + pa) p q 1 else 0)
            - (if pa = 0 && pb = 0 then B_diag (c₁ - 1) p q 1 else 0) := by
        unfold lp_pair_q; rw [b1, b2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : spatialOp c₁ 0 (fun a b s₁ s₂ => a ^ pa * b ^ pb * I_mono p q s₁ s₂)
          = ∫ u in (0 : ℝ)..1, u ^ (c₁ - 1)
              * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q u 0 - (0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u) := by
        unfold spatialOp; simp only [hc1, hc1', false_and, true_and, ↓reduceIte]
      rw [hsp, hlp]
      have hsub : (∫ u in (0 : ℝ)..1, u ^ (c₁ - 1)
            * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q u 0 - (0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u))
          = (∫ u in (0 : ℝ)..1, u ^ (c₁ - 1) * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q u 0))
            - ∫ u in (0 : ℝ)..1, u ^ (c₁ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u) := by
        have hI : Continuous (fun s : ℝ × ℝ => I_mono p q s.1 s.2) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (f := fun (s : ℝ × ℝ) t => (1 - s.1 - t) ^ p * (1 - s.2 - t) ^ q)
            (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
        have f1 : Continuous (fun u : ℝ => u ^ (c₁ - 1) * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q u 0)) :=
          (continuous_id.pow _).mul (((continuous_id.pow _).mul continuous_const).mul
            (hI.comp (continuous_id.prodMk continuous_const)))
        have f2 : Continuous (fun u : ℝ => u ^ (c₁ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u)) :=
          (continuous_id.pow _).mul (continuous_const.mul (hI.comp (continuous_id.prodMk continuous_id)))
        rw [← intervalIntegral.integral_sub (f1.intervalIntegrable 0 1) (f2.intervalIntegrable 0 1)]
        exact intervalIntegral.integral_congr fun u _ => by ring
      rw [hsub, Rat.cast_sub]
      congr 1
      · by_cases hpb : pb = 0
        · subst hpb
          simp only [pow_zero, mul_one, ↓reduceIte]
          have heq : (∫ u in (0 : ℝ)..1, u ^ (c₁ - 1) * (u ^ pa * I_mono p q u 0))
              = ∫ u in (0 : ℝ)..1, u ^ (c₁ - 1 + pa) * I_mono p q u 0 :=
            intervalIntegral.integral_congr fun u _ => by rw [pow_add]; ring
          rw [heq, int_B_left]
        · simp [hpb, zero_pow hpb]
      · by_cases hpa : pa = 0
        · by_cases hpb : pb = 0
          · subst hpa hpb
            simp only [pow_zero, one_mul, decide_true, Bool.and_self, ↓reduceIte]
            exact int_B_diag (c₁ - 1) p q
          · simp [hpa, hpb, zero_pow hpb]
        · simp [hpa, zero_pow hpa]
    · have hc2' : 1 ≤ c₂ := by omega
      have b1 : (decide (c₁ = 0) && decide (c₂ = 0)) = false := by simp [hc1]
      have b2 : (decide (c₁ > 0) && decide (c₂ = 0)) = false := by simp [hc2]
      have b3 : (decide (c₁ = 0) && decide (c₂ > 0)) = false := by simp [hc1]
      have hlp : lp_pair_q c₁ c₂ p q pa pb
          = (B_A1 (c₁ - 1 + pa) (c₂ - 1 + pb) p q 1 + B_A2 (c₁ - 1 + pa) (c₂ - 1 + pb) p q 1)
            + (if pa = 0 && pb = 0 then B_B3 (c₁ - 1) (c₂ - 1) p q 1 else 0)
            - (if pb = 0 then B_B1 (c₁ - 1 + pa) (c₂ - 1) p q 1 else 0)
            - (if pa = 0 then B_B2 (c₁ - 1) (c₂ - 1 + pb) p q 1 else 0)
            + (if pa = 0 && pb = 0 then B_diag (c₁ + c₂ - 1) p q 1 else 0) := by
        unfold lp_pair_q; rw [b1, b2, b3]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * I_mono p q s₁ s₂)
          = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
              u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (u ^ pa * u' ^ pb * I_mono p q u u'))
            + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
                * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u')
                  - u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u'
                  - (0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u')))
            + (∫ u in (0 : ℝ)..1,
                (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u)) := by
        unfold spatialOp; simp only [hc1, hc2, and_false, false_and, ↓reduceIte]
      rw [hsp, hlp]
      have hI : Continuous (fun s : ℝ × ℝ => I_mono p q s.1 s.2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (s : ℝ × ℝ) t => (1 - s.1 - t) ^ p * (1 - s.2 - t) ^ q)
          (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
      have hT1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
            u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (u ^ pa * u' ^ pb * I_mono p q u u'))
          = ((B_A1 (c₁ - 1 + pa) (c₂ - 1 + pb) p q 1 : ℚ) : ℝ)
            + ((B_A2 (c₁ - 1 + pa) (c₂ - 1 + pb) p q 1 : ℚ) : ℝ) := by
        rw [← int_B_A12]
        refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun u' _ => ?_
        rw [pow_add, pow_add]; ring
      have hT2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
            u ^ (c₁ - 1) * u' ^ (c₂ - 1)
              * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u')
                - u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u'
                - (0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u')))
          = ((if pa = 0 && pb = 0 then B_B3 (c₁ - 1) (c₂ - 1) p q 1 else 0 : ℚ) : ℝ)
            - ((if pb = 0 then B_B1 (c₁ - 1 + pa) (c₂ - 1) p q 1 else 0 : ℚ) : ℝ)
            - ((if pa = 0 then B_B2 (c₁ - 1) (c₂ - 1 + pb) p q 1 else 0 : ℚ) : ℝ) := by
        have f1_in : Continuous (fun r : ℝ × ℝ => r.1 ^ (c₁ - 1) * r.2 ^ (c₂ - 1)
            * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (r.1 + r.2) (r.1 + r.2))) :=
          ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
            (continuous_const.mul (hI.comp ((continuous_fst.add continuous_snd).prodMk (continuous_fst.add continuous_snd))))
        have f2_in : Continuous (fun r : ℝ × ℝ => r.1 ^ (c₁ - 1) * r.2 ^ (c₂ - 1)
            * (r.1 ^ pa * (0 : ℝ) ^ pb * I_mono p q (r.1 + r.2) r.2)) :=
          ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
            ((((continuous_fst.pow _).mul continuous_const)).mul
              (hI.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd)))
        have f3_in : Continuous (fun r : ℝ × ℝ => r.1 ^ (c₁ - 1) * r.2 ^ (c₂ - 1)
            * ((0 : ℝ) ^ pa * r.2 ^ pb * I_mono p q r.1 (r.1 + r.2))) :=
          ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
            (((continuous_const.mul (continuous_snd.pow _))).mul
              (hI.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))))
        have f1_out : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u),
            u ^ (c₁ - 1) * u' ^ (c₂ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u'))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f1_in (continuous_const.sub continuous_id)
        have f2_out : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u),
            u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u')) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f2_in (continuous_const.sub continuous_id)
        have f3_out : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u),
            u ^ (c₁ - 1) * u' ^ (c₂ - 1) * ((0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u'))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f3_in (continuous_const.sub continuous_id)
        have hspl : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
              u ^ (c₁ - 1) * u' ^ (c₂ - 1)
                * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u')
                  - u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u'
                  - (0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u')))
            = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
                * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u')))
              - (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
                * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u'))
              - (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1)
                * ((0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u'))) := by
          have f12_out : Continuous (fun u : ℝ =>
              (∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u')))
              - (∫ u' in (0 : ℝ)..(1 - u), u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u'))) :=
            f1_out.sub f2_out
          rw [← intervalIntegral.integral_sub (f1_out.intervalIntegrable 0 1) (f2_out.intervalIntegrable 0 1),
            ← intervalIntegral.integral_sub (f12_out.intervalIntegrable 0 1) (f3_out.intervalIntegrable 0 1)]
          refine intervalIntegral.integral_congr fun u _ => ?_
          have mu : Continuous (fun u' : ℝ => (u, u')) := continuous_const.prodMk continuous_id
          have i1 : IntervalIntegrable (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1)
              * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u'))) volume 0 (1 - u) :=
            (f1_in.comp mu).intervalIntegrable 0 (1 - u)
          have i2 : IntervalIntegrable (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1)
              * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u')) volume 0 (1 - u) :=
            (f2_in.comp mu).intervalIntegrable 0 (1 - u)
          have i12 : IntervalIntegrable (fun u' : ℝ =>
              u ^ (c₁ - 1) * u' ^ (c₂ - 1) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') (u + u'))
              - u ^ (c₁ - 1) * u' ^ (c₂ - 1) * (u ^ pa * (0 : ℝ) ^ pb * I_mono p q (u + u') u')) volume 0 (1 - u) :=
            i1.sub i2
          have i3 : IntervalIntegrable (fun u' : ℝ => u ^ (c₁ - 1) * u' ^ (c₂ - 1)
              * ((0 : ℝ) ^ pa * u' ^ pb * I_mono p q u (u + u'))) volume 0 (1 - u) :=
            (f3_in.comp mu).intervalIntegrable 0 (1 - u)
          rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub i12 i3]
          exact intervalIntegral.integral_congr fun u' _ => by ring
        rw [hspl]
        congr 1
        · congr 1
          · by_cases hpa : pa = 0
            · by_cases hpb : pb = 0
              · subst hpa hpb
                simp only [pow_zero, one_mul, decide_true, Bool.and_self, ↓reduceIte]
                exact int_B_B3 (c₁ - 1) (c₂ - 1) p q
              · simp [hpa, hpb, zero_pow hpb]
            · simp [hpa, zero_pow hpa]
          · by_cases hpb : pb = 0
            · subst hpb
              simp only [pow_zero, mul_one, ↓reduceIte]
              rw [← int_B_B1 (c₁ - 1 + pa) (c₂ - 1) p q]
              refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun u' _ => ?_
              rw [pow_add]; ring
            · simp [hpb, zero_pow hpb]
        · by_cases hpa : pa = 0
          · subst hpa
            simp only [pow_zero, one_mul, ↓reduceIte]
            rw [← int_B_B2 (c₁ - 1) (c₂ - 1 + pb) p q]
            refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun u' _ => ?_
            rw [pow_add]; ring
          · simp [hpa, zero_pow hpa]
      have hT3 : (∫ u in (0 : ℝ)..1,
            (u * u ^ (c₁ - 1) * u ^ (c₂ - 1)) * ((0 : ℝ) ^ pa * (0 : ℝ) ^ pb * I_mono p q u u))
          = ((if pa = 0 && pb = 0 then B_diag (c₁ + c₂ - 1) p q 1 else 0 : ℚ) : ℝ) := by
        by_cases hpa : pa = 0
        · by_cases hpb : pb = 0
          · subst hpa hpb
            simp only [pow_zero, one_mul, decide_true, Bool.and_self, ↓reduceIte]
            rw [← int_B_diag (c₁ + c₂ - 1) p q]
            refine intervalIntegral.integral_congr fun u _ => ?_
            rw [← pow_succ', Nat.sub_add_cancel hc1', ← pow_add, show c₁ + (c₂ - 1) = c₁ + c₂ - 1 by omega]
          · simp [hpa, hpb, zero_pow hpb]
        · simp [hpa, zero_pow hpa]
      rw [hT1, hT2, hT3]
      simp only [Rat.cast_add, Rat.cast_sub]
      ring
private theorem leadPolyBilCoeff_eq_spatialOp {j₁ j₂ : ℕ} (c₁ c₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (r : Fin 5) :
    normDen j₁ c₁ * normDen j₂ c₂ * leadPolyBilCoeff r (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)
      = spatialOp c₁ c₂ (lpCoreCoeff r (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) := by
  have hcore_smul : ∀ (a b : ℝ) (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ),
      lpCoreCoeff r (a • P₁) (b • P₂) α₀ β₀ σ₁ σ₂
        = a * b * lpCoreCoeff r P₁ P₂ α₀ β₀ σ₁ σ₂ := by
    intro a b P₁ P₂ α₀ β₀ σ₁ σ₂
    have h00 : m00 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m00 P₁ P₂ σ₁ σ₂ := by
      unfold m00; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    have h10 : m10 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m10 P₁ P₂ σ₁ σ₂ := by
      unfold m10; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    have h01 : m01 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m01 P₁ P₂ σ₁ σ₂ := by
      unfold m01; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
    have h11 : m11 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m11 P₁ P₂ σ₁ σ₂ := by
      unfold m11; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
    have h02 : m02 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m02 P₁ P₂ σ₁ σ₂ := by
      unfold m02; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hpp : PPPoly (b • P₂) (1 - σ₂ - u) = b * PPPoly P₂ (1 - σ₂ - u) := by
        unfold PPPoly; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by simp
      simp only [derivative_smul, eval_smul, smul_eq_mul, hpp]; ring
    have h12 : m12 (a • P₁) (b • P₂) σ₁ σ₂ = a * b * m12 P₁ P₂ σ₁ σ₂ := by
      unfold m12; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hpp : PPPoly (b • P₂) (1 - σ₂ - u) = b * PPPoly P₂ (1 - σ₂ - u) := by
        unfold PPPoly; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by simp
      simp only [eval_smul, smul_eq_mul, hpp]; ring
    fin_cases r <;>
      (unfold lpCoreCoeff; dsimp only;
       (try rw [h00]); (try rw [h10]); (try rw [h01]); (try rw [h11]);
       (try rw [h02]); (try rw [h12]); ring)
  have hcore_zero_l : ∀ P₂ α₀ β₀ σ₁ σ₂, lpCoreCoeff r 0 P₂ α₀ β₀ σ₁ σ₂ = 0 := fun P₂ α₀ β₀ σ₁ σ₂ => by
    have h := hcore_smul 0 1 0 P₂ α₀ β₀ σ₁ σ₂
    simpa using h
  have hcore_zero_r : ∀ P₁ α₀ β₀ σ₁ σ₂, lpCoreCoeff r P₁ 0 α₀ β₀ σ₁ σ₂ = 0 := fun P₁ α₀ β₀ σ₁ σ₂ => by
    have h := hcore_smul 1 0 P₁ 0 α₀ β₀ σ₁ σ₂
    simpa using h
  have h1 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j₂ : ℝ) + 1 ≠ 0 := by positivity
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · subst hc1 hc2
      have htap1 : markedTapOf j₁ 0 = stdMonoTap j₁ hj₁ := by simp [markedTapOf, hj₁]
      have htap2 : markedTapOf j₂ 0 = stdMonoTap j₂ hj₂ := by simp [markedTapOf, hj₂]
      rw [htap1, htap2]
      unfold leadPolyBilCoeff stdMonoTap normDen spatialOp
      simp only [↓reduceIte, List.map_nil, List.sum_nil, add_zero, and_self]
      rw [hcore_smul]; field_simp [h1, h2]
    · have hc2' : 1 ≤ c₂ := by omega
      subst hc1
      have htap1 : markedTapOf j₁ 0 = stdMonoTap j₁ hj₁ := by simp [markedTapOf, hj₁]
      have htap2 : markedTapOf j₂ c₂ = markedMonoTap j₂ c₂ hj₂ hc2' := by simp [markedTapOf, hj₂, hc2']
      rw [htap1, htap2]
      unfold leadPolyBilCoeff stdMonoTap markedMonoTap normDen spatialOp lpUMCoeff
      simp only [hc2, hc2', and_false, true_and, ↓reduceIte,
        List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero, zero_add, hcore_zero_r,
        eval_pow, eval_X]
      simp_rw [hcore_smul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      field_simp [h1, h2]
  · have hc1' : 1 ≤ c₁ := by omega
    by_cases hc2 : c₂ = 0
    · subst hc2
      have htap1 : markedTapOf j₁ c₁ = markedMonoTap j₁ c₁ hj₁ hc1' := by simp [markedTapOf, hj₁, hc1']
      have htap2 : markedTapOf j₂ 0 = stdMonoTap j₂ hj₂ := by simp [markedTapOf, hj₂]
      rw [htap1, htap2]
      unfold leadPolyBilCoeff stdMonoTap markedMonoTap normDen spatialOp lpMUCoeff
      simp only [hc1, hc1', false_and, true_and, ↓reduceIte,
        List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero, zero_add, hcore_zero_l,
        eval_pow, eval_X]
      simp_rw [hcore_smul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      field_simp [h1, h2]
    · have hc2' : 1 ≤ c₂ := by omega
      have htap1 : markedTapOf j₁ c₁ = markedMonoTap j₁ c₁ hj₁ hc1' := by simp [markedTapOf, hj₁, hc1']
      have htap2 : markedTapOf j₂ c₂ = markedMonoTap j₂ c₂ hj₂ hc2' := by simp [markedTapOf, hj₂, hc2']
      rw [htap1, htap2]
      unfold leadPolyBilCoeff markedMonoTap normDen spatialOp lpMUCoeff lpUMCoeff lpMMCoeff
      simp only [hc1, hc2, and_false, false_and, ↓reduceIte,
        List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
        add_zero, zero_add, hcore_zero_l, hcore_zero_r, sub_self, mul_zero, intervalIntegral.integral_zero,
        eval_pow, eval_X]
      simp_rw [hcore_smul]
      set C : ℝ := 6 * ((j₁ : ℝ) + 1) * (6 * ((j₂ : ℝ) + 1))
      have hmul : ∀ x y z : ℝ, C * (x + y + z) = C * x + C * y + C * z := fun _ _ _ => by ring
      rw [hmul]
      congr 1
      · congr 1
        · rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u' _ => ?_
          dsimp only [C]; field_simp [h1, h2]
        · rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u' _ => ?_
          dsimp only [C]; field_simp [h1, h2]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        dsimp only [C]; field_simp [h1, h2]
private theorem leadPolyBilCoeff_markedTapOf {j₁ j₂ : ℕ} (c₁ c₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (r : Fin 5) :
    normDen j₁ c₁ * normDen j₂ c₂ * leadPolyBilCoeff r (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)
      = ((lp_hom_one_q r j₁ c₁ j₂ c₂ : ℚ) : ℝ) := by
  rw [leadPolyBilCoeff_eq_spatialOp c₁ c₂ hj₁ hj₂ r]
  have hS := fun p q pa pb => spatialOp_I_mono c₁ c₂ p q pa pb
  have hadd := fun {F G} hF hG => spatialOp_add c₁ c₂ (F := F) (G := G) hF hG
  have hcmul := fun k F => spatialOp_const_mul c₁ c₂ k F
  have hM0 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 0 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => ((j₁ * j₂ : ℕ) : ℝ) * (a ^ pa * b ^ pb * I_mono (j₁ - 1) (j₂ - 1) s₁ s₂) := by
      funext a b s₁ s₂; rw [m00_X_pow]; ring
    rw [heq, hcmul, hS]; simp [lp_mom_q]
  have hM1 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 1 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => (j₂ : ℝ) * (a ^ pa * b ^ pb * I_mono j₁ (j₂ - 1) s₁ s₂) := by
      funext a b s₁ s₂; rw [m10_X_pow]; ring
    rw [heq, hcmul, hS]; simp [lp_mom_q]
  have hM2 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 2 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => (j₁ : ℝ) * (a ^ pa * b ^ pb * I_mono (j₁ - 1) j₂ s₁ s₂) := by
      funext a b s₁ s₂; rw [m01_X_pow]; ring
    rw [heq, hcmul, hS]; simp [lp_mom_q]
  have hM3 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 3 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => a ^ pa * b ^ pb * I_mono j₁ j₂ s₁ s₂ := by
      funext a b s₁ s₂; rw [m11_X_pow]
    rw [heq, hS]; simp [lp_mom_q]
  have hM4 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 4 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => ((j₁ : ℝ) / ((j₂ + 1 : ℕ) : ℝ)) * (a ^ pa * b ^ pb * I_mono (j₁ - 1) (j₂ + 1) s₁ s₂) := by
      funext a b s₁ s₂; rw [m02_X_pow]; ring
    rw [heq, hcmul, hS]; simp [lp_mom_q]; ring
  have hM5 : ∀ pa pb, spatialOp c₁ c₂ (fun a b s₁ s₂ => a ^ pa * b ^ pb * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
      = ((lp_mom_q 5 j₁ c₁ j₂ c₂ pa pb : ℚ) : ℝ) := fun pa pb => by
    have heq : (fun a b s₁ s₂ => a ^ pa * b ^ pb * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
        = fun a b s₁ s₂ => (1 / ((j₂ + 1 : ℕ) : ℝ)) * (a ^ pa * b ^ pb * I_mono j₁ (j₂ + 1) s₁ s₂) := by
      funext a b s₁ s₂; rw [m12_X_pow]; ring
    rw [heq, hcmul, hS]; simp [lp_mom_q]; ring
  have cM0 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m00 _ _).comp continuous_snd)
  have cM1 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m10 _ _).comp continuous_snd)
  have cM2 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m01 _ _).comp continuous_snd)
  have cM3 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m11 _ _).comp continuous_snd)
  have cM4 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m02 _ _).comp continuous_snd)
  have cM5 : ∀ pa pb, Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ pa * q.1.2 ^ pb * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) q.2.1 q.2.2) :=
    fun pa pb => (((continuous_fst.comp continuous_fst).pow pa).mul ((continuous_snd.comp continuous_fst).pow pb)).mul ((TPL.continuous_m12 _ _).comp continuous_snd)
  fin_cases r
  ·
    change spatialOp c₁ c₂ (lpCoreCoeff 0 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) = ((lp_hom_one_q 0 j₁ c₁ j₂ c₂ : ℚ) : ℝ)
    have heq : lpCoreCoeff 0 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)
        = fun a b s₁ s₂ => (1 / 8 : ℝ) * (a ^ 0 * b ^ 0 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂) := by
      funext a b s₁ s₂; unfold lpCoreCoeff; dsimp only; ring
    rw [heq, hcmul, hM0]; unfold lp_hom_one_q; dsimp only; push_cast; ring
  ·
    change spatialOp c₁ c₂ (lpCoreCoeff 1 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) = ((lp_hom_one_q 1 j₁ c₁ j₂ c₂ : ℚ) : ℝ)
    have heq : lpCoreCoeff 1 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)
        = fun a b s₁ s₂ =>
            ((1 / 6 : ℝ) * (a ^ 0 * b ^ 1 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
            + (-(1 / 3 : ℝ)) * (a ^ 1 * b ^ 0 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + ((-(1 / 6 : ℝ)) * (a ^ 0 * b ^ 0 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
            + (1 / 3 : ℝ) * (a ^ 0 * b ^ 0 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)) := by
      funext a b s₁ s₂; unfold lpCoreCoeff; dsimp only; ring
    rw [heq, hadd (Continuous.add (continuous_const.mul (cM0 0 1)) (continuous_const.mul (cM0 1 0)))
        (Continuous.add (continuous_const.mul (cM2 0 0)) (continuous_const.mul (cM1 0 0))),
      hadd (continuous_const.mul (cM0 0 1)) (continuous_const.mul (cM0 1 0)),
      hadd (continuous_const.mul (cM2 0 0)) (continuous_const.mul (cM1 0 0)),
      hcmul, hcmul, hcmul, hcmul, hM0, hM0, hM2, hM1]
    unfold lp_hom_one_q; dsimp only; push_cast; ring
  ·
    change spatialOp c₁ c₂ (lpCoreCoeff 2 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) = ((lp_hom_one_q 2 j₁ c₁ j₂ c₂ : ℚ) : ℝ)
    have heq : lpCoreCoeff 2 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)
        = fun a b s₁ s₂ =>
            (((1 / 4 : ℝ) * (a ^ 2 * b ^ 0 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 4 : ℝ)) * (a ^ 0 * b ^ 2 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + (3 / 2 : ℝ) * (a ^ 0 * b ^ 1 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + ((-(1 / 2 : ℝ)) * (a ^ 0 * b ^ 0 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 2 : ℝ)) * (a ^ 1 * b ^ 0 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)) := by
      funext a b s₁ s₂; unfold lpCoreCoeff; dsimp only; ring
    rw [heq,
      hadd (Continuous.add (Continuous.add (continuous_const.mul (cM0 2 0)) (continuous_const.mul (cM0 0 2)))
          (continuous_const.mul (cM2 0 1)))
        (Continuous.add (continuous_const.mul (cM4 0 0)) (continuous_const.mul (cM1 1 0))),
      hadd (Continuous.add (continuous_const.mul (cM0 2 0)) (continuous_const.mul (cM0 0 2)))
        (continuous_const.mul (cM2 0 1)),
      hadd (continuous_const.mul (cM0 2 0)) (continuous_const.mul (cM0 0 2)),
      hadd (continuous_const.mul (cM4 0 0)) (continuous_const.mul (cM1 1 0)),
      hcmul, hcmul, hcmul, hcmul, hcmul, hM0, hM0, hM2, hM4, hM1]
    unfold lp_hom_one_q; dsimp only; push_cast; ring
  ·
    change spatialOp c₁ c₂ (lpCoreCoeff 3 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) = ((lp_hom_one_q 3 j₁ c₁ j₂ c₂ : ℚ) : ℝ)
    have cSmul : ∀ (k : ℝ) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, Continuous F → Continuous (fun q => k * F q) :=
      fun _ _ h => continuous_const.mul h
    have c1 := (cSmul (-(1 / 2 : ℝ)) (cM0 2 1)).add (cSmul (-(1 / 2 : ℝ)) (cM2 0 2))
    have c2 := (cSmul (-2 : ℝ) (cM2 1 1)).add (cSmul (1 / 2 : ℝ) (cM2 2 0))
    have c3 := ((cSmul (1 : ℝ) (cM4 0 1)).add (cSmul (1 : ℝ) (cM4 1 0))).add (cSmul (1 : ℝ) (cM1 1 1))
    have c4 := ((cSmul (2 : ℝ) (cM3 0 1)).add (cSmul (-1 : ℝ) (cM3 1 0))).add (cSmul (-1 : ℝ) (cM5 0 0))
    have heq : lpCoreCoeff 3 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)
        = fun a b s₁ s₂ =>
            ((((-(1 / 2 : ℝ)) * (a ^ 2 * b ^ 1 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 2 : ℝ)) * (a ^ 0 * b ^ 2 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + ((-2 : ℝ) * (a ^ 1 * b ^ 1 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 / 2 : ℝ) * (a ^ 2 * b ^ 0 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)))
            + (((1 : ℝ) * (a ^ 0 * b ^ 1 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 : ℝ) * (a ^ 1 * b ^ 0 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + (1 : ℝ) * (a ^ 1 * b ^ 1 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)))
            + (((2 : ℝ) * (a ^ 0 * b ^ 1 * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-1 : ℝ) * (a ^ 1 * b ^ 0 * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + (-1 : ℝ) * (a ^ 0 * b ^ 0 * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)) := by
      funext a b s₁ s₂; unfold lpCoreCoeff; dsimp only; ring
    rw [heq,
      hadd ((c1.add c2).add c3) c4,
      hadd (c1.add c2) c3,
      hadd c1 c2,
      hadd (cSmul (-(1 / 2 : ℝ)) (cM0 2 1)) (cSmul (-(1 / 2 : ℝ)) (cM2 0 2)),
      hadd (cSmul (-2 : ℝ) (cM2 1 1)) (cSmul (1 / 2 : ℝ) (cM2 2 0)),
      hadd ((cSmul (1 : ℝ) (cM4 0 1)).add (cSmul (1 : ℝ) (cM4 1 0))) (cSmul (1 : ℝ) (cM1 1 1)),
      hadd (cSmul (1 : ℝ) (cM4 0 1)) (cSmul (1 : ℝ) (cM4 1 0)),
      hadd ((cSmul (2 : ℝ) (cM3 0 1)).add (cSmul (-1 : ℝ) (cM3 1 0))) (cSmul (-1 : ℝ) (cM5 0 0)),
      hadd (cSmul (2 : ℝ) (cM3 0 1)) (cSmul (-1 : ℝ) (cM3 1 0))]
    simp only [hcmul, hM0, hM1, hM2, hM3, hM4, hM5]
    unfold lp_hom_one_q; dsimp only; push_cast; ring
  ·
    change spatialOp c₁ c₂ (lpCoreCoeff 4 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)) = ((lp_hom_one_q 4 j₁ c₁ j₂ c₂ : ℚ) : ℝ)
    have cSmul : ∀ (k : ℝ) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, Continuous F → Continuous (fun q => k * F q) :=
      fun _ _ h => continuous_const.mul h
    have a1 := (cSmul (1 / 24 : ℝ) (cM0 0 4)).add (cSmul (-(1 / 6 : ℝ)) (cM0 1 3))
    have a2 := (cSmul (1 / 4 : ℝ) (cM0 2 2)).add (cSmul (1 / 3 : ℝ) (cM0 3 1))
    have aA := (a1.add a2).add (cSmul (-(1 / 24 : ℝ)) (cM0 4 0))
    have b1 := (cSmul (-(1 / 3 : ℝ)) (cM2 0 3)).add (cSmul (1 : ℝ) (cM2 1 2))
    have b2 := (cSmul (1 / 2 : ℝ) (cM2 2 1)).add (cSmul (-(1 / 3 : ℝ)) (cM2 3 0))
    have bB := b1.add b2
    have d1 := ((cSmul (1 / 2 : ℝ) (cM4 0 2)).add (cSmul (-1 : ℝ) (cM4 1 1))).add (cSmul (-(1 / 2 : ℝ)) (cM4 2 0))
    have e1 := (cSmul (1 / 6 : ℝ) (cM1 0 3)).add (cSmul (-(1 / 2 : ℝ)) (cM1 1 2))
    have e2 := (cSmul (-1 : ℝ) (cM1 2 1)).add (cSmul (1 / 6 : ℝ) (cM1 3 0))
    have de := d1.add (e1.add e2)
    have f1 := ((cSmul (-1 : ℝ) (cM3 0 2)).add (cSmul (-1 : ℝ) (cM3 1 1))).add (cSmul (1 : ℝ) (cM3 2 0))
    have g1 := (cSmul (1 : ℝ) (cM5 0 1)).add (cSmul (1 : ℝ) (cM5 1 0))
    have fg := f1.add g1
    have heq : lpCoreCoeff 4 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂)
        = fun a b s₁ s₂ =>
            ((((((1 / 24 : ℝ) * (a ^ 0 * b ^ 4 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 6 : ℝ)) * (a ^ 1 * b ^ 3 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + ((1 / 4 : ℝ) * (a ^ 2 * b ^ 2 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 / 3 : ℝ) * (a ^ 3 * b ^ 1 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)))
              + (-(1 / 24 : ℝ)) * (a ^ 4 * b ^ 0 * m00 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + (((-(1 / 3 : ℝ)) * (a ^ 0 * b ^ 3 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 : ℝ) * (a ^ 1 * b ^ 2 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + ((1 / 2 : ℝ) * (a ^ 2 * b ^ 1 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 3 : ℝ)) * (a ^ 3 * b ^ 0 * m01 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))))
            + ((((1 / 2 : ℝ) * (a ^ 0 * b ^ 2 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-1 : ℝ) * (a ^ 1 * b ^ 1 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + (-(1 / 2 : ℝ)) * (a ^ 2 * b ^ 0 * m02 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + (((1 / 6 : ℝ) * (a ^ 0 * b ^ 3 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-(1 / 2 : ℝ)) * (a ^ 1 * b ^ 2 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + ((-1 : ℝ) * (a ^ 2 * b ^ 1 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 / 6 : ℝ) * (a ^ 3 * b ^ 0 * m10 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)))))
            + ((((-1 : ℝ) * (a ^ 0 * b ^ 2 * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (-1 : ℝ) * (a ^ 1 * b ^ 1 * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
              + (1 : ℝ) * (a ^ 2 * b ^ 0 * m11 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))
            + ((1 : ℝ) * (a ^ 0 * b ^ 1 * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂)
              + (1 : ℝ) * (a ^ 1 * b ^ 0 * m12 (Polynomial.X ^ j₁) (Polynomial.X ^ j₂) s₁ s₂))) := by
      funext a b s₁ s₂; unfold lpCoreCoeff; dsimp only; ring
    rw [heq,
      hadd ((aA.add bB).add de) fg,
      hadd (aA.add bB) de,
      hadd aA bB,
      hadd (a1.add a2) (cSmul (-(1 / 24 : ℝ)) (cM0 4 0)),
      hadd a1 a2,
      hadd (cSmul (1 / 24 : ℝ) (cM0 0 4)) (cSmul (-(1 / 6 : ℝ)) (cM0 1 3)),
      hadd (cSmul (1 / 4 : ℝ) (cM0 2 2)) (cSmul (1 / 3 : ℝ) (cM0 3 1)),
      hadd b1 b2,
      hadd (cSmul (-(1 / 3 : ℝ)) (cM2 0 3)) (cSmul (1 : ℝ) (cM2 1 2)),
      hadd (cSmul (1 / 2 : ℝ) (cM2 2 1)) (cSmul (-(1 / 3 : ℝ)) (cM2 3 0)),
      hadd d1 (e1.add e2),
      hadd ((cSmul (1 / 2 : ℝ) (cM4 0 2)).add (cSmul (-1 : ℝ) (cM4 1 1))) (cSmul (-(1 / 2 : ℝ)) (cM4 2 0)),
      hadd (cSmul (1 / 2 : ℝ) (cM4 0 2)) (cSmul (-1 : ℝ) (cM4 1 1)),
      hadd e1 e2,
      hadd (cSmul (1 / 6 : ℝ) (cM1 0 3)) (cSmul (-(1 / 2 : ℝ)) (cM1 1 2)),
      hadd (cSmul (-1 : ℝ) (cM1 2 1)) (cSmul (1 / 6 : ℝ) (cM1 3 0)),
      hadd f1 g1,
      hadd ((cSmul (-1 : ℝ) (cM3 0 2)).add (cSmul (-1 : ℝ) (cM3 1 1))) (cSmul (1 : ℝ) (cM3 2 0)),
      hadd (cSmul (-1 : ℝ) (cM3 0 2)) (cSmul (-1 : ℝ) (cM3 1 1)),
      hadd (cSmul (1 : ℝ) (cM5 0 1)) (cSmul (1 : ℝ) (cM5 1 0))]
    simp only [hcmul, hM0, hM1, hM2, hM3, hM4, hM5]
    unfold lp_hom_one_q; dsimp only; push_cast; ring
theorem c2PolarCoeff_markedTapOf {j₁ j₂ : ℕ} (c₁ c₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (r : Fin 5) :
    normDen j₁ c₁ * normDen j₂ c₂ * c2PolarCoeff r (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)
      = ((BHB_hom r j₁ c₁ j₂ c₂ : ℚ) : ℝ) := by
  have hM := cMMarkedBilCoeff_markedTapOf c₁ c₂ hj₁ hj₂ r
  have hP12 := leadPolyBilCoeff_markedTapOf c₁ c₂ hj₁ hj₂ r
  have hP21 := leadPolyBilCoeff_markedTapOf c₂ c₁ hj₂ hj₁ r
  unfold c2PolarCoeff BHB_hom
  rw [mul_sub, hM, mul_add, hP12, mul_comm (normDen j₁ c₁) (normDen j₂ c₂), hP21]
  simp only [Rat.cast_sub, Rat.cast_add]
theorem Q_bhb_real_eq_BHB_hom {j₁ c₁ j₂ c₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (θ : ℝ) :
    Q_bhb_real j₁ c₁ j₂ c₂ θ
      = ((BHB_hom 0 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ - 1)
      + ((BHB_hom 1 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂)
      + ((BHB_hom 2 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 1)
      + ((BHB_hom 3 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 2)
      + ((BHB_hom 4 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 3) := by
  rw [Q_bhb_real_poly hj₁ hj₂ θ]
  dsimp only
  have h0 := c2PolarCoeff_markedTapOf c₁ c₂ hj₁ hj₂ 0
  have h1 := c2PolarCoeff_markedTapOf c₁ c₂ hj₁ hj₂ 1
  have h2 := c2PolarCoeff_markedTapOf c₁ c₂ hj₁ hj₂ 2
  have h3 := c2PolarCoeff_markedTapOf c₁ c₂ hj₁ hj₂ 3
  have h4 := c2PolarCoeff_markedTapOf c₁ c₂ hj₁ hj₂ 4
  unfold normDen at h0 h1 h2 h3 h4
  set A : ℝ := (if c₁ = 0 then (j₁ : ℝ) + 1 else 6 * ((j₁ : ℝ) + 1))
      * (if c₂ = 0 then (j₂ : ℝ) + 1 else 6 * ((j₂ : ℝ) + 1))
  calc A * (c2PolarCoeff 0 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ - 1)
          + c2PolarCoeff 1 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂)
          + c2PolarCoeff 2 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 1)
          + c2PolarCoeff 3 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 2)
          + c2PolarCoeff 4 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 3))
      = (A * c2PolarCoeff 0 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)) * θ ^ (j₁ + c₁ + j₂ + c₂ - 1)
        + (A * c2PolarCoeff 1 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)) * θ ^ (j₁ + c₁ + j₂ + c₂)
        + (A * c2PolarCoeff 2 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)) * θ ^ (j₁ + c₁ + j₂ + c₂ + 1)
        + (A * c2PolarCoeff 3 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)) * θ ^ (j₁ + c₁ + j₂ + c₂ + 2)
        + (A * c2PolarCoeff 4 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂)) * θ ^ (j₁ + c₁ + j₂ + c₂ + 3) := by ring
    _ = _ := by rw [h0, h1, h2, h3, h4]
def Q_marked_real (j₁ c₁ j₂ c₂ : ℕ) (θ : ℝ) : ℝ :=
  ((Q_hom 0 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ - 1)
  + ((Q_hom 1 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂)
  + ((Q_hom 2 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 1)
  + ((Q_hom 3 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 2)
  + ((Q_hom 4 j₁ c₁ j₂ c₂ : ℚ) : ℝ) * θ ^ (j₁ + c₁ + j₂ + c₂ + 3)
theorem continuous_Q_marked_real (j₁ c₁ j₂ c₂ : ℕ) :
    Continuous (fun θ => Q_marked_real j₁ c₁ j₂ c₂ θ) := by
  unfold Q_marked_real; fun_prop
theorem Q_marked_real_eq_rat {j₁ c₁ j₂ c₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (th : ℚ) :
    Q_marked_real j₁ c₁ j₂ c₂ (th : ℝ) = ((Q_marked j₁ c₁ j₂ c₂ th : ℚ) : ℝ) := by
  rw [Q_marked_eq_hom hj₁ hj₂ th]
  unfold Q_marked_real
  simp only [Rat.cast_add, Rat.cast_mul, qpow_cast]
def basis15Spec (i : Fin 15) : DetectorSpec :=
  let p := basis15[i.val]!
  if p.2 = 0 then .std p.1 else .mk1 p.1 p.2
theorem basis15Spec_valid (i : Fin 15) : specValid (basis15Spec i) := by
  fin_cases i <;> simp [basis15Spec, basis15, markedSpecs9, specValid]
theorem basis15Spec_J (i : Fin 15) : specJ (basis15Spec i) = (basis15[i.val]!).1 := by
  fin_cases i <;> rfl
theorem basis15Spec_C (i : Fin 15) : specC (basis15Spec i) = (basis15[i.val]!).2 := by
  fin_cases i <;> rfl
private theorem basis15_j_pos' (i : Fin 15) : 1 ≤ (basis15[i.val]!).1 := by
  fin_cases i <;> decide
theorem Q_bhb_real_eq_Q_marked_basis15 (a b : Fin 15) (θ : ℝ) :
    Q_bhb_real (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 θ
      = Q_marked_real (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 θ := by
  rw [Q_bhb_real_eq_BHB_hom (basis15_j_pos' a) (basis15_j_pos' b) θ]
  unfold Q_marked_real
  rw [BHB_hom_eq_Q_hom_basis15 a b 0, BHB_hom_eq_Q_hom_basis15 a b 1,
    BHB_hom_eq_Q_hom_basis15 a b 2, BHB_hom_eq_Q_hom_basis15 a b 3,
    BHB_hom_eq_Q_hom_basis15 a b 4]
theorem Q_bhb_real_half_eq_G15 (a b : Fin 15) :
    Q_bhb_real (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 (1 / 2)
      = ((G15 a b : ℚ) : ℝ) := by
  rw [Q_bhb_real_eq_Q_marked_basis15 a b (1 / 2)]
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [← hhalf, Q_marked_real_eq_rat (basis15_j_pos' a) (basis15_j_pos' b) (1 / 2)]
  rfl
theorem Q_spec_real_eq_Q_marked_basis15 (a b : Fin 15) {θ : ℝ} (hθ : θ ≠ 0) :
    Q_spec_real (basis15Spec a) (basis15Spec b) θ
      = specFactor (basis15Spec a) θ * specFactor (basis15Spec b) θ
          * Q_marked_real (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 θ := by
  rw [Q_spec_real_eq_factor_mul_Q_bhb _ _ (basis15Spec_valid a) (basis15Spec_valid b) hθ,
    basis15Spec_J a, basis15Spec_C a, basis15Spec_J b, basis15Spec_C b,
    Q_bhb_real_eq_Q_marked_basis15 a b θ]
theorem Q_spec_real_half_eq_G15 (a b : Fin 15) :
    Q_spec_real (basis15Spec a) (basis15Spec b) (1 / 2)
      = specFactor (basis15Spec a) (1 / 2) * specFactor (basis15Spec b) (1 / 2)
          * ((G15 a b : ℚ) : ℝ) := by
  rw [Q_spec_real_eq_Q_marked_basis15 a b (by norm_num)]
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [← hhalf, Q_marked_real_eq_rat (basis15_j_pos' a) (basis15_j_pos' b) (1 / 2)]
  rfl
private theorem sumFin_cast {n : ℕ} (f : Fin n → ℚ) :
    ((sumFin f : ℚ) : ℝ) = ∑ k : Fin n, ((f k : ℚ) : ℝ) := by
  unfold sumFin
  rw [sumRange_cast]
  have h1 : (∑ k : Fin n, ((f k : ℚ) : ℝ))
      = ∑ k : Fin n, ((if h : k.val < n then f ⟨k.val, h⟩ else 0 : ℚ) : ℝ) :=
    Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => ((if h : k < n then f ⟨k, h⟩ else 0 : ℚ) : ℝ)) n]
private theorem L15_real_transpose_inj (x : Fin 15 → ℝ)
    (hx : ∀ k : Fin 15, ∑ i : Fin 15, ((L15 i k : ℚ) : ℝ) * x i = 0) :
    ∀ i : Fin 15, x i = 0 := by
  have key : ∀ m : ℕ, ∀ i : Fin 15, 14 - i.val ≤ m → x i = 0 := by
    intro m
    induction m with
    | zero =>
      intro i hm
      have hsum := hx i
      rw [Finset.sum_eq_single i] at hsum
      · rw [L15_diag_one i] at hsum; simpa using hsum
      · intro j _ hne
        have hlt : j.val < i.val := by have := j.isLt; have := i.isLt; omega
        rw [L15_upper_zero j i hlt]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    | succ m ih =>
      intro i hm
      have hsum := hx i
      rw [Finset.sum_eq_single i] at hsum
      · rw [L15_diag_one i] at hsum; simpa using hsum
      · intro j _ hne
        by_cases hlt : j.val < i.val
        · rw [L15_upper_zero j i hlt]; simp
        · have hgt : i.val < j.val := by
            have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
          rw [ih j (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
  intro i
  exact key (14 - i.val) i le_rfl
theorem G15_real_posDef :
    (Matrix.of fun i j : Fin 15 => ((G15 i j : ℚ) : ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · simp only [Matrix.of_apply, star_trivial]
    have hsym : G15 j i = G15 i j := by
      unfold G15 Q_marked; dsimp only; rw [Rat.add_comm]
    rw [hsym]
  · set y : Fin 15 → ℝ := fun k => ∑ i : Fin 15, ((L15 i k : ℚ) : ℝ) * x i
    have hquad : dotProduct (star x) (Matrix.mulVec (Matrix.of fun i j : Fin 15 => ((G15 i j : ℚ) : ℝ)) x)
        = ∑ k : Fin 15, ((d15 k : ℚ) : ℝ) * y k ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      have hG : ∀ i j : Fin 15, ((G15 i j : ℚ) : ℝ)
          = ∑ k : Fin 15, ((L15 i k : ℚ) : ℝ) * ((d15 k : ℚ) : ℝ) * ((L15 j k : ℚ) : ℝ) := fun i j => by
        rw [G15_eq_ldlt i j, sumFin_cast]
        refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
      calc ∑ i : Fin 15, ∑ j : Fin 15, x i * (((G15 i j : ℚ) : ℝ) * x j)
          = ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 15,
              ((d15 k : ℚ) : ℝ) * ((((L15 i k : ℚ) : ℝ) * x i) * (((L15 j k : ℚ) : ℝ) * x j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hG i j, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin 15, ∑ k : Fin 15, ∑ j : Fin 15,
              ((d15 k : ℚ) : ℝ) * ((((L15 i k : ℚ) : ℝ) * x i) * (((L15 j k : ℚ) : ℝ) * x j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 15, ∑ i : Fin 15, ∑ j : Fin 15,
              ((d15 k : ℚ) : ℝ) * ((((L15 i k : ℚ) : ℝ) * x i) * (((L15 j k : ℚ) : ℝ) * x j)) :=
            Finset.sum_comm
        _ = ∑ k : Fin 15, ((d15 k : ℚ) : ℝ) * y k ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [y]
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    rw [hquad]
    have hy_ne : ∃ k : Fin 15, y k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext (L15_real_transpose_inj x hall))
    obtain ⟨k₀, hk₀⟩ := hy_ne
    refine Finset.sum_pos' (fun k _ => mul_nonneg (by exact_mod_cast (d15_pos k).le) (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (by exact_mod_cast d15_pos k₀) (sq_pos_of_ne_zero hk₀)⟩
theorem G15_bhb_real_posDef :
    (Matrix.of fun i j : Fin 15 =>
      Q_bhb_real (basis15[i.val]!).1 (basis15[i.val]!).2
        (basis15[j.val]!).1 (basis15[j.val]!).2 (1 / 2)).PosDef := by
  have heq : (Matrix.of fun i j : Fin 15 =>
        Q_bhb_real (basis15[i.val]!).1 (basis15[i.val]!).2 (basis15[j.val]!).1 (basis15[j.val]!).2 (1 / 2))
      = Matrix.of fun i j : Fin 15 => ((G15 i j : ℚ) : ℝ) := by
    ext i j; exact Q_bhb_real_half_eq_G15 i j
  rw [heq]
  exact G15_real_posDef
theorem G15_spec_real_posDef :
    (Matrix.of fun i j : Fin 15 => Q_spec_real (basis15Spec i) (basis15Spec j) (1 / 2)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hpd := Matrix.posDef_iff_dotProduct_mulVec.mp G15_real_posDef
  have hfac_ne : ∀ i : Fin 15, specFactor (basis15Spec i) (1 / 2) ≠ 0 := fun i => by
    unfold specFactor
    cases basis15Spec i <;> positivity
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · simp only [Matrix.of_apply, star_trivial, Q_spec_real_half_eq_G15]
    have hsym : G15 j i = G15 i j := by unfold G15 Q_marked; dsimp only; rw [Rat.add_comm]
    rw [hsym]; ring
  · set z : Fin 15 → ℝ := fun i => specFactor (basis15Spec i) (1 / 2) * x i
    have hz : z ≠ 0 := by
      intro hz0
      apply hx
      funext i
      have hi : specFactor (basis15Spec i) (1 / 2) * x i = 0 := congrFun hz0 i
      exact (mul_eq_zero.mp hi).resolve_left (hfac_ne i)
    have hquad : dotProduct (star x)
          (Matrix.mulVec (Matrix.of fun i j : Fin 15 => Q_spec_real (basis15Spec i) (basis15Spec j) (1 / 2)) x)
        = dotProduct (star z) (Matrix.mulVec (Matrix.of fun i j : Fin 15 => ((G15 i j : ℚ) : ℝ)) z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
        Q_spec_real_half_eq_G15, z]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    exact hpd.2 hz
theorem marked_mixed_limit_uncond_RH (hRH : RiemannHypothesis) (w : BHB.Weight)
    {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ' : ψ < 1)
    (A : Distinct67.Word) (hA : A.Regular) (hlen : A.len ≤ 1) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (markedDetectorMono j c θ T z * star (A.eval ψ T z)).re)
      (DeltaG (monoTapPoly j θ) (Polynomial.X ^ c) θ ψ A.kern) :=
  marked_mixed_limit_mono hRH w hj hc hθ hθ' hψ hψ'
    (Q_spec_real (.mk1 j c) (.mk1 j c) θ)
    (marked_gram_limit_spec hRH w (.mk1 j c) (.mk1 j c) ⟨hj, hc⟩ ⟨hj, hc⟩ hθ hθ')
    A hA hlen
theorem detectorSpec_mixed_limit_uncond_RH (hRH : RiemannHypothesis) (w : BHB.Weight)
    (spec : DetectorSpec) (hs : specValid spec)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ' : ψ < 1)
    (A : Distinct67.Word) (hA : A.Regular) (hlen : A.len ≤ 1) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (detectorSpec spec θ T z * star (A.eval ψ T z)).re)
      (DeltaSpec spec θ ψ A.kern) := by
  cases spec with
  | std j =>
    have hj : 1 ≤ j := hs
    exact Distinct67.WPD.delta_limit hRH w (Polynomial.X ^ j)
      (by simp [zero_pow (show j ≠ 0 by omega)]) hθ hθ' hψ hψ' A hA hlen
  | mk1 j c =>
    exact marked_mixed_limit_uncond_RH hRH w hs.1 hs.2 hθ hθ' hψ hψ' A hA hlen
end Distinct67.MarkedGram
end
end Src_SoundMarkedGram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
