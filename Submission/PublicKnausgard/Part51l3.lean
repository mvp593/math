/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51l2
section Src_Distinct67_WPD_Asm_Build
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace Asm
theorem poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ 1 (fun x => P.eval x) := by
  rw [show (fun x => P.eval x) = fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i from
    funext fun x => Polynomial.eval_eq_sum_range x]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
def molData (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : LowBand.Data where
  P := fun x => P.eval x
  f := fun _ => 0
  θ := θ
  s₀ := θ
  hP := poly_contDiff P
  hf := contDiff_const
  hθ := hθ
  hθ' := hθ'
  hs := hθ
  hs' := hθ'
theorem un_mem {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    0 ≤ un T k ∧ un T k ≤ θ := by
  have hL := Real.log_pos hT
  obtain ⟨hk1, hkT⟩ := BHB.Arith.Asm.mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨div_nonneg (Real.log_natCast_nonneg k) hL.le, ?_⟩
  rw [un, div_le_iff₀ hL]
  have := Real.log_le_log hk0 hkT
  rwa [Real.log_rpow (by linarith)] at this
theorem molCoef_eq_b (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 < T)
    {k : ℕ} (hk : k ∈ Krange θ T) : molCoef P θ T k = (molData P hθ hθ').b T k := by
  obtain ⟨h0, h1⟩ := un_mem hθ hT hk
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hT0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  show (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) =
    (ArithmeticFunction.moebius k : ℝ) * P.eval (Real.log (ymol θ T / k) / Real.log (ymol θ T))
  rw [Ptilde, if_pos ⟨h0, h1⟩]
  congr 2
  rw [ymol, Real.log_div (Real.rpow_pos_of_pos hT0 _).ne' hk0.ne', Real.log_rpow hT0, un]
  field_simp
theorem molCoef_eq_zero (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∉ Krange θ T) : molCoef P θ T k = 0 := by
  unfold molCoef
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · have hkT : T ^ θ < k := by
      by_contra hle
      push Not at hle
      exact hk (Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor (by simpa [ymol] using hle)⟩)
    have hL := Real.log_pos hT
    have hT0 : 0 < T := by linarith
    have hu : θ < un T k := by
      rw [un, lt_div_iff₀ hL]
      have := Real.log_lt_log (Real.rpow_pos_of_pos hT0 _) hkT
      rwa [Real.log_rpow hT0] at this
    rw [Ptilde, if_neg (fun h => by linarith [h.2]), mul_zero]
theorem prod_un_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    0 ≤ ∏ p ∈ n.primeFactors, un T p ∧ ∏ p ∈ n.primeFactors, un T p ≤ 1 := by
  have hL := Real.log_pos hT
  have hp : ∀ p ∈ n.primeFactors, 0 ≤ un T p ∧ un T p ≤ 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL.le, ?_⟩
    rw [un, div_le_one hL]
    exact Real.log_le_log (by exact_mod_cast hpp.pos) ((Nat.cast_le.mpr hpn).trans hnT)
  exact ⟨Finset.prod_nonneg fun p h => (hp p h).1, Finset.prod_le_one₀ (fun p h => (hp p h).1) fun p h => (hp p h).2⟩
open Classical in
def supp (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (len : ℝ) (side : ℝ → ℕ → Prop) (T : ℝ) : Finset ℕ :=
  (Krange len T).filter fun n => CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ side T n
open Classical in
def coef (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (len : ℝ) (side : ℝ → ℕ → Prop) (T : ℝ) (n : ℕ) : ℝ :=
  if n ∈ supp h R M a len side T then a T n else 0
open Classical in
def numData (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1) (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (len : ℝ) (hl0 : 0 < len) (hl1 : len < 1) (side : ℝ → ℕ → Prop) : NData where
  L := molData P hθ hθ'
  hPb := hPb
  S := supp h R M a len side
  v := coef h R M a len side
  h := len
  hh := hl0
  hh₁ := hl1
  hS := fun T _ => Finset.filter_subset _ _
  hv := fun T n hn => by unfold coef; rw [if_neg hn]
  M := |M|
  hM := by
    refine ⟨abs_nonneg _, fun T hT n => ?_⟩
    unfold coef
    split_ifs with hn
    · have hmem := Finset.mem_filter.mp hn
      have hT1 : 1 < T := by linarith
      have hn1 := BHB.Red.one_le_of_mem_Krange hmem.1
      have hnT : (n : ℝ) ≤ T := (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
        ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))
      obtain ⟨h0, h1⟩ := prod_un_le hT1 hn1 hnT
      calc |a T n| ≤ M * ∏ p ∈ n.primeFactors, un T p := hmem.2.1.bdd n
        _ ≤ |M| * ∏ p ∈ n.primeFactors, un T p := mul_le_mul_of_nonneg_right (le_abs_self M) h0
        _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |M| := mul_one _
    · simp
  hτ := by
    refine ⟨R, 2 ^ R, fun T hT n hn => ?_⟩
    have hmem := Finset.mem_filter.mp hn
    have hT1 : 1 < T := by linarith
    have hnT : (n : ℝ) ≤ T := (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))
    exact Flat.card_divisors_le hT (BHB.Red.one_le_of_mem_Krange hmem.1) hnT hmem.2.2.2.1
  hsum := by
    refine ⟨|M| * Flat.Cflat, 2, fun T hT => ?_⟩
    have hT1 : 1 < T := by linarith
    refine Flat.flat_bound hT _ _ M (fun n hn => ?_) (fun n hn => ?_)
    · have hmem := Finset.mem_filter.mp hn
      exact ⟨BHB.Red.one_le_of_mem_Krange hmem.1, (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
        ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))⟩
    · have hmem := Finset.mem_filter.mp hn
      unfold coef
      rw [if_pos hn]
      exact hmem.2.1.bdd n
end Asm
end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Build
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
