/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51j
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 800000 in
theorem scu_setup_aux {θ' θ₁ h : ℝ} (hθ0 : 0 < θ') (hθ'₁ : θ' < θ₁) (hθ₁ : θ₁ < 1 / 2) (hh : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (A B : ℕ)
    {T : ℝ} {R' : ℕ} (hR'def : R' = max R 1) {Mb Cb C₀ Kd T₁ : ℝ}
    (hMbdef : Mb = |M| + 1) (hCbdef : Cb = Mb * |C₀| * Kd * (3240 * π) + 3)
    (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hT₁3 : 3 ≤ T₁)
    (hcT : CondN h R M T (a T)) (hTT₁ : T₁ ≤ T) (hTe : Real.exp Cb ≤ T) (hTh : 2 * π ≤ T ^ (1 - h))
    (hTc : (2:ℝ) ≤ T ^ ((θ₁ - θ') / (2 * R')))
    (g r q : ℕ) (ψ : DirichletCharacter ℂ q) (hg : 1 ≤ g) (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hqA : (q:ℝ) ≤ Real.log T ^ A) (hcap : ((g * r * q : ℕ) : ℝ) ≤ T ^ θ') (hψ : ψ.IsPrimitive) :
    (0 < Real.log T) ∧ (3 ≤ Real.log T) ∧ (Cb ≤ Real.log T) ∧ (0 < Mb) ∧
    (ψ ≠ 1) ∧ ((g:ℝ) ≤ T ^ θ') ∧ ((g:ℝ) ≤ T) ∧ (((r * g : ℕ):ℝ) ≤ T) ∧ ((q:ℝ) * r ≤ T) ∧
    ((2:ℝ) ≤ (q:ℝ) * r) ∧ (0 < (q:ℝ) * r * T / (2 * π)) ∧ ((q:ℝ) * r * T / (2 * π) ≤ (q:ℝ) * r * T) ∧
    ((q:ℝ) * r * T / (2 * π) ≤ T ^ 2) ∧ (T / π ≤ (q:ℝ) * r * T / (2 * π)) ∧ (T ^ h ≤ (q:ℝ) * r * T / (2 * π)) ∧
    (T ^ h ≤ T) ∧ (T ^ h ≤ (⌊T⌋₊ : ℝ)) ∧ ((⌊T⌋₊ : ℝ) ≤ T) ∧
    (T ^ ((θ₁ - θ') / (2 * R')) ≤ (⌈T ^ ((θ₁ - θ') / (2 * R'))⌉₊ : ℝ)) ∧
    (1 ≤ ⌈T ^ ((θ₁ - θ') / (2 * R'))⌉₊) ∧ ((⌈T ^ ((θ₁ - θ') / (2 * R'))⌉₊ : ℝ) ≤ T ^ ((θ₁ - θ') / R')) ∧
    (T ^ (((θ₁ - θ') / (2 * R')) / 2) ≤ Real.sqrt (⌈T ^ ((θ₁ - θ') / (2 * R'))⌉₊ : ℝ)) ∧
    (1 ≤ T ^ (((θ₁ - θ') / (2 * R')) / 2)) ∧ (0 ≤ M) ∧
    (∀ n : ℕ, |(fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) n| ≤ Mb) ∧
    ((fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) 0 = 0) ∧
    (∀ m : ℕ, 1 ≤ m → (∀ t, 0 ≤ t → |(fun m : ℕ => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0) m t| ≤ M) ∧
      eVariationOn ((fun m : ℕ => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0) m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * (fun m : ℕ => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0) m (un T p)) := by
  classical
  have hR'1 : 1 ≤ R' := by rw [hR'def]; exact le_max_right _ _
  have hRR : R ≤ R' := by rw [hR'def]; exact le_max_left _ _
  have hR'0 : (0 : ℝ) < R' := by exact_mod_cast hR'1
  set c := (θ₁ - θ') / (2 * R') with hcdef
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have hMb0 : 0 < Mb := by rw [hMbdef]; positivity
  have hT3 : 3 ≤ T := hT₁3.trans hTT₁
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hLdef
  have hLC : Cb ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hT0]; exact hTe
  have hL3 : 3 ≤ L := by
    have : 0 ≤ Mb * |C₀| * Kd * (3240 * π) := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  have hθ'1 : θ' ≤ 1 := by linarith
  have hθT : T ^ θ' ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1.le hθ'1).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ' := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h' : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h' : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr2 : (2:ℝ) ≤ (q:ℝ)*r := by
    have : 2 ≤ q * r := (show 2 ≤ q from hq).trans (Nat.le_mul_of_pos_right q hr)
    exact_mod_cast this
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hπ : 0 < 2 * π := by positivity
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hT0.le])
  have hTS : T / π ≤ S := by
    rw [hSdef, div_le_div_iff₀ (by positivity) hπ]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hqr2) hT0.le) Real.pi_pos.le]
  have hTh' : T ^ h * (2 * π) ≤ T := by
    have he : T ^ h * T ^ (1 - h) = T := by rw [← Real.rpow_add hT0]; norm_num
    calc T ^ h * (2 * π) ≤ T ^ h * T ^ (1 - h) := mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = T := he
  have hThS : T ^ h ≤ S := by
    have : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact this.trans ((div_le_div_of_nonneg_left hT0.le (by positivity)
      (by linarith [Real.pi_pos])).trans hTS)
  have hThT : T ^ h ≤ T := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact h2.trans (div_le_self hT0.le (by linarith [Real.pi_gt_three]))
  set N := ⌊T⌋₊ with hNdef
  have hN : T ^ h ≤ (N : ℝ) := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    have h3 : T / (2 * π) ≤ T - 1 := by
      rw [div_le_iff₀ hπ]; nlinarith [Real.pi_gt_three]
    exact h2.trans (h3.trans (Nat.sub_one_lt_floor T).le)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT0.le
  set Z := ⌈T ^ c⌉₊ with hZdef
  have hZc : T ^ c ≤ (Z : ℝ) := Nat.le_ceil _
  have hZ1 : 1 ≤ Z := by
    have : (1 : ℝ) ≤ Z := by linarith
    exact_mod_cast this
  have hZ2 : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R') := by
    have hc2 : (θ₁ - θ') / R' = c + c := by rw [hcdef]; field_simp; ring
    rw [hc2, Real.rpow_add hT0]
    have h1 : (Z : ℝ) ≤ T ^ c + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hT0.le c)).le
    have h2 : T ^ c + 1 ≤ T ^ c * T ^ c := by nlinarith [hTc]
    linarith
  have hsqZ : T ^ (c / 2) ≤ Real.sqrt Z := by
    rw [show T ^ (c / 2) = Real.sqrt (T ^ c) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hZc
  have hTc2 : 1 ≤ T ^ (c / 2) := Real.one_le_rpow hT1.le (by linarith)
  set v : ℕ → ℝ := fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0 with hvdef
  have hM0 : 0 ≤ M := by
    have h1 := hcT.bdd 1
    rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hab : ∀ n, |a T n| ≤ |M| := by
    intro n
    by_cases han : a T n = 0
    · rw [han, abs_zero]; exact abs_nonneg _
    obtain ⟨hn1, hnT, -⟩ := hcT.supp n han
    have hp : ∀ p ∈ n.primeFactors, 0 ≤ un T p ∧ un T p ≤ 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL0.le, ?_⟩
      rw [un, div_le_one hL0]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) ((Nat.cast_le.mpr hpn).trans (hnT.trans hThT))
    have h0 : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p h => (hp p h).1
    have h1 : ∏ p ∈ n.primeFactors, un T p ≤ 1 :=
      Finset.prod_le_one₀ (fun p h => (hp p h).1) fun p h => (hp p h).2
    calc |a T n| ≤ M * ∏ p ∈ n.primeFactors, un T p := hcT.bdd n
      _ ≤ |M| * 1 := mul_le_mul (le_abs_self M) h1 h0 (abs_nonneg _)
      _ = |M| := mul_one _
  have hv0 : v 0 = 0 := by
    simp only [hvdef]; rw [if_neg (by push_cast; exact not_lt.mpr (Real.rpow_nonneg hT0.le _))]
  have hvb : ∀ n, |v n| ≤ Mb := by
    intro n; simp only [hvdef]; split_ifs
    · exact (hab n).trans (by linarith)
    · simp; linarith
  let Wt : ℕ → ℝ → ℝ := fun m => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0
  have hWt : ∀ m, 1 ≤ m → (∀ t, 0 ≤ t → |Wt m t| ≤ M) ∧
      eVariationOn (Wt m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * Wt m (un T p) := by
    intro m hm
    have hs := Classical.choose_spec (hcT.bv m hm)
    simp only [Wt, dif_pos hm]
    exact hs
  exact ⟨hL0, hL3, hLC, hMb0, hχ, hgθ, hgT, hrgT, hqr, hqr2, hS, hS₁, hS₂, hTS, hThS, hThT, hN, hNT, hZc, hZ1, hZ2, hsqZ, hTc2, hM0, hvb, hv0, hWt⟩
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
