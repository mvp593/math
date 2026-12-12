/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part22
section Src_BHB_Arith_Reduce
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
namespace Reduce
theorem abs_rmean_le_one (k u : ℕ) : |rmean k u| ≤ 1 := by
  unfold rmean
  rw [abs_div]
  by_cases h0 : Nat.totient (k / Nat.gcd k u) = 0
  · rw [h0]; simp
  · have h1 : (1 : ℝ) ≤ (Nat.totient (k / Nat.gcd k u) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have h2 : |(ArithmeticFunction.moebius (k / Nat.gcd k u) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k / Nat.gcd k u))
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (Nat.totient (k / Nat.gcd k u) : ℝ))]
    exact div_le_one_of_le₀ (h2.trans h1) (by linarith)
theorem norm_cdev_le (k : ℕ) (s : ℤ) (u : ℕ) : ‖cdev k s u‖ ≤ 2 := by
  unfold cdev
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_e, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_rmean_le_one k u]
theorem DB_abs_const {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : DB s |B| a := by
  intro n
  refine le_trans (h n) ?_
  have h1 := dtau_nonneg s n
  have h2 : 0 ≤ 1 + Real.log n := by
    have := Real.log_natCast_nonneg n
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg h2 s)) h1
end Reduce
theorem summable_Dev (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun u : ℕ =>
      ‖(a u : ℂ) * (cdev k s u * (w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))‖ := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < 2 * π / (k * T) := by positivity
  have hsum := (DB.summable_decay ha hc).mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun u => norm_nonneg _) (fun u => ?_) hsum
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := Reduce.norm_cdev_le k s u
  have h2 := hC ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T))
  have hsabs : |(s : ℝ)| = 1 := by
    rcases hs with rfl | rfl <;> simp
  have h3 : |(s : ℝ) * (2 * π * ((u : ℝ) / k) / T)| = 2 * π / (k * T) * u := by
    rw [abs_mul, hsabs, one_mul, abs_of_nonneg (by positivity)]
    field_simp
  rw [h3] at h2
  have h4 : 0 ≤ C / (1 + 2 * π / (k * T) * u) ^ 2 := by positivity
  calc |a u| * (‖cdev k s u‖ * |w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T))|)
      ≤ |a u| * (2 * (C / (1 + 2 * π / (k * T) * u) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    _ = 2 * C * (|a u| / (1 + 2 * π / (k * T) * u) ^ 2) := by ring
def DevG (h : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : ℤ) (g : ℕ) : ℂ :=
  ∑' m : ℕ, if Nat.Coprime m (k / g) then
    (a (g * m) : ℂ) * (cdev k s (g * m) *
      (h ((s : ℝ) * (2 * π * ((m : ℝ) / ((k / g : ℕ) : ℝ)) / T)) : ℂ)) else 0
theorem Dev_eq_sum_DevG (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Dev w.h T a k s = ∑ g ∈ k.divisors, DevG w.h T a k s g := by
  have hk0 : k ≠ 0 := by omega
  have hsum : Summable (fun u : ℕ =>
      (a u : ℂ) * (cdev k s u * (w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))) :=
    (summable_Dev w ha hk hT hs).of_norm
  set f : ℕ → ℂ := fun u =>
    (a u : ℂ) * (cdev k s u * (w.h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) with hf
  have h1 : ∀ u, f u = ∑ g ∈ k.divisors, if Nat.gcd u k = g then f u else 0 := by
    intro u
    rw [Finset.sum_ite_eq, if_pos (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u k, hk0⟩)]
  have hsg : ∀ g ∈ k.divisors, Summable (fun u => if Nat.gcd u k = g then f u else 0) := by
    intro g _
    have h := hsum.indicator {u : ℕ | Nat.gcd u k = g}
    refine h.congr fun u => ?_
    simp [Set.indicator]
  have hDev : Dev w.h T a k s = ∑' u : ℕ, f u := rfl
  rw [hDev, tsum_congr h1, Summable.tsum_finsetSum hsg]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, zero_mul]))
  have hK0 : K ≠ 0 := fun h => hk0 (by rw [h, mul_zero])
  have hinj : Function.Injective (fun m : ℕ => g * m) :=
    fun m m' h => Nat.eq_of_mul_eq_mul_left hg0 h
  have hsupp : Function.support (fun u => if Nat.gcd u (g * K) = g then f u else 0)
      ⊆ Set.range (fun m : ℕ => g * m) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases h : Nat.gcd u (g * K) = g
    · obtain ⟨m, hm⟩ : g ∣ u := h ▸ Nat.gcd_dvd_left u (g * K)
      exact ⟨m, hm.symm⟩
    · rw [if_neg h] at hu
      exact absurd rfl hu
  rw [← hinj.tsum_eq hsupp]
  unfold DevG
  rw [Nat.mul_div_cancel_left K hg0]
  refine tsum_congr fun m => ?_
  have hiff : Nat.gcd (g * m) (g * K) = g ↔ Nat.Coprime m K := by
    rw [Nat.gcd_mul_left, Nat.Coprime]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [h, mul_one])
    · intro h
      rw [h, mul_one]
  by_cases hc : Nat.Coprime m K
  · rw [if_pos (hiff.mpr hc), if_pos hc, hf]
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
    have : ((g * m : ℕ) : ℝ) / ((g * K : ℕ) : ℝ) = (m : ℝ) / (K : ℝ) := by
      push_cast
      field_simp
    simp only [this]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
open scoped Classical in
theorem DevG_eq (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k g K : ℕ} [NeZero K]
    (hk : g * K = k) (hg : 1 ≤ g) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    DevG w.h T a k s g = (1 / (Nat.totient K : ℂ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
        gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s : ℤ) : ZMod K) *
          TW0 (hside w.h s) (rd a g 1) (2 * π / ((K : ℝ) * T)) χ := by
  subst hk
  have hg0 : 0 < g := hg
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hH := adm_hside w hs
  have hb : DB s₀ (|B| * ((1 + Real.log g) ^ s₀ * dtau s₀ g)) (rd a g 1) :=
    DB.rd (Reduce.DB_abs_const ha) (abs_nonneg B) hg 1
  have hc : 0 < 2 * π / ((K : ℝ) * T) := by positivity
  unfold DevG
  rw [Nat.mul_div_cancel_left K hg0]
  have hterm : ∀ m : ℕ, (if Nat.Coprime m K then
      (a (g * m) : ℂ) * (cdev (g * K) s (g * m) *
        (w.h ((s : ℝ) * (2 * π * ((m : ℝ) / ((K : ℕ) : ℝ)) / T)) : ℂ)) else 0)
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
          ((1 / (Nat.totient K : ℂ)) * (gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s : ℤ) : ZMod K))) *
            ((rd a g 1 m : ℂ) * χ (m : ZMod K) *
              (hside w.h s (2 * π / ((K : ℝ) * T) * m) : ℂ)) := by
    intro m
    have hrd : rd a g 1 m = a (g * m) := by
      unfold rd
      rw [if_pos (Nat.coprime_one_right m)]
    have harg : (s : ℝ) * (2 * π * ((m : ℝ) / ((K : ℕ) : ℝ)) / T)
        = (s : ℝ) * (2 * π / ((K : ℝ) * T) * m) := by ring
    by_cases hm : Nat.Coprime m K
    · rw [if_pos hm, cdev_eq_sum_char rfl hg hm hs, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hrd]
      unfold hside
      rw [harg]
      push_cast
      rw [map_mul]
      ring
    · rw [if_neg hm]
      symm
      refine Finset.sum_eq_zero fun χ _ => ?_
      have h0 : χ (m : ZMod K) = 0 :=
        MulChar.map_nonunit χ (fun h => hm ((ZMod.isUnit_iff_coprime m K).mp h))
      rw [h0]
      ring
  rw [tsum_congr hterm, Summable.tsum_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun χ _ => ?_
    rw [tsum_mul_left]
    unfold TW0
    ring
  · intro χ _
    exact ((summable_TW0 hH hb hc χ).of_norm).mul_left _
theorem TW0_eq_primitive (H : ℝ → ℝ) (a : ℕ → ℝ) (g : ℕ) (c : ℝ) (K : ℕ) [NeZero K]
    (χ : DirichletCharacter ℂ K) :
    TW0 H (rd a g 1) c χ = TW0 H (rd a g (K / χ.conductor)) c χ.primitiveCharacter := by
  unfold TW0
  refine tsum_congr fun m => ?_
  rw [char_eq_primitive K χ m]
  have hq : χ.conductor ∣ K := DirichletCharacter.conductor_dvd_level χ
  unfold rd
  rw [if_pos (Nat.coprime_one_right m)]
  by_cases h1 : Nat.Coprime m (K / χ.conductor)
  · by_cases h2 : Nat.Coprime m χ.conductor
    · have h3 : Nat.Coprime m K := by
        rw [← Nat.mul_div_cancel' hq]
        exact Nat.Coprime.mul_right h2 h1
      rw [if_pos h3, if_pos h1]
    · have h3 : ¬ Nat.Coprime m K := fun h => h2 (Nat.Coprime.coprime_dvd_right hq h)
      have h4 : χ.primitiveCharacter (m : ZMod χ.conductor) = 0 :=
        MulChar.map_nonunit _ (fun h => h2 ((ZMod.isUnit_iff_coprime m _).mp h))
      rw [if_neg h3, h4]
      simp
  · have h3 : ¬ Nat.Coprime m K :=
      fun h => h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hq) h)
    rw [if_neg h3, if_neg h1]
    simp
open scoped Classical in
theorem norm_Dev_le (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ‖Dev w.h T a k s‖ ≤ ∑ g ∈ k.divisors, ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
      (Real.sqrt q / (Nat.totient (k / g) : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖TW0 (hside w.h s) (rd a g (k / g / q))
            (2 * π / ((q : ℝ) * ((k / g / q : ℕ) : ℝ) * T)) ψ‖ := by
  have hk0 : k ≠ 0 := by omega
  rw [Dev_eq_sum_DevG w ha hk hT hs]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun g hg => ?_)
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, zero_mul]))
  have hK0 : K ≠ 0 := fun h => hk0 (by rw [h, mul_zero])
  have : NeZero K := ⟨hK0⟩
  rw [Nat.mul_div_cancel_left K hg0, DevG_eq w ha rfl hg0 hT hs, norm_mul]
  have hnorm : ‖(1 / (Nat.totient K : ℂ))‖ = 1 / (Nat.totient K : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnorm]
  have hR : ∑ q ∈ K.divisors.filter (fun q => 1 < q),
      (Real.sqrt q / (Nat.totient K : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖TW0 (hside w.h s) (rd a g (K / q))
            (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖
      = (1 / (Nat.totient K : ℝ)) * ∑ q ∈ K.divisors.filter (fun q => 1 < q),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Real.sqrt q * ‖TW0 (hside w.h s) (rd a g (K / q))
            (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [hR]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (sum_char_le_sum_primitive K
    (fun q ψ => Real.sqrt q * ‖TW0 (hside w.h s) (rd a g (K / q))
      (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖) (fun q ψ => by positivity))
  refine Finset.sum_le_sum fun χ _ => ?_
  have hq : χ.conductor ∣ K := DirichletCharacter.conductor_dvd_level χ
  have hcast : (χ.conductor : ℝ) * ((K / χ.conductor : ℕ) : ℝ) = (K : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hq]
  have h1 : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
    have h := norm_gaussSum_le_sqrt_conductor K χ⁻¹
    rwa [DirichletCharacter.conductor_inv] at h
  have h2 : ‖χ ((s : ℤ) : ZMod K)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  rw [norm_mul, norm_mul, TW0_eq_primitive]
  simp only [hcast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ ((s : ℤ) : ZMod K)‖
      ≤ Real.sqrt χ.conductor * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt χ.conductor := mul_one _
namespace Reduce
theorem sum_Icc_sum_divisors (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F k d
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), F (d * m) d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 / x.2⟩) (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩, hk0⟩ := hx
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, zero_mul]))
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, mul_zero]))
    rw [Nat.mul_div_cancel_left m hd0]
    refine ⟨⟨hd0, le_trans (Nat.le_mul_of_pos_right d hm0) hkN⟩, hm0, ?_⟩
    rw [Nat.le_div_iff_mul_le hd0, mul_comm]
    exact hkN
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hd1, hdN⟩, hm1, hmN⟩ := hx
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm] at hmN
    exact ⟨⟨Nat.mul_pos (by omega) (by omega), hmN⟩, Dvd.intro m rfl,
      (Nat.mul_pos (by omega) (by omega)).ne'⟩
  · rintro ⟨k, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨-, hdk, -⟩ := hx
    simp only [Nat.mul_div_cancel' hdk]
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    obtain ⟨⟨hd1, -⟩, -⟩ := hx
    simp only [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  · rintro ⟨k, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨-, hdk, -⟩ := hx
    simp only [Nat.mul_div_cancel' hdk]
theorem rpow_neg_three_halves {q : ℝ} (hq : 0 < q) :
    q ^ (-(3 / 2 : ℝ)) = Real.sqrt q / q ^ 2 := by
  rw [Real.rpow_neg hq.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have h2 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  field_simp
  nlinarith [h1]
theorem triple_sum_le (Y : ℕ) (D : ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (hS : ∀ g r q, 0 ≤ S g r q)
    (hD : ∀ k ∈ Finset.Icc 1 Y, D k ≤ ∑ g ∈ k.divisors,
      ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
        (Real.sqrt q / (Nat.totient (k / g) : ℝ)) * S g (k / g / q) q) :
    ∑ k ∈ Finset.Icc 1 Y, (1 / (k : ℝ)) * D k
      ≤ ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
        (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
            (((q : ℝ) / (Nat.totient q : ℝ)) * S g r q) := by
  have hA : ∑ k ∈ Finset.Icc 1 Y, (1 / (k : ℝ)) * D k
      ≤ ∑ k ∈ Finset.Icc 1 Y, ∑ g ∈ k.divisors, (1 / (k : ℝ)) *
          ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
            (Real.sqrt q / (Nat.totient (k / g) : ℝ)) * S g (k / g / q) q := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hD k hk) (by positivity)
  refine le_trans hA ?_
  rw [sum_Icc_sum_divisors Y (fun (k g : ℕ) => (1 / (k : ℝ)) *
    ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
      (Real.sqrt q / (Nat.totient (k / g) : ℝ)) * S g (k / g / q) q)]
  refine Finset.sum_le_sum fun g hg => ?_
  have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg1
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ → ℕ → ℝ, F2 = fun K r =>
      if 1 < K / r then (1 / ((g * K : ℕ) : ℝ)) *
        ((Real.sqrt ((K / r : ℕ) : ℝ) / (Nat.totient K : ℝ)) * S g (K / (K / r)) (K / r))
      else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun r =>
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) * S g r q) := ⟨_, rfl⟩
  have hG0 : ∀ r, 0 ≤ G r := by
    intro r
    rw [hG]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => ?_)
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _)
      (mul_nonneg (by positivity) (hS g r q))
  calc ∑ K ∈ Finset.Icc 1 (Y / g), (fun (k g : ℕ) => (1 / (k : ℝ)) *
        ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
          (Real.sqrt q / (Nat.totient (k / g) : ℝ)) * S g (k / g / q) q) (g * K) g
      = ∑ K ∈ Finset.Icc 1 (Y / g), ∑ r ∈ K.divisors, F2 K r := by
        refine Finset.sum_congr rfl fun K _ => ?_
        simp only []
        rw [Nat.mul_div_cancel_left K hg1, Finset.mul_sum, Finset.sum_filter, hF2]
        exact (Nat.sum_div_divisors K (fun q => if 1 < q then (1 / ((g * K : ℕ) : ℝ)) *
          ((Real.sqrt (q : ℝ) / (Nat.totient K : ℝ)) * S g (K / q) q) else 0)).symm
    _ = ∑ r ∈ Finset.Icc 1 (Y / g), ∑ q ∈ Finset.Icc 1 (Y / g / r), F2 (r * q) r :=
        sum_Icc_sum_divisors (Y / g) F2
    _ ≤ ∑ r ∈ Finset.Icc 1 (Y / g), G r := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
        have hφr : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
        have hfil : (Finset.Icc 1 (Y / g / r)).filter (fun q => 1 < q)
            = Finset.Icc 2 (Y / (g * r)) := by
          rw [Nat.div_div_eq_div_mul]
          ext q
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        have hGr : G r = ∑ q ∈ Finset.Icc 1 (Y / g / r), if 1 < q then
            (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) * ((q : ℝ) ^ (-(3 / 2 : ℝ)) *
              (((q : ℝ) / (Nat.totient q : ℝ)) * S g r q)) else 0 := by
          rw [← Finset.sum_filter, hfil, hG, ← Finset.mul_sum]
        rw [hGr]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        rw [hF2]
        simp only []
        rw [Nat.mul_div_cancel_left q hr1]
        by_cases hq2 : 1 < q
        · rw [if_pos hq2, if_pos hq2, Nat.mul_div_cancel r hq1]
          have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
          have hφq : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
          have hφ : (Nat.totient r : ℝ) * (Nat.totient q : ℝ) ≤ (Nat.totient (r * q) : ℝ) := by
            exact_mod_cast Nat.totient_super_multiplicative r q
          have hφrq : (0 : ℝ) < (Nat.totient (r * q) : ℝ) := lt_of_lt_of_le (mul_pos hφr hφq) hφ
          have hsq : (0 : ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg _
          have hL : (1 / ((g * (r * q) : ℕ) : ℝ)) *
              ((Real.sqrt (q : ℝ) / (Nat.totient (r * q) : ℝ)) * S g r q)
              = (Real.sqrt q * S g r q / ((g : ℝ) * r * q)) * (1 / (Nat.totient (r * q) : ℝ)) := by
            push_cast
            field_simp
          have hR : (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) * ((q : ℝ) ^ (-(3 / 2 : ℝ)) *
              (((q : ℝ) / (Nat.totient q : ℝ)) * S g r q))
              = (Real.sqrt q * S g r q / ((g : ℝ) * r * q)) *
                (1 / ((Nat.totient r : ℝ) * (Nat.totient q : ℝ))) := by
            rw [rpow_neg_three_halves hqR]
            field_simp
          rw [hL, hR]
          refine mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (mul_pos hφr hφq) hφ) ?_
          exact div_nonneg (mul_nonneg hsq (hS g r q)) (by positivity)
        · rw [if_neg hq2, if_neg hq2]
    _ ≤ ∑ r ∈ Finset.Icc 1 Y, G r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hG0 r)
        exact Finset.Icc_subset_Icc le_rfl (Nat.div_le_self Y g)
    _ = _ := by rw [hG]
end Reduce
open scoped Classical in
theorem DevSum_le_triple (w : Weight) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {θ T : ℝ}
    (hT : 1 ≤ T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    DevSum w.h θ T a s ≤ ∑ g ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, ∑ r ∈ Finset.Icc 1 ⌊T ^ θ⌋₊,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
              ‖TW0 (hside w.h s) (rd a g r) (2 * π / (q * r * T)) ψ‖) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  unfold DevSum Krange ymol
  exact Reduce.triple_sum_le ⌊T ^ θ⌋₊ (fun k => ‖Dev w.h T a k s‖)
    (fun g r q => ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun ψ => ψ.IsPrimitive),
      ‖TW0 (hside w.h s) (rd a g r) (2 * π / ((q : ℝ) * (r : ℝ) * T)) ψ‖)
    (fun g r q => Finset.sum_nonneg fun ψ _ => norm_nonneg _)
    (fun k hk => norm_Dev_le w ha (Finset.mem_Icc.mp hk).1 hT0 hs)
end BHB.Arith
end
end Src_BHB_Arith_Reduce
section Src_BHB_Arith_TypeI
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
namespace TypeIAux
theorem abel_discrete (c F : ℕ → ℂ) (N₀ : ℕ) : ∀ N : ℕ, N₀ + 1 ≤ N →
    ∑ x ∈ Finset.Ioc N₀ N, c x * F x
      = (∑ x ∈ Finset.Ioc N₀ N, c x) * F N
        - ∑ x ∈ Finset.Ico (N₀ + 1) N, (∑ y ∈ Finset.Ioc N₀ x, c y) * (F (x + 1) - F x) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : N₀ ≤ N := by omega
    rw [Finset.sum_Ioc_succ_top h1, Finset.sum_Ioc_succ_top h1, Finset.sum_Ico_succ_top hN, ih]
    ring
theorem abel_partial {q : ℕ} (ψ : DirichletCharacter ℂ q) {P : ℝ}
    (hP : ∀ a b : ℕ, ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ ≤ P)
    {f f' : ℝ → ℝ} {X₁ : ℝ}
    (hf : ∀ t, X₁ ≤ t → HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Ici X₁))
    (hint : IntegrableOn f' (Set.Ioi X₁)) (N : ℕ) (hN : ⌊X₁⌋₊ + 1 ≤ N) :
    ‖∑ x ∈ Finset.Ioc ⌊X₁⌋₊ N, ψ (x : ZMod q) * (f x : ℂ)‖
      ≤ P * |f N| + P * ∫ t in Set.Ioi X₁, |f' t| := by
  set N₀ := ⌊X₁⌋₊ with hN₀
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0 0)
  have hlt : X₁ < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one X₁
  rw [abel_discrete (fun x => ψ (x : ZMod q)) (fun x => (f x : ℂ)) N₀ N hN]
  have hii : ∀ a b : ℝ, X₁ ≤ a → a ≤ b → IntervalIntegrable f' volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable (hf'.mono ?_)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact le_trans ha ht.1
  have hstep : ∀ x ∈ Finset.Ico (N₀ + 1) N,
      ‖(∑ y ∈ Finset.Ioc N₀ x, ψ (y : ZMod q)) * (((f ((x + 1 : ℕ) : ℝ) : ℝ) : ℂ) - (f x : ℂ))‖
        ≤ P * ∫ t in (x : ℝ)..((x + 1 : ℕ) : ℝ), |f' t| := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hx1 : X₁ ≤ (x : ℝ) := by
      have : ((N₀ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx.1
      push_cast at this
      linarith
    have hx2 : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hftc : ∫ t in (x : ℝ)..((x + 1 : ℕ) : ℝ), f' t = f ((x + 1 : ℕ) : ℝ) - f x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hf t ?_) (hii _ _ hx1 hx2)
      rw [Set.uIcc_of_le hx2] at ht
      exact le_trans hx1 ht.1
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← hftc]
    exact mul_le_mul (hP _ _) (intervalIntegral.abs_integral_le_integral_abs hx2) (abs_nonneg _) hP0
  have hsum : ∑ x ∈ Finset.Ico (N₀ + 1) N, ∫ t in (x : ℝ)..((x + 1 : ℕ) : ℝ), |f' t|
      ≤ ∫ t in Set.Ioi X₁, |f' t| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) hN]
    · have hle : ((N₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_set hint.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
      refine LE.le.eventuallyLE ?_
      intro t ht
      have : X₁ < ((N₀ + 1 : ℕ) : ℝ) := by push_cast; exact hlt
      exact lt_trans this ht.1
    · intro k hk
      have hk1 : X₁ ≤ (k : ℝ) := by
        have : ((N₀ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
        push_cast at this
        linarith
      exact (hii _ _ hk1 (by push_cast; linarith)).abs
  calc ‖(∑ x ∈ Finset.Ioc N₀ N, ψ (x : ZMod q)) * (f N : ℂ)
        - ∑ x ∈ Finset.Ico (N₀ + 1) N,
            (∑ y ∈ Finset.Ioc N₀ x, ψ (y : ZMod q)) * (((f ((x + 1 : ℕ) : ℝ) : ℝ) : ℂ) - (f x : ℂ))‖
      ≤ ‖(∑ x ∈ Finset.Ioc N₀ N, ψ (x : ZMod q)) * (f N : ℂ)‖
        + ‖∑ x ∈ Finset.Ico (N₀ + 1) N,
            (∑ y ∈ Finset.Ioc N₀ x, ψ (y : ZMod q)) * (((f ((x + 1 : ℕ) : ℝ) : ℝ) : ℂ) - (f x : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ P * |f N| + ∑ x ∈ Finset.Ico (N₀ + 1) N, P * ∫ t in (x : ℝ)..((x + 1 : ℕ) : ℝ), |f' t| := by
        refine add_le_add ?_ (le_trans (norm_sum_le _ _) (Finset.sum_le_sum hstep))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hP _ _) (abs_nonneg _)
    _ ≤ P * |f N| + P * ∫ t in Set.Ioi X₁, |f' t| := by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hP0)
end TypeIAux
open TypeIAux
theorem abel_tail {q : ℕ} (ψ : DirichletCharacter ℂ q) {P : ℝ}
    (hP : ∀ a b : ℕ, ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ ≤ P)
    {f f' : ℝ → ℝ} {X₁ : ℝ} (hX : 0 ≤ X₁)
    (hf : ∀ t, X₁ ≤ t → HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Ici X₁))
    (hint : IntegrableOn f' (Set.Ioi X₁)) (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ‖∑' x : ℕ, if X₁ < (x : ℝ) then ψ (x : ZMod q) * (f x : ℂ) else 0‖
      ≤ P * ∫ t in Set.Ioi X₁, |f' t| := by
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0 0)
  have hI0 : 0 ≤ ∫ t in Set.Ioi X₁, |f' t| := integral_nonneg fun _ => abs_nonneg _
  by_cases hs : Summable fun x : ℕ => if X₁ < (x : ℝ) then ψ (x : ZMod q) * (f x : ℂ) else 0
  swap
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    exact mul_nonneg hP0 hI0
  have hpart : ∀ N : ℕ, ∑ x ∈ Finset.range (N + 1),
        (if X₁ < (x : ℝ) then ψ (x : ZMod q) * (f x : ℂ) else 0)
      = ∑ x ∈ Finset.Ioc ⌊X₁⌋₊ N, ψ (x : ZMod q) * (f x : ℂ) := by
    intro N
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, ← Nat.floor_lt hX,
      Nat.lt_succ_iff]
    exact and_comm
  have ht1 := ((hs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)).norm
  have ht2 : Filter.Tendsto (fun N : ℕ => P * |f N| + P * ∫ t in Set.Ioi X₁, |f' t|) Filter.atTop
      (nhds (P * |(0 : ℝ)| + P * ∫ t in Set.Ioi X₁, |f' t|)) :=
    (((hlim.comp tendsto_natCast_atTop_atTop).abs).const_mul P).add_const _
  rw [abs_zero, mul_zero, zero_add] at ht2
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [Filter.eventually_ge_atTop (⌊X₁⌋₊ + 1)] with N hN
  simp only [Function.comp]
  rw [hpart N]
  exact abel_partial ψ hP hf hf' hint N hN
namespace TypeIAux
def phiW (ξ : ℝ) : ℝ := (1 + |Real.log ξ|) ^ 2 / (1 + ξ) ^ 2
theorem phiW_nonneg (ξ : ℝ) : 0 ≤ phiW ξ := by unfold phiW; positivity
theorem measurable_phiW : Measurable phiW := by
  unfold phiW
  fun_prop
theorem one_add_abs_log_le_small {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1) :
    (1 + |Real.log ξ|) ^ 2 ≤ 25 * ξ ^ (-(1 / 2) : ℝ) := by
  have hl : Real.log ξ ≤ 0 := Real.log_nonpos h0.le h1
  have h2 : (1 : ℝ) ≤ ξ ^ (-(1 / 4) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)
  have h3 : Real.log ξ⁻¹ ≤ ξ⁻¹ ^ (1 / 4 : ℝ) / (1 / 4) :=
    Real.log_le_rpow_div (inv_nonneg.mpr h0.le) (by norm_num)
  rw [Real.log_inv, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le] at h3
  have h4 : 1 + |Real.log ξ| ≤ 5 * ξ ^ (-(1 / 4) : ℝ) := by
    rw [abs_of_nonpos hl]
    linarith
  have h5 : ξ ^ (-(1 / 4) : ℝ) * ξ ^ (-(1 / 4) : ℝ) = ξ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  calc (1 + |Real.log ξ|) ^ 2 ≤ (5 * ξ ^ (-(1 / 4) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
    _ = 25 * ξ ^ (-(1 / 2) : ℝ) := by rw [← h5]; ring
theorem one_add_abs_log_le_large {ξ : ℝ} (h1 : 1 ≤ ξ) :
    (1 + |Real.log ξ|) ^ 2 ≤ 25 * ξ ^ ((1 / 2) : ℝ) := by
  have h0 : 0 < ξ := lt_of_lt_of_le one_pos h1
  have hl : 0 ≤ Real.log ξ := Real.log_nonneg h1
  have h2 : (1 : ℝ) ≤ ξ ^ ((1 / 4) : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have h3 : Real.log ξ ≤ ξ ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div h0.le (by norm_num)
  have h4 : 1 + |Real.log ξ| ≤ 5 * ξ ^ ((1 / 4) : ℝ) := by
    rw [abs_of_nonneg hl]
    linarith
  have h5 : ξ ^ ((1 / 4) : ℝ) * ξ ^ ((1 / 4) : ℝ) = ξ ^ ((1 / 2) : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  calc (1 + |Real.log ξ|) ^ 2 ≤ (5 * ξ ^ ((1 / 4) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
    _ = 25 * ξ ^ ((1 / 2) : ℝ) := by rw [← h5]; ring
theorem integrableOn_phiW : IntegrableOn phiW (Set.Ioi 0) := by
  have h1 : IntegrableOn phiW (Set.Ioc 0 1) := by
    have hg : IntegrableOn (fun ξ : ℝ => 25 * ξ ^ (-(1 / 2) : ℝ)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul 25
    refine Integrable.mono' hg measurable_phiW.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phiW_nonneg ξ)]
    unfold phiW
    have h2 : (1 : ℝ) ≤ (1 + ξ) ^ 2 := one_le_pow₀ (by linarith [hξ.1])
    exact le_trans (div_le_self (by positivity) h2) (one_add_abs_log_le_small hξ.1 hξ.2)
  have h2 : IntegrableOn phiW (Set.Ioi 1) := by
    have hg : IntegrableOn (fun ξ : ℝ => 25 * ξ ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) one_pos).const_mul 25
    refine Integrable.mono' hg measurable_phiW.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
    have hξ1 : (1 : ℝ) ≤ ξ := le_of_lt hξ
    have hξ0 : (0 : ℝ) < ξ := lt_of_lt_of_le one_pos hξ1
    rw [Real.norm_eq_abs, abs_of_nonneg (phiW_nonneg ξ)]
    unfold phiW
    have h3 : ξ ^ 2 ≤ (1 + ξ) ^ 2 := pow_le_pow_left₀ hξ0.le (by linarith) 2
    have h4 : ξ ^ ((1 / 2) : ℝ) / ξ ^ 2 = ξ ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast ξ 2, ← Real.rpow_sub hξ0]; norm_num
    calc (1 + |Real.log ξ|) ^ 2 / (1 + ξ) ^ 2 ≤ (25 * ξ ^ ((1 / 2) : ℝ)) / ξ ^ 2 :=
          div_le_div₀ (by positivity) (one_add_abs_log_le_large hξ1) (by positivity) h3
      _ = 25 * ξ ^ (-(3 / 2) : ℝ) := by rw [mul_div_assoc, h4]
  have := h1.union h2
  rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this
theorem Adm_abs_div_le {H : ℝ → ℝ} (hH : Adm H) (N : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 0 < u →
    |H u| / u ≤ M / (1 + u) ^ N := by
  obtain ⟨C₁, hC₁, h1⟩ := hH.abs_le_mul
  obtain ⟨C₂, hC₂, h2⟩ := hH.decay' N
  refine ⟨C₁ * 2 ^ N + C₂, by positivity, fun u hu => ?_⟩
  have hpos : (0 : ℝ) < (1 + u) ^ N := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_total u 1 with h | h
  · have ha : |H u| / u ≤ C₁ := by rw [div_le_iff₀ hu]; exact h1 u hu.le
    have hb : (1 + u) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    calc |H u| / u * (1 + u) ^ N ≤ C₁ * 2 ^ N := mul_le_mul ha hb hpos.le hC₁.le
      _ ≤ C₁ * 2 ^ N + C₂ := by linarith
  · have ha : |H u| / u ≤ |H u| := div_le_self (abs_nonneg _) h
    have hb : |H u| * (1 + u) ^ N ≤ C₂ := by rw [← le_div_iff₀ hpos]; exact h2 u hu.le
    have hc : (0 : ℝ) ≤ C₁ * 2 ^ N := by positivity
    calc |H u| / u * (1 + u) ^ N ≤ |H u| * (1 + u) ^ N := mul_le_mul_of_nonneg_right ha hpos.le
      _ ≤ C₂ := hb
      _ ≤ C₁ * 2 ^ N + C₂ := by linarith
theorem abs_log_mul_le {D c t : ℝ} (hD : 0 < D) (hc : 0 < c) (ht : 0 < t) :
    |Real.log (D * t)| ≤ (1 + |Real.log (D / c)|) * (1 + |Real.log (c * t)|) := by
  have h : Real.log (D * t) = Real.log (D / c) + Real.log (c * t) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [h]
  have := abs_add_le (Real.log (D / c)) (Real.log (c * t))
  nlinarith [abs_nonneg (Real.log (D / c)), abs_nonneg (Real.log (c * t))]
end TypeIAux
theorem weight_logpow (H : ℝ → ℝ) (hH : Adm H) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ i : ℕ, i ≤ 2 → ∀ D c X₁ : ℝ, 0 < D → 0 < c → 0 < X₁ → 1 ≤ D * X₁ →
      ∃ f' : ℝ → ℝ,
        (∀ t, X₁ ≤ t → HasDerivAt (fun t : ℝ => Real.log (D * t) ^ i * H (c * t)) (f' t) t) ∧
        ContinuousOn f' (Set.Ici X₁) ∧ IntegrableOn f' (Set.Ioi X₁) ∧
        Filter.Tendsto (fun t : ℝ => Real.log (D * t) ^ i * H (c * t)) Filter.atTop (nhds 0) ∧
        ∫ t in Set.Ioi X₁, |f' t| ≤ C * (1 + |Real.log (D / c)|) ^ 2 / (1 + c * X₁) ^ K := by
  obtain ⟨H', hH', hH'c, hH'd⟩ := hH.deriv
  obtain ⟨M₁, hM₁, hm1⟩ := Adm_abs_div_le hH (K + 2)
  obtain ⟨C₃, hc3⟩ := hH'd (K + 2)
  obtain ⟨C₄, hC₄, hc4⟩ := hH.decay' 3
  have hC₃ : 0 ≤ C₃ := by
    have := hc3 0 le_rfl
    simp only [add_zero, one_pow, div_one] at this
    exact le_trans (abs_nonneg _) this
  set M : ℝ := 2 * M₁ + C₃ with hM
  have hM0 : 0 ≤ M := by positivity
  set I₀ : ℝ := ∫ ξ in Set.Ioi (0 : ℝ), phiW ξ with hI₀
  have hI₀n : 0 ≤ I₀ := integral_nonneg fun ξ => phiW_nonneg ξ
  refine ⟨M * I₀ + 1, by positivity, ?_⟩
  intro i hi D c X₁ hD hc hX₁ _
  set Lg : ℝ := 1 + |Real.log (D / c)| with hLg
  have hLg1 : 1 ≤ Lg := le_add_of_nonneg_right (abs_nonneg _)
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH' x).continuousAt
  refine ⟨fun t => (i : ℝ) * Real.log (D * t) ^ (i - 1) * t⁻¹ * H (c * t)
      + Real.log (D * t) ^ i * (H' (c * t) * c), ?_⟩
  set f' : ℝ → ℝ := fun t => (i : ℝ) * Real.log (D * t) ^ (i - 1) * t⁻¹ * H (c * t)
      + Real.log (D * t) ^ i * (H' (c * t) * c) with hf'
  have hlogpow : ∀ t : ℝ, 0 < t → ∀ j : ℕ, j ≤ 2 →
      |Real.log (D * t)| ^ j ≤ (Lg * (1 + |Real.log (c * t)|)) ^ 2 := by
    intro t ht j hj
    have hℓ1 : (1 : ℝ) ≤ 1 + |Real.log (c * t)| := le_add_of_nonneg_right (abs_nonneg _)
    have hw1 : 1 ≤ Lg * (1 + |Real.log (c * t)|) := one_le_mul_of_one_le_of_one_le hLg1 hℓ1
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_log_mul_le hD hc ht) j)
      (pow_le_pow_right₀ hw1 hj)
  have hpt : ∀ t : ℝ, 0 < t →
      |f' t| ≤ Lg ^ 2 * M * (c * phiW (c * t)) / (1 + c * t) ^ K := by
    intro t ht
    have hu : 0 < c * t := mul_pos hc ht
    have h1 : t⁻¹ * |H (c * t)| ≤ c * (M₁ / (1 + c * t) ^ (K + 2)) := by
      have e : t⁻¹ * |H (c * t)| = c * (|H (c * t)| / (c * t)) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (hm1 _ hu) hc.le
    have h2 : |H' (c * t)| ≤ C₃ / (1 + c * t) ^ (K + 2) := hc3 _ hu.le
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    have hw0 : 0 ≤ (Lg * (1 + |Real.log (c * t)|)) ^ 2 := by positivity
    have h3 : (i : ℝ) * |Real.log (D * t)| ^ (i - 1) ≤ 2 * (Lg * (1 + |Real.log (c * t)|)) ^ 2 :=
      mul_le_mul hi' (hlogpow t ht _ (by omega)) (by positivity) (by norm_num)
    have h4 : (0 : ℝ) ≤ t⁻¹ * |H (c * t)| := by positivity
    calc |f' t| ≤ |(i : ℝ) * Real.log (D * t) ^ (i - 1) * t⁻¹ * H (c * t)|
          + |Real.log (D * t) ^ i * (H' (c * t) * c)| := abs_add_le _ _
      _ = (i : ℝ) * |Real.log (D * t)| ^ (i - 1) * (t⁻¹ * |H (c * t)|)
          + |Real.log (D * t)| ^ i * (|H' (c * t)| * c) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_inv,
            abs_of_pos ht, abs_of_pos hc, abs_of_nonneg (Nat.cast_nonneg i)]
          ring
      _ ≤ 2 * (Lg * (1 + |Real.log (c * t)|)) ^ 2 * (c * (M₁ / (1 + c * t) ^ (K + 2)))
          + (Lg * (1 + |Real.log (c * t)|)) ^ 2 * (C₃ / (1 + c * t) ^ (K + 2) * c) := by
          refine add_le_add (mul_le_mul h3 h1 h4 (by positivity)) ?_
          exact mul_le_mul (hlogpow t ht i hi) (mul_le_mul_of_nonneg_right h2 hc.le)
            (by positivity) hw0
      _ = Lg ^ 2 * M * (c * phiW (c * t)) / (1 + c * t) ^ K := by
          unfold phiW
          rw [hM]
          have : (0 : ℝ) < 1 + c * t := by linarith
          field_simp
          ring
  have hbd : ∀ t : ℝ, X₁ ≤ t →
      |f' t| ≤ Lg ^ 2 * M / (1 + c * X₁) ^ K * (c * phiW (c * t)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht
    refine le_trans (hpt t ht0) ?_
    have h1 : (1 + c * X₁) ^ K ≤ (1 + c * t) ^ K :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) K
    have h2 : 0 ≤ Lg ^ 2 * M * (c * phiW (c * t)) := by
      have := phiW_nonneg (c * t)
      positivity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left h2 (by positivity) h1
  have hgi : IntegrableOn (fun t : ℝ => c * phiW (c * t)) (Set.Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff phiW 0 hc).mpr
      (by rw [mul_zero]; exact integrableOn_phiW)).const_mul c
  have hgint : ∫ t in Set.Ioi (0 : ℝ), c * phiW (c * t) = I₀ := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi phiW 0 hc, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hgi' : IntegrableOn (fun t : ℝ => Lg ^ 2 * M / (1 + c * X₁) ^ K * (c * phiW (c * t)))
      (Set.Ioi X₁) := (hgi.mono_set (Set.Ioi_subset_Ioi hX₁.le)).const_mul _
  have hcont : ContinuousOn f' (Set.Ici X₁) := by
    have hne : ∀ t ∈ Set.Ici X₁, t ≠ 0 := fun t ht => (lt_of_lt_of_le hX₁ ht).ne'
    have hlogc : ContinuousOn (fun t : ℝ => Real.log (D * t)) (Set.Ici X₁) :=
      (continuousOn_const.mul continuousOn_id).log fun t ht => mul_ne_zero hD.ne' (hne t ht)
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici X₁) := continuousOn_id.inv₀ hne
    have hHc : ContinuousOn (fun t : ℝ => H (c * t)) (Set.Ici X₁) :=
      (hHcont.comp (continuous_const.mul continuous_id)).continuousOn
    have hH'c' : ContinuousOn (fun t : ℝ => H' (c * t)) (Set.Ici X₁) :=
      (hH'c.comp (continuous_const.mul continuous_id)).continuousOn
    exact (((continuousOn_const.mul (hlogc.pow _)).mul hinv).mul hHc).add
      ((hlogc.pow _).mul (hH'c'.mul continuousOn_const))
  have hint : IntegrableOn f' (Set.Ioi X₁) := by
    refine Integrable.mono' hgi'
      ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact hbd t (le_of_lt ht))
  refine ⟨?_, hcont, hint, ?_, ?_⟩
  ·
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log (D * t)) t⁻¹ t := by
      have := ((hasDerivAt_id' t).const_mul D).log (mul_ne_zero hD.ne' ht0.ne')
      convert this using 1
      field_simp
    have h2 : HasDerivAt (fun t : ℝ => Real.log (D * t) ^ i)
        ((i : ℝ) * Real.log (D * t) ^ (i - 1) * t⁻¹) t := h1.pow i
    have h3 : HasDerivAt (fun t : ℝ => H (c * t)) (H' (c * t) * c) t := by
      have := (hH' (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
      simpa [Function.comp_def] using this
    exact h2.mul h3
  ·
    have ht0 : Filter.Tendsto (fun t : ℝ => Lg ^ 2 * C₄ / (c * t)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop hc)
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [Filter.eventually_ge_atTop (1 / c)] with t ht
    have hu1 : 1 ≤ c * t := by
      rw [div_le_iff₀ hc] at ht
      linarith [mul_comm c t]
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hu0 : 0 < c * t := by linarith
    have hl : |Real.log (c * t)| ≤ c * t := by
      rw [abs_of_nonneg (Real.log_nonneg hu1)]
      linarith [Real.log_le_sub_one_of_pos hu0]
    have h1 := hlogpow t ht0 i hi
    have h2 : |H (c * t)| ≤ C₄ / (1 + c * t) ^ 3 := hc4 _ hu0.le
    have h3 : (Lg * (1 + |Real.log (c * t)|)) ^ 2 ≤ Lg ^ 2 * (1 + c * t) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |Real.log (D * t)| ^ i * |H (c * t)|
        ≤ Lg ^ 2 * (1 + c * t) ^ 2 * (C₄ / (1 + c * t) ^ 3) :=
          mul_le_mul (le_trans h1 h3) h2 (abs_nonneg _) (by positivity)
      _ = Lg ^ 2 * C₄ / (1 + c * t) := by field_simp
      _ ≤ Lg ^ 2 * C₄ / (c * t) :=
          div_le_div_of_nonneg_left (by positivity) hu0 (by linarith)
  ·
    calc ∫ t in Set.Ioi X₁, |f' t|
        ≤ ∫ t in Set.Ioi X₁, Lg ^ 2 * M / (1 + c * X₁) ^ K * (c * phiW (c * t)) :=
          setIntegral_mono_on hint.abs hgi' measurableSet_Ioi (fun t ht => hbd t (le_of_lt ht))
      _ = Lg ^ 2 * M / (1 + c * X₁) ^ K * ∫ t in Set.Ioi X₁, c * phiW (c * t) :=
          integral_const_mul _ _
      _ ≤ Lg ^ 2 * M / (1 + c * X₁) ^ K * I₀ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hgint]
          exact setIntegral_mono_set hgi
            (Filter.Eventually.of_forall fun t => mul_nonneg hc.le (phiW_nonneg _))
            (LE.le.eventuallyLE (Set.Ioi_subset_Ioi hX₁.le))
      _ ≤ (M * I₀ + 1) * Lg ^ 2 / (1 + c * X₁) ^ K := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [sq_nonneg Lg]
namespace TypeIAux
theorem sum_moebius_dvd {D : ℕ} (hD : 1 ≤ D) (x : ℕ) :
    ∑ e ∈ D.divisors, (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) else 0)
      = if Nat.Coprime x D then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hfil : D.divisors.filter (fun e => e ∣ x) = (Nat.gcd x D).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have : Nat.gcd x D ≠ 0 := Nat.gcd_ne_zero_right (by omega)
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, this⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  rw [hfil]
  have h := congrArg (fun F : ArithmeticFunction ℤ => F (Nat.gcd x D))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at h'
  rw [h']
theorem norm_moebius_le_one (e : ℕ) : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
end TypeIAux
theorem smooth_sum_le (H : ℝ → ℝ) (hH : Adm H) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), 2 ≤ q → ψ.IsPrimitive →
    ∀ (i g D : ℕ) (W c : ℝ), i ≤ 2 → 1 ≤ g → 1 ≤ D → 1 ≤ W → 0 < c →
      ‖∑' x : ℕ, (cutgt W (sml i g D) x : ℂ) * ψ (x : ZMod q) * (H (c * x) : ℂ)‖
        ≤ C * dtau 2 D * (Real.sqrt q * (1 + Real.log q))
            * ((1 + |Real.log (g / c)|) ^ 2 / (1 + c * W) ^ K) := by
  obtain ⟨Cw, hCw, hw⟩ := weight_logpow H hH K
  refine ⟨2 * Cw, by positivity, ?_⟩
  intro q ψ hq hψ i g D W c hi hg hD hW hc
  set P : ℝ := 2 * (Real.sqrt q * (1 + Real.log q)) with hP
  have hPV : ∀ a b : ℕ, ‖∑ x ∈ Finset.Ioc a b, ψ (x : ZMod q)‖ ≤ P :=
    fun a b => polya_vinogradov hq hψ a b
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hPV 0 0)
  set R : ℝ := (1 + |Real.log (g / c)|) ^ 2 / (1 + c * W) ^ K with hR
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set F₀ : ℕ → ℂ :=
    fun x => (cutgt W (sml i g 1) x : ℂ) * ψ (x : ZMod q) * (H (c * x) : ℂ) with hF₀
  have hF₀s : Summable fun x => ‖F₀ x‖ :=
    summable_TW0 hH ((DB_sml hi hg 1).cutgt (by positivity) W) hc ψ
  have hstep1 : ∀ x : ℕ, (cutgt W (sml i g D) x : ℂ) * ψ (x : ZMod q) * (H (c * x) : ℂ)
      = ∑ e ∈ D.divisors, (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0) := by
    intro x
    have h2 : ∑ e ∈ D.divisors, (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0)
        = (∑ e ∈ D.divisors, (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) else 0)) * F₀ x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h2, sum_moebius_dvd hD x]
    by_cases hcop : Nat.Coprime x D
    · rw [if_pos hcop, one_mul]
      have : cutgt W (sml i g D) x = cutgt W (sml i g 1) x := by
        unfold cutgt sml
        simp only [eq_true hcop, eq_true (Nat.coprime_one_right x)]
      rw [this]
    · rw [if_neg hcop, zero_mul]
      have : cutgt W (sml i g D) x = 0 := by
        unfold cutgt sml
        simp only [eq_false hcop, and_false, if_false, ite_self]
      rw [this]
      simp
  have hGs : ∀ e ∈ D.divisors, Summable fun x : ℕ =>
      if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0 := by
    intro e _
    refine Summable.of_norm_bounded hF₀s (fun x => ?_)
    split_ifs
    · rw [norm_mul]
      calc ‖(ArithmeticFunction.moebius e : ℂ)‖ * ‖F₀ x‖ ≤ 1 * ‖F₀ x‖ :=
            mul_le_mul_of_nonneg_right (norm_moebius_le_one e) (norm_nonneg _)
        _ = ‖F₀ x‖ := one_mul _
    · rw [norm_zero]; exact norm_nonneg _
  rw [tsum_congr hstep1, Summable.tsum_finsetSum hGs]
  have hterm : ∀ e ∈ D.divisors, ‖∑' x : ℕ,
      (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0)‖ ≤ P * (Cw * R) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hinj : Function.Injective (fun x' : ℕ => e * x') :=
      fun a b h => Nat.eq_of_mul_eq_mul_left he1 h
    have hsupp : Function.support (fun x : ℕ =>
        if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0)
        ⊆ Set.range (fun x' : ℕ => e * x') := by
      intro x hx
      rw [Function.mem_support] at hx
      by_cases hd : e ∣ x
      · obtain ⟨k, rfl⟩ := hd; exact ⟨k, rfl⟩
      · rw [if_neg hd] at hx; exact absurd rfl hx
    rw [← hinj.tsum_eq hsupp]
    have hgW : (1 : ℝ) ≤ (g : ℝ) * e * (W / e) := by
      have : (g : ℝ) * e * (W / e) = g * W := by field_simp
      rw [this]
      exact one_le_mul_of_one_le_of_one_le hgR hW
    obtain ⟨f', hf'd, hf'c, hf'i, hlim, hbound⟩ := hw i hi ((g : ℝ) * e) (c * e) (W / e)
      (by positivity) (by positivity) (by positivity) hgW
    have hterm' : ∀ x' : ℕ,
        (if e ∣ e * x' then (ArithmeticFunction.moebius e : ℂ) * F₀ (e * x') else 0)
        = ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod q)) *
          (if W / e < (x' : ℝ) then ψ (x' : ZMod q) *
            ((Real.log ((g : ℝ) * e * x') ^ i * H (c * e * x') : ℝ) : ℂ) else 0) := by
      intro x'
      rw [if_pos (dvd_mul_right e x'), hF₀]
      simp only
      have hiff : W / e < (x' : ℝ) ↔ W < ((e * x' : ℕ) : ℝ) := by
        rw [div_lt_iff₀ heR]; push_cast; rw [mul_comm]
      have hψm : ψ ((e * x' : ℕ) : ZMod q) = ψ (e : ZMod q) * ψ (x' : ZMod q) := by
        rw [Nat.cast_mul, map_mul]
      by_cases hx : W / e < (x' : ℝ)
      · have hx' := hiff.mp hx
        have hne : e * x' ≠ 0 := by
          intro h0
          rw [h0] at hx'
          simp only [Nat.cast_zero] at hx'
          linarith
        rw [if_pos hx, hψm]
        unfold cutgt sml
        rw [if_pos hx', if_pos ⟨hne, Nat.coprime_one_right _⟩,
          show (g : ℝ) * e * x' = g * ((e * x' : ℕ) : ℝ) by push_cast; ring,
          show c * e * x' = c * ((e * x' : ℕ) : ℝ) by push_cast; ring]
        push_cast
        ring
      · rw [if_neg hx]
        unfold cutgt
        rw [if_neg (fun h => hx (hiff.mpr h))]
        simp
    rw [tsum_congr hterm', tsum_mul_left, norm_mul]
    have hab := abel_tail ψ hPV
      (f := fun t : ℝ => Real.log ((g : ℝ) * e * t) ^ i * H (c * e * t)) (f' := f')
      (X₁ := W / e) (by positivity) hf'd hf'c hf'i hlim
    have hcoef : ‖(ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod q)‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ (norm_moebius_le_one e) (norm_nonneg _) (ψ.norm_le_one _)
    have hR' : Cw * (1 + |Real.log ((g : ℝ) * e / (c * e))|) ^ 2 / (1 + c * e * (W / e)) ^ K
        = Cw * R := by
      rw [hR]
      have e1 : (g : ℝ) * e / (c * e) = g / c := by field_simp
      have e2 : c * e * (W / e) = c * W := by field_simp
      rw [e1, e2]
      ring
    calc ‖(ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod q)‖ *
          ‖∑' x' : ℕ, (if W / e < (x' : ℝ) then ψ (x' : ZMod q) *
            ((Real.log ((g : ℝ) * e * x') ^ i * H (c * e * x') : ℝ) : ℂ) else 0)‖
        ≤ 1 * (P * ∫ t in Set.Ioi (W / e), |f' t|) :=
          mul_le_mul hcoef hab (norm_nonneg _) zero_le_one
      _ ≤ P * (Cw * R) := by
          rw [one_mul, ← hR']
          exact mul_le_mul_of_nonneg_left hbound hP0
  calc ‖∑ e ∈ D.divisors, ∑' x : ℕ,
        (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0)‖
      ≤ ∑ e ∈ D.divisors, ‖∑' x : ℕ,
        (if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * F₀ x else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ D.divisors, P * (Cw * R) := Finset.sum_le_sum hterm
    _ = 2 * Cw * dtau 2 D * (Real.sqrt q * (1 + Real.log q)) * R := by
        rw [Finset.sum_const, nsmul_eq_mul, dtau_two, hP]
        ring
namespace TypeIAux
theorem DB_max_zero {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : DB s (max B 0) a := by
  intro n
  have h1 := dtau_nonneg s n
  have h2 : 0 ≤ (1 + Real.log n) ^ s :=
    pow_nonneg (by have := Real.log_natCast_nonneg n; linarith) s
  exact le_trans (h n)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2) h1)
theorem DB_mul_log_sq {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) :
    DB (s + 2) B (fun n => a n * (1 + Real.log n) ^ 2) := by
  intro n
  have h0 : 0 ≤ 1 + Real.log n := by have := Real.log_natCast_nonneg n; linarith
  have h1 := dtau_mono (Nat.le_add_right s 2) n
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 2)]
  calc |a n| * (1 + Real.log n) ^ 2
      ≤ B * (1 + Real.log n) ^ s * dtau s n * (1 + Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_right (h n) (pow_nonneg h0 2)
    _ = B * (1 + Real.log n) ^ (s + 2) * dtau s n := by ring
    _ ≤ B * (1 + Real.log n) ^ (s + 2) * dtau (s + 2) n :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hB (pow_nonneg h0 _))
theorem one_add_abs_log_div_le {G : ℝ} (hG : 0 < G) {v : ℕ} (hv : 1 ≤ v) :
    1 + |Real.log (G / v)| ≤ (1 + |Real.log G|) * (1 + Real.log v) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hl : 0 ≤ Real.log v := Real.log_natCast_nonneg v
  rw [Real.log_div hG.ne' hv'.ne']
  have := abs_sub (Real.log G) (Real.log v)
  rw [abs_of_nonneg hl] at this
  nlinarith [abs_nonneg (Real.log G)]
theorem summable_typeI_rhs {s : ℕ} {B : ℝ} {α : ℕ → ℝ} (hα : DB s B α) {g : ℕ} (hg : 1 ≤ g)
    {c W : ℝ} (hc : 0 < c) (hW : 1 ≤ W) {K : ℕ} (hK : 2 ≤ K) :
    Summable fun v : ℕ =>
      |α v| * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hW0 : (0 : ℝ) < W := lt_of_lt_of_le one_pos hW
  have hdb := DB_mul_log_sq (DB_max_zero hα) (le_max_right _ _)
  have hsum := hdb.summable_decay (c := c * W) (by positivity)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_)
    (hsum.mul_left ((1 + |Real.log (g / c)|) ^ 2))
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [hα.zero]; simp
  · have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have hl : 0 ≤ Real.log v := Real.log_natCast_nonneg v
    have h1 : 1 + |Real.log (g / (c * v))| ≤ (1 + |Real.log (g / c)|) * (1 + Real.log v) := by
      rw [div_mul_eq_div_div]
      exact one_add_abs_log_div_le (by positivity) hv
    have h2 : (1 + |Real.log (g / (c * v))|) ^ 2
        ≤ (1 + |Real.log (g / c)|) ^ 2 * (1 + Real.log v) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (1 + c * W * v) ^ 2 ≤ (1 + c * v * W) ^ K := by
      have e : 1 + c * W * v = 1 + c * v * W := by ring
      rw [e]
      exact pow_le_pow_right₀ (by nlinarith [mul_pos (mul_pos hc hv') hW0]) hK
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + Real.log v) ^ 2)]
    calc |α v| * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K)
        ≤ |α v| * ((1 + |Real.log (g / c)|) ^ 2 * (1 + Real.log v) ^ 2 / (1 + c * W * v) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h2 (by positivity) h3)
            (abs_nonneg _)
      _ = (1 + |Real.log (g / c)|) ^ 2 * (|α v| * (1 + Real.log v) ^ 2 / (1 + c * W * v) ^ 2) := by
          ring
end TypeIAux
theorem TW0_typeI (H : ℝ → ℝ) (hH : Adm H) (K : ℕ) (hK : 2 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), 2 ≤ q → ψ.IsPrimitive →
    ∀ (s : ℕ) (B : ℝ) (α : ℕ → ℝ), DB s B α →
    ∀ (i g D : ℕ) (W c : ℝ), i ≤ 2 → 1 ≤ g → 1 ≤ D → 1 ≤ W → 0 < c →
      ‖TW0 H (dconv α (cutgt W (sml i g D))) c ψ‖
        ≤ C * dtau 2 D * (Real.sqrt q * (1 + Real.log q))
            * ∑' v : ℕ, |α v| * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K) := by
  obtain ⟨C, hC, hsm⟩ := smooth_sum_le H hH K
  refine ⟨C, hC, ?_⟩
  intro q ψ hq hψ s B α hα i g D W c hi hg hD hW hc
  have hβ : DB 2 ((1 + Real.log g) ^ 2) (cutgt W (sml i g D)) :=
    (DB_sml hi hg D).cutgt (by positivity) W
  obtain ⟨hsum, heq⟩ := TW0_dconv hH hα hβ hc ψ
  rw [heq]
  have hGs : Summable fun p : ℕ × ℕ => (α p.1 : ℂ) * (cutgt W (sml i g D) p.2 : ℂ)
      * ψ (p.1 : ZMod q) * ψ (p.2 : ZMod q) * (H (c * p.1 * p.2) : ℂ) := by
    refine Summable.of_norm_bounded hsum (fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := ψ.norm_le_one (p.1 : ZMod q)
    have h2 := ψ.norm_le_one (p.2 : ZMod q)
    have h0 : 0 ≤ |α p.1| * |cutgt W (sml i g D) p.2| := by positivity
    calc |α p.1| * |cutgt W (sml i g D) p.2| * ‖ψ (p.1 : ZMod q)‖ * ‖ψ (p.2 : ZMod q)‖
          * |H (c * p.1 * p.2)|
        ≤ |α p.1| * |cutgt W (sml i g D) p.2| * 1 * 1 * |H (c * p.1 * p.2)| := by
          gcongr
      _ = |α p.1| * |cutgt W (sml i g D) p.2| * |H (c * p.1 * p.2)| := by ring
  rw [hGs.tsum_prod]
  have hinner : ∀ v : ℕ, (∑' x : ℕ, (α v : ℂ) * (cutgt W (sml i g D) x : ℂ)
        * ψ (v : ZMod q) * ψ (x : ZMod q) * (H (c * v * x) : ℂ))
      = (α v : ℂ) * ψ (v : ZMod q) * ∑' x : ℕ, (cutgt W (sml i g D) x : ℂ) * ψ (x : ZMod q)
          * (H (c * v * x) : ℂ) := by
    intro v
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have hRs := summable_typeI_rhs hα hg hc hW hK
  have hbound : ∀ v : ℕ, ‖∑' x : ℕ, (α v : ℂ) * (cutgt W (sml i g D) x : ℂ)
        * ψ (v : ZMod q) * ψ (x : ZMod q) * (H (c * v * x) : ℂ)‖
      ≤ C * dtau 2 D * (Real.sqrt q * (1 + Real.log q))
        * (|α v| * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K)) := by
    intro v
    rw [hinner v, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [hα.zero]; simp
    · have hv' : (0 : ℝ) < v := by exact_mod_cast hv
      have h1 := hsm q ψ hq hψ i g D W (c * v) hi hg hD hW (by positivity)
      have h2 := ψ.norm_le_one (v : ZMod q)
      calc |α v| * ‖ψ (v : ZMod q)‖ * ‖∑' x : ℕ, (cutgt W (sml i g D) x : ℂ) * ψ (x : ZMod q)
            * (H (c * v * x) : ℂ)‖
          ≤ |α v| * 1 * (C * dtau 2 D * (Real.sqrt q * (1 + Real.log q))
              * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1 (norm_nonneg _)
              (by positivity)
        _ = C * dtau 2 D * (Real.sqrt q * (1 + Real.log q))
              * (|α v| * ((1 + |Real.log (g / (c * v))|) ^ 2 / (1 + c * v * W) ^ K)) := by ring
  have hfin := tsum_of_norm_bounded
    ((hRs.mul_left (C * dtau 2 D * (Real.sqrt q * (1 + Real.log q)))).hasSum) hbound
  rwa [tsum_mul_left] at hfin
namespace TypeIAux
theorem log_two_pi_le : Real.log (2 * π) ≤ 7 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * π)
  have h2 := Real.pi_le_four
  linarith
end TypeIAux
theorem typeI_sum_le (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (α : ℕ → ℝ), 0 ≤ B → DB s B α →
    ∀ (g : ℕ) (W Y : ℝ), 1 ≤ g → 1 ≤ W → W ≤ Y →
      ∑' v : ℕ, |α v| * ((1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
          / (1 + 2 * π / Y * v * W) ^ (2 * s + 6))
        ≤ C * B * (1 + Real.log g) ^ 2 * (Y / W) * (1 + Real.log Y) ^ (2 * s + 6) := by
  obtain ⟨C, hC, hdec⟩ := DB.tsum_decay_le (s + 2)
  refine ⟨64 * C, by positivity, ?_⟩
  intro B α hB hα g W Y hg hW hWY
  have hY : 1 ≤ Y := le_trans hW hWY
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le one_pos hgR
  have hlg : 0 ≤ Real.log g := Real.log_nonneg hgR
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hX1 : 1 ≤ Y / W := by rw [le_div_iff₀ hW0]; linarith
  have hX0 : 0 < Y / W := lt_of_lt_of_le one_pos hX1
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hpi1 : (1 : ℝ) ≤ 2 * π := by have := Real.pi_gt_three; linarith
  have hdb := DB_mul_log_sq hα hB
  have h1 := hdec B _ hB hdb (Y / W) hX1
  have hexp : 2 * (s + 2) + 2 = 2 * s + 6 := by ring
  rw [hexp] at h1
  have hsumm : Summable fun n : ℕ =>
      |α n * (1 + Real.log n) ^ 2| / (1 + n / (Y / W)) ^ (2 * s + 6) := by
    have hsd := hdb.summable_decay (c := 1 / (Y / W)) (by positivity)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsd
    have e : 1 + 1 / (Y / W) * (n : ℝ) = 1 + n / (Y / W) := by ring
    rw [e]
    have hb : (1 : ℝ) ≤ 1 + n / (Y / W) := le_add_of_nonneg_right (by positivity)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hb (by omega))
  have hLg : 1 + |Real.log (g / (2 * π / Y))| ≤ 8 * ((1 + Real.log g) * (1 + Real.log Y)) := by
    have e : (g : ℝ) / (2 * π / Y) = g * Y / (2 * π) := by field_simp
    rw [e, Real.log_div (by positivity) hpi.ne', Real.log_mul hg0.ne' hY0.ne']
    have h2 : |Real.log g + Real.log Y - Real.log (2 * π)|
        ≤ Real.log g + Real.log Y + Real.log (2 * π) := by
      have hl2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg hpi1
      rw [abs_le]
      constructor <;> linarith
    have := log_two_pi_le
    nlinarith [mul_nonneg hlg hlY]
  have hterm : ∀ v : ℕ, |α v| * ((1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
        / (1 + 2 * π / Y * v * W) ^ (2 * s + 6))
      ≤ 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
        * (|α v * (1 + Real.log v) ^ 2| / (1 + v / (Y / W)) ^ (2 * s + 6)) := by
    intro v
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [hα.zero]; simp
    · have hv' : (0 : ℝ) < v := by exact_mod_cast hv
      have hl : 0 ≤ Real.log v := Real.log_natCast_nonneg v
      have h2 : 1 + |Real.log (g / (2 * π / Y * v))|
          ≤ 8 * ((1 + Real.log g) * (1 + Real.log Y)) * (1 + Real.log v) := by
        rw [div_mul_eq_div_div]
        refine le_trans (one_add_abs_log_div_le (by positivity) hv) ?_
        exact mul_le_mul_of_nonneg_right hLg (by linarith)
      have h3 : (1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
          ≤ 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2) * (1 + Real.log v) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        calc (1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
            ≤ (8 * ((1 + Real.log g) * (1 + Real.log Y)) * (1 + Real.log v)) ^ 2 := this
          _ = 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2) * (1 + Real.log v) ^ 2 := by ring
      have h4 : (1 + (v : ℝ) / (Y / W)) ^ (2 * s + 6) ≤ (1 + 2 * π / Y * v * W) ^ (2 * s + 6) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have e : 2 * π / Y * v * W = 2 * π * ((v : ℝ) / (Y / W)) := by field_simp
        rw [e]
        have : 0 ≤ (v : ℝ) / (Y / W) := by positivity
        nlinarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + Real.log v) ^ 2)]
      calc |α v| * ((1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
            / (1 + 2 * π / Y * v * W) ^ (2 * s + 6))
          ≤ |α v| * (64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2) * (1 + Real.log v) ^ 2
            / (1 + (v : ℝ) / (Y / W)) ^ (2 * s + 6)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h3 (by positivity) h4)
              (abs_nonneg _)
        _ = 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
            * (|α v| * (1 + Real.log v) ^ 2 / (1 + v / (Y / W)) ^ (2 * s + 6)) := by ring
  have hsumm2 := hsumm.mul_left (64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2))
  have hsumm1 : Summable fun v : ℕ => |α v| * ((1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
        / (1 + 2 * π / Y * v * W) ^ (2 * s + 6)) :=
    Summable.of_nonneg_of_le (fun v => by positivity) hterm hsumm2
  have hXY : Real.log (Y / W) ≤ Real.log Y := Real.log_le_log hX0 (div_le_self hY0.le hW)
  have hlX : 0 ≤ Real.log (Y / W) := Real.log_nonneg hX1
  have hpw : (1 + Real.log (Y / W)) ^ (2 * (s + 2)) ≤ (1 + Real.log Y) ^ (2 * (s + 2)) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  calc ∑' v : ℕ, |α v| * ((1 + |Real.log (g / (2 * π / Y * v))|) ^ 2
          / (1 + 2 * π / Y * v * W) ^ (2 * s + 6))
      ≤ ∑' v : ℕ, 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
        * (|α v * (1 + Real.log v) ^ 2| / (1 + v / (Y / W)) ^ (2 * s + 6)) :=
        hsumm1.tsum_le_tsum hterm hsumm2
    _ = 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
        * ∑' v : ℕ, |α v * (1 + Real.log v) ^ 2| / (1 + v / (Y / W)) ^ (2 * s + 6) :=
        tsum_mul_left
    _ ≤ 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
        * (C * B * (Y / W) * (1 + Real.log (Y / W)) ^ (2 * (s + 2))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 64 * ((1 + Real.log g) ^ 2 * (1 + Real.log Y) ^ 2)
        * (C * B * (Y / W) * (1 + Real.log Y) ^ (2 * (s + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw (by positivity)) (by positivity)
    _ = 64 * C * B * (1 + Real.log g) ^ 2 * (Y / W) * (1 + Real.log Y) ^ (2 * s + 6) := by
        have e : 2 * s + 6 = 2 + 2 * (s + 2) := by ring
        rw [e, pow_add]
        ring
namespace TypeIAux
theorem TW0_typeI_bound (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), 2 ≤ q → ψ.IsPrimitive →
    ∀ (B : ℝ) (α : ℕ → ℝ), 0 ≤ B → DB s B α →
    ∀ (i g D r : ℕ) (W T : ℝ), i ≤ 2 → 1 ≤ g → 1 ≤ D → 1 ≤ r → 1 ≤ W → W ≤ q * r * T →
      ‖TW0 H (dconv α (cutgt W (sml i g D))) (2 * π / (q * r * T)) ψ‖
        ≤ C * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (Real.sqrt q * (1 + Real.log q))
            * (q * r * T / W) * (1 + Real.log (q * r * T)) ^ (2 * s + 6) := by
  obtain ⟨C₁, hC₁, h1⟩ := TW0_typeI H hH (2 * s + 6) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := typeI_sum_le s
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro q ψ hq hψ B α hB hα i g D r W T hi hg hD hr hW hWY
  have hY0 : 0 < (q : ℝ) * r * T := lt_of_lt_of_le (lt_of_lt_of_le one_pos hW) hWY
  have hc : 0 < 2 * π / (q * r * T) := by positivity
  have ha := h1 q ψ hq hψ s B α hα i g D W _ hi hg hD hW hc
  have hb := h2 B α hB hα g W _ hg hW hWY
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hd := dtau_nonneg 2 D
  have h0 : 0 ≤ C₁ * dtau 2 D * (Real.sqrt q * (1 + Real.log q)) :=
    mul_nonneg (mul_nonneg hC₁.le hd) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  refine le_trans ha (le_trans (mul_le_mul_of_nonneg_left hb h0) (le_of_eq ?_))
  ring
theorem exists_mul_log_rpow_le (a r : ℝ) {δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, a * Real.log T ^ r ≤ T ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop r hδ).bound (c := 1 / a) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have h1 := hT₀ T (le_trans (le_max_left _ _) hT)
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) δ)] at h1
  have h2 := le_trans (le_abs_self _) h1
  calc a * Real.log T ^ r ≤ a * (1 / a * T ^ δ) := mul_le_mul_of_nonneg_left h2 ha.le
    _ = T ^ δ := by field_simp
theorem exists_four_log_pow_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, (4 * Real.log T) ^ n ≤ T ^ δ := by
  obtain ⟨T₀, hT₀⟩ := exists_mul_log_rpow_le ((4 : ℝ) ^ n) (n : ℝ) (by positivity) hδ
  refine ⟨T₀, fun T hT => ?_⟩
  have := hT₀ T hT
  rwa [Real.rpow_natCast, ← mul_pow] at this
theorem one_add_log_le_four_log {T x : ℝ} (hT : Real.exp 1 ≤ T) (hx0 : 0 < x) (hx : x ≤ T ^ 3) :
    1 + Real.log x ≤ 4 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have h1 : 1 ≤ Real.log T := by rw [Real.le_log_iff_exp_le hT0]; exact hT
  have h2 : Real.log x ≤ Real.log (T ^ 3) := Real.log_le_log hx0 hx
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith
theorem two_le_of_exp_le {T : ℝ} (hTe : Real.exp 1 ≤ T) : 2 ≤ T :=
  le_trans (by have := Real.add_one_le_exp 1; linarith) hTe
theorem rpow_le_self_of_le_one {T θ : ℝ} (hT1 : 1 ≤ T) (hθ1 : θ ≤ 1) : T ^ θ ≤ T := by
  calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hθ1
    _ = T := Real.rpow_one T
theorem typeI_logs {T : ℝ} (hTe : Real.exp 1 ≤ T) {q r : ℝ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hY3 : q * r * T ≤ T ^ 3) :
    0 ≤ 1 + Real.log q ∧ 0 ≤ 1 + Real.log (q * r * T) ∧ 1 + Real.log q ≤ 4 * Real.log T ∧
      1 + Real.log (q * r * T) ≤ 4 * Real.log T := by
  have hT1 : 1 ≤ T := by have := two_le_of_exp_le hTe; linarith
  have hq0 : 0 < q := by linarith
  have hrT : 1 ≤ r * T := one_le_mul_of_one_le_of_one_le hr1 hT1
  have hY1 : 1 ≤ q * r * T := by
    rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le hq1 hrT
  have hqY : q ≤ q * r * T := by
    rw [mul_assoc]; exact le_mul_of_one_le_right hq0.le hrT
  refine ⟨?_, ?_, one_add_log_le_four_log hTe hq0 (le_trans hqY hY3),
    one_add_log_le_four_log hTe (by linarith) hY3⟩
  · have := Real.log_nonneg hq1; linarith
  · have := Real.log_nonneg hY1; linarith
theorem typeI_char_mono {θ T : ℝ} (hθ1 : θ ≤ 1) (hTe : Real.exp 1 ≤ T) {q Q r : ℕ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ 2 * Q) (hr : 1 ≤ r) (hrQ : (r : ℝ) * Q ≤ T ^ θ) {A : ℝ}
    (hA0 : 0 < A) (n : ℕ) :
    Real.sqrt q * (1 + Real.log q) * ((q : ℝ) * r * T / A) * (1 + Real.log (q * r * T)) ^ n
      ≤ 2 * Real.sqrt Q * (4 * Real.log T) * (2 * Q * r * T / A) * (4 * Real.log T) ^ n := by
  have hT2 : 2 ≤ T := two_le_of_exp_le hTe
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hqR : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hqQ
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hTθ : T ^ θ ≤ T := rpow_le_self_of_le_one hT1 hθ1
  have hqrT : (q : ℝ) * r * T ≤ 2 * Q * r * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqR hr0.le) hT0.le
  have hY3 : (q : ℝ) * r * T ≤ T ^ 3 := by
    calc (q : ℝ) * r * T ≤ 2 * Q * r * T := hqrT
      _ = 2 * (r * Q) * T := by ring
      _ ≤ T * T * T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hT2 (le_trans hrQ hTθ) (by positivity) hT0.le) hT0.le
      _ = T ^ 3 := by ring
  obtain ⟨hl1, hl2, hlog1, hlog2⟩ := typeI_logs hTe hq1R hrR hY3
  have hsq : Real.sqrt q ≤ 2 * Real.sqrt Q := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hQ0]
    linarith
  have hlT : 0 ≤ 4 * Real.log T := le_trans hl1 hlog1
  have e1 : Real.sqrt q * (1 + Real.log q) ≤ 2 * Real.sqrt Q * (4 * Real.log T) :=
    mul_le_mul hsq hlog1 hl1 (by positivity)
  have e2 : (q : ℝ) * r * T / A ≤ 2 * Q * r * T / A := div_le_div_of_nonneg_right hqrT hA0.le
  have e3 : (1 + Real.log (q * r * T)) ^ n ≤ (4 * Real.log T) ^ n :=
    pow_le_pow_left₀ hl2 hlog2 _
  have h0 : 0 ≤ 2 * Real.sqrt Q * (4 * Real.log T) := mul_nonneg (by positivity) hlT
  have h1 : 0 ≤ 2 * (Q : ℝ) * r * T / A := by positivity
  have h2 : 0 ≤ (q : ℝ) * r * T / A := by positivity
  exact mul_le_mul (mul_le_mul e1 e2 h2 h0) e3 (pow_nonneg hl2 _) (mul_nonneg h0 h1)
theorem typeI_LC_arith {θ T : ℝ} (hT : 1 ≤ T) {Q r Lp : ℝ} (hQ : 1 ≤ Q)
    (hr : 1 ≤ r) (hQr : Q ≤ T ^ θ) (hLp0 : 0 ≤ Lp) (hLp : Lp ≤ T ^ (36 * eps θ)) :
    2 * Q ^ 2 * (2 * Real.sqrt Q * (2 * Q * r * T / A0 θ T) * Lp)
      ≤ 8 * (r * T * (Q ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hA : T / A0 θ T = T ^ (3 * eps θ) := by
    unfold A0
    have e : T / T ^ (1 - 3 * eps θ) = T ^ (1 : ℝ) / T ^ (1 - 3 * eps θ) := by rw [Real.rpow_one]
    rw [e, ← Real.rpow_sub hT0]
    congr 1
    ring
  have h32 : Q ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
    have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [Real.sqrt_eq_rpow, e, Real.rpow_add hQ0, Real.rpow_one]
  have hQ2 : Q ^ 2 ≤ T ^ θ * T ^ θ := by
    rw [sq]
    exact mul_le_mul hQr hQr hQ0.le (Real.rpow_nonneg hT0.le _)
  have hfin : T ^ θ * T ^ θ * T ^ (3 * eps θ) * T ^ (36 * eps θ) = T * T ^ (-eps θ) := by
    have e1 : T * T ^ (-eps θ) = T ^ (1 + -eps θ) := by rw [Real.rpow_add hT0, Real.rpow_one]
    rw [e1, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    congr 1
    unfold eps
    ring
  have hstep : Q ^ 2 * T ^ (3 * eps θ) * Lp
      ≤ T ^ θ * T ^ θ * T ^ (3 * eps θ) * T ^ (36 * eps θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hQ2 (Real.rpow_nonneg hT0.le _)) hLp hLp0
      (by positivity)
  calc 2 * Q ^ 2 * (2 * Real.sqrt Q * (2 * Q * r * T / A0 θ T) * Lp)
      = 8 * (r * (Q * Real.sqrt Q)) * (Q ^ 2 * (T / A0 θ T) * Lp) := by ring
    _ ≤ 8 * (r * (Q * Real.sqrt Q))
        * (T ^ θ * T ^ θ * T ^ (3 * eps θ) * T ^ (36 * eps θ)) := by
        rw [hA]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 8 * (r * T * (Q ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by rw [hfin, h32]; ring
theorem typeI_SC_arith {θ T : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hTe : Real.exp 1 ≤ T)
    {q r : ℕ} (hq1 : 1 ≤ q) (hr : 1 ≤ r) (hqr : (q : ℝ) * r ≤ T ^ θ)
    (hqT : (q : ℝ) ≤ T ^ (1 / 8 : ℝ)) {n : ℕ}
    (hLp : (4 * Real.log T) ^ (n + 1) ≤ T ^ (1 / 16 : ℝ)) :
    Real.sqrt q * (1 + Real.log q) * (1 + Real.log (q * r * T)) ^ n / Wsc θ T
      ≤ T ^ (-(1 / 8 : ℝ)) := by
  have hT2 : 2 ≤ T := two_le_of_exp_le hTe
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hTθ : T ^ θ ≤ T := rpow_le_self_of_le_one hT1 (by linarith)
  have hW4 : T ^ (1 / 4 : ℝ) ≤ Wsc θ T :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by unfold eps; linarith)
  have hW0 : 0 < Wsc θ T := lt_of_lt_of_le (Real.rpow_pos_of_pos hT0 _) hW4
  have hY3 : (q : ℝ) * r * T ≤ T ^ 3 := by
    calc (q : ℝ) * r * T ≤ T * T := mul_le_mul_of_nonneg_right (le_trans hqr hTθ) hT0.le
      _ ≤ T * T * T := le_mul_of_one_le_right (by positivity) hT1
      _ = T ^ 3 := by ring
  obtain ⟨hl1, hl2, hlog1, hlog2⟩ := typeI_logs hTe hq1R hrR hY3
  have hsq : Real.sqrt q ≤ T ^ (1 / 16 : ℝ) := by
    calc Real.sqrt q ≤ Real.sqrt (T ^ (1 / 8 : ℝ)) := Real.sqrt_le_sqrt hqT
      _ = T ^ (1 / 16 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; norm_num
  have hlogs : (1 + Real.log q) * (1 + Real.log (q * r * T)) ^ n ≤ T ^ (1 / 16 : ℝ) := by
    calc (1 + Real.log q) * (1 + Real.log (q * r * T)) ^ n
        ≤ (4 * Real.log T) * (4 * Real.log T) ^ n :=
          mul_le_mul hlog1 (pow_le_pow_left₀ hl2 hlog2 _) (pow_nonneg hl2 _)
            (le_trans hl1 hlog1)
      _ = (4 * Real.log T) ^ (n + 1) := by ring
      _ ≤ T ^ (1 / 16 : ℝ) := hLp
  rw [div_le_iff₀ hW0]
  calc Real.sqrt q * (1 + Real.log q) * (1 + Real.log (q * r * T)) ^ n
      = Real.sqrt q * ((1 + Real.log q) * (1 + Real.log (q * r * T)) ^ n) := by ring
    _ ≤ T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) :=
        mul_le_mul hsq hlogs (mul_nonneg hl1 (pow_nonneg hl2 _)) (Real.rpow_nonneg hT0.le _)
    _ = T ^ (-(1 / 8 : ℝ)) * T ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; norm_num
    _ ≤ T ^ (-(1 / 8 : ℝ)) * Wsc θ T :=
        mul_le_mul_of_nonneg_left hW4 (Real.rpow_nonneg hT0.le _)
end TypeIAux
theorem LCB_typeI {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (α : ℕ → ℝ) (i g D : ℕ), 1 ≤ g₀ → 0 ≤ B →
      DB s B α → i ≤ 2 → 1 ≤ g → 1 ≤ D →
      LCB θ H T g₀ (dconv α (cutgt (A0 θ T) (sml i g D)))
        (C * B * ((1 + Real.log g) ^ 2 * dtau 2 D)) := by
  obtain ⟨C₁, hC₁, hb⟩ := TW0_typeI_bound H hH s
  have hε : 0 < eps θ := by unfold eps; linarith
  obtain ⟨T₁, hT₁⟩ := exists_four_log_pow_le (2 * s + 6 + 1) (by positivity : 0 < 36 * eps θ)
  refine ⟨8 * C₁, max T₁ (Real.exp 1), by positivity, ?_⟩
  intro T hT g₀ B α i g D hg₀ hB hα hi hg hD r Q hr hQ hgrQ
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : 2 ≤ T := two_le_of_exp_le hTe
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hLp := hT₁ T (le_trans (le_max_left _ _) hT)
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hrQ : (r : ℝ) * Q ≤ T ^ θ := by
    have h1 : r * Q ≤ g₀ * r * Q := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hg₀
    have h2 : ((r * Q : ℕ) : ℝ) ≤ ((g₀ * r * Q : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := le_trans h2 hgrQ
    push_cast at h3
    exact h3
  have hQθ : (Q : ℝ) ≤ T ^ θ := le_trans (le_mul_of_one_le_left hQ0.le hrR) hrQ
  have hA1 : 1 ≤ A0 θ T := Real.one_le_rpow hT1 (by unfold eps; linarith)
  have hAT : A0 θ T ≤ T := rpow_le_self_of_le_one hT1 (by linarith)
  have hA0 : 0 < A0 θ T := by linarith
  have hG0 : 0 ≤ (1 + Real.log g) ^ 2 * dtau 2 D := mul_nonneg (by positivity) (dtau_nonneg 2 D)
  have hCBG : 0 ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) :=
    mul_nonneg (mul_nonneg hC₁.le hB) hG0
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hforall : ∀ q ∈ Finset.Ioc Q (2 * Q), ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      ‖TW0 H (dconv α (cutgt (A0 θ T) (sml i g D))) (2 * π / (q * r * T)) ψ‖
        ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (2 * Real.sqrt Q * (4 * Real.log T)
          * (2 * Q * r * T / A0 θ T) * (4 * Real.log T) ^ (2 * s + 6)) := by
    intro q hq ψ hψ
    rw [Finset.mem_Ioc] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hWY : A0 θ T ≤ q * r * T :=
      le_trans hAT (le_mul_of_one_le_left hT0.le (one_le_mul_of_one_le_of_one_le hq1 hrR))
    have h := hb q ψ (by omega) hψ B α hB hα i g D r (A0 θ T) T hi hg hD hr hA1 hWY
    refine le_trans h ?_
    have hmono := typeI_char_mono (θ := θ) (by linarith) hTe (by omega : 1 ≤ q) hq.2 hr hrQ
      hA0 (2 * s + 6)
    calc C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (Real.sqrt q * (1 + Real.log q))
          * (q * r * T / A0 θ T) * (1 + Real.log (q * r * T)) ^ (2 * s + 6)
        = C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (Real.sqrt q * (1 + Real.log q)
          * (q * r * T / A0 θ T) * (1 + Real.log (q * r * T)) ^ (2 * s + 6)) := by ring
      _ ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (2 * Real.sqrt Q * (4 * Real.log T)
          * (2 * Q * r * T / A0 θ T) * (4 * Real.log T) ^ (2 * s + 6)) :=
          mul_le_mul_of_nonneg_left hmono hCBG
  have hM0 : 0 ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (2 * Real.sqrt Q
      * (4 * Real.log T) * (2 * Q * r * T / A0 θ T) * (4 * Real.log T) ^ (2 * s + 6)) :=
    mul_nonneg hCBG (by positivity)
  refine le_trans (P0_le_of_forall H _ r T Q hM0 hforall) ?_
  have harith := typeI_LC_arith (θ := θ) hT1 hQR hrR hQθ
    (by positivity : (0 : ℝ) ≤ (4 * Real.log T) ^ (2 * s + 6 + 1)) hLp
  have h0 : 0 ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (8 * (r * T * Q)) :=
    mul_nonneg hCBG (by positivity)
  calc 2 * (Q : ℝ) ^ 2 * (C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (2 * Real.sqrt Q
        * (4 * Real.log T) * (2 * Q * r * T / A0 θ T) * (4 * Real.log T) ^ (2 * s + 6)))
      = C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (2 * (Q : ℝ) ^ 2 * (2 * Real.sqrt Q
        * (2 * Q * r * T / A0 θ T) * (4 * Real.log T) ^ (2 * s + 6 + 1))) := by
        rw [pow_succ (4 * Real.log T) (2 * s + 6)]; ring
    _ ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D)
        * (8 * (r * T * ((Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))) :=
        mul_le_mul_of_nonneg_left harith hCBG
    _ ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D)
          * (8 * (r * T * ((Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))))
        + C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (8 * (r * T * Q)) :=
        le_add_of_nonneg_right h0
    _ = 8 * C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D)
        * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by ring
theorem SCB_typeI {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ)
    (A : ℝ) (hA : 0 < A) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (α : ℕ → ℝ) (i g D : ℕ), 1 ≤ g₀ → 0 ≤ B →
      DB s B α → i ≤ 2 → 1 ≤ g → 1 ≤ D →
      SCB θ H T A g₀ (dconv α (cutgt (Wsc θ T) (sml i g D)))
        (C * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * T ^ (-(1 / 8 : ℝ))) := by
  have _hA := hA
  obtain ⟨C₁, hC₁, hb⟩ := TW0_typeI_bound H hH s
  obtain ⟨T₁, hT₁⟩ := exists_four_log_pow_le (2 * s + 6 + 1) (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨T₂, hT₂⟩ := exists_mul_log_rpow_le 1 A one_pos (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨C₁, max (max T₁ T₂) (Real.exp 1), hC₁, ?_⟩
  intro T hT g₀ B α i g D hg₀ hB hα hi hg hD r q ψ hr hq hqA hgrq hψ
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : 2 ≤ T := two_le_of_exp_le hTe
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hLp := hT₁ T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have hqT : (q : ℝ) ≤ T ^ (1 / 8 : ℝ) := by
    have := hT₂ T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
    rw [one_mul] at this
    exact le_trans hqA this
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqr : (q : ℝ) * r ≤ T ^ θ := by
    have h1 : q * r ≤ g₀ * r * q := by
      rw [mul_assoc, mul_comm q r]; exact Nat.le_mul_of_pos_left _ hg₀
    have h2 : ((q * r : ℕ) : ℝ) ≤ ((g₀ * r * q : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := le_trans h2 hgrq
    push_cast at h3
    exact h3
  have hW1 : 1 ≤ Wsc θ T := Real.one_le_rpow hT1 (by unfold eps; linarith)
  have hWT : Wsc θ T ≤ T := rpow_le_self_of_le_one hT1 (by unfold eps; linarith)
  have hWY : Wsc θ T ≤ q * r * T :=
    le_trans hWT (le_mul_of_one_le_left hT0.le (one_le_mul_of_one_le_of_one_le hq1 hrR))
  have h := hb q ψ hq hψ B α hB hα i g D r (Wsc θ T) T hi hg hD hr hW1 hWY
  refine le_trans h ?_
  have hkey := typeI_SC_arith hθ hθ' hTe (by omega : 1 ≤ q) hr hqr hqT hLp
  have hG0 : 0 ≤ (1 + Real.log g) ^ 2 * dtau 2 D := mul_nonneg (by positivity) (dtau_nonneg 2 D)
  have h0 : 0 ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (q * r * T) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hB) hG0) (by positivity)
  calc C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (Real.sqrt q * (1 + Real.log q))
        * (q * r * T / Wsc θ T) * (1 + Real.log (q * r * T)) ^ (2 * s + 6)
      = C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (q * r * T)
        * (Real.sqrt q * (1 + Real.log q) * (1 + Real.log (q * r * T)) ^ (2 * s + 6)
          / Wsc θ T) := by ring
    _ ≤ C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * (q * r * T) * T ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey h0
    _ = C₁ * B * ((1 + Real.log g) ^ 2 * dtau 2 D) * T ^ (-(1 / 8 : ℝ)) * (q * r * T) := by ring
end BHB.Arith
end
end Src_BHB_Arith_TypeI
section Src_BHB_Arith_TypeIIAux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith.T2
theorem sum_norm_integral_le {G : ℝ → ℂ} (hG : Integrable G) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ q, 0 ≤ w q) (P : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ) (hF : ∀ q ψ, Continuous (F q ψ))
    (hFb : ∀ q ψ, ∃ b : ℝ, ∀ t, ‖F q ψ t‖ ≤ b) (D : ℝ)
    (hD : ∀ t, ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖F q ψ t‖ ≤ D) :
    ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖∫ t, G t * F q ψ t‖ ≤ (∫ t, ‖G t‖) * D := by
  have hint : ∀ q ψ, Integrable (fun t => ‖G t‖ * ‖F q ψ t‖) := by
    intro q ψ
    obtain ⟨b, hb⟩ := hFb q ψ
    refine Integrable.mul_bdd (c := b) hG.norm (hF q ψ).norm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb t
  have hint2 : ∀ q, Integrable (fun t => w q * ∑ ψ ∈ P q, ‖G t‖ * ‖F q ψ t‖) := fun q =>
    (integrable_finsetSum _ fun ψ _ => hint q ψ).const_mul _
  calc ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖∫ t, G t * F q ψ t‖
      ≤ ∑ q ∈ S, w q * ∑ ψ ∈ P q, ∫ t, ‖G t‖ * ‖F q ψ t‖ := by
        refine Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (hw q)
        refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∫ t, ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖G t‖ * ‖F q ψ t‖ := by
        rw [integral_finsetSum _ fun q _ => hint2 q]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul, integral_finsetSum _ fun ψ _ => hint q ψ]
    _ = ∫ t, ‖G t‖ * ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖F q ψ t‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ψ _ => ?_
        ring
    _ ≤ ∫ t, ‖G t‖ * D := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => ?_) (hG.norm.mul_const D)
          (Filter.Eventually.of_forall fun t => ?_)
        · exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun q _ =>
            mul_nonneg (hw q) (Finset.sum_nonneg fun ψ _ => norm_nonneg _))
        · exact mul_le_mul_of_nonneg_left (hD t) (norm_nonneg _)
    _ = (∫ t, ‖G t‖) * D := integral_mul_const _ _
theorem norm_exp_I_mul (t x : ℝ) : ‖Complex.exp (I * t * x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp
def tpoly (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ m ∈ S, α m * Complex.exp (I * t * Real.log m) * ψ (m : ZMod q)
theorem continuous_tpoly (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    Continuous (tpoly S α ψ) := by
  unfold tpoly
  fun_prop
theorem norm_tpoly_le (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖tpoly S α ψ t‖ ≤ ∑ m ∈ S, ‖α m‖ := by
  unfold tpoly
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul, norm_exp_I_mul, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ψ _)
theorem mellin_sep {G : ℝ → ℂ} (hG : Integrable G) (Hx : ℝ → ℂ)
    (hHx : ∀ x : ℝ, 0 < x → Hx x = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x))
    (S₁ S₂ : Finset ℕ) (h₁ : ∀ m ∈ S₁, 1 ≤ m) (h₂ : ∀ n ∈ S₂, 1 ≤ n) (α β : ℕ → ℂ) {c : ℝ}
    (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ∑ m ∈ S₁, ∑ n ∈ S₂, α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
      = ∫ t : ℝ, G t * (Complex.exp (I * t * Real.log c) * tpoly S₁ α ψ t * tpoly S₂ β ψ t) := by
  have hi : ∀ (z : ℂ) (x : ℝ), Integrable (fun t : ℝ => z * (G t * Complex.exp (I * t * x))) := by
    intro z x
    refine (Integrable.mul_bdd (c := 1) hG ?_ ?_).const_mul z
    · exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (I * t * x)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => (norm_exp_I_mul t x).le
  have h1 : ∀ m ∈ S₁, ∀ n ∈ S₂,
      α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
        = ∫ t : ℝ, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) := by
    intro m hm n hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast h₁ m hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast h₂ n hn
    rw [integral_const_mul, hHx _ (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul hc.ne' hm'.ne']
  calc ∑ m ∈ S₁, ∑ n ∈ S₂, α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
      = ∑ m ∈ S₁, ∑ n ∈ S₂, ∫ t : ℝ, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => h1 m hm n hn
    _ = ∑ m ∈ S₁, ∫ t : ℝ, ∑ n ∈ S₂, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        Finset.sum_congr rfl fun m _ => (integral_finsetSum _ fun n _ => hi _ _).symm
    _ = ∫ t : ℝ, ∑ m ∈ S₁, ∑ n ∈ S₂, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hi _ _).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [tpoly]
        rw [mul_assoc (Complex.exp _), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
        ring
open scoped Classical in
theorem mellin_core {G : ℝ → ℂ} (hG : Integrable G) (Hx : ℝ → ℂ)
    (hHx : ∀ x : ℝ, 0 < x → Hx x = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x))
    (Q M₁ N₁ M₂ N₂ : ℕ) (α β : ℕ → ℂ) (c : ℕ → ℝ) (hc : ∀ q ∈ Finset.Icc 1 Q, 0 < c q) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c q * m * n)‖
      ≤ (∫ t, ‖G t‖) * (Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2)) := by
  set F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ := fun q ψ t =>
    Complex.exp (I * t * Real.log (c q)) * tpoly (Finset.Ioc M₁ (M₁ + N₁)) α ψ t
      * tpoly (Finset.Ioc M₂ (M₂ + N₂)) β ψ t with hF
  have hnF : ∀ q (ψ : DirichletCharacter ℂ q) t, ‖F q ψ t‖
      = ‖tpoly (Finset.Ioc M₁ (M₁ + N₁)) α ψ t‖ * ‖tpoly (Finset.Ioc M₂ (M₂ + N₂)) β ψ t‖ := by
    intro q ψ t
    simp only [hF, norm_mul, norm_exp_I_mul, one_mul]
  have h1 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c q * m * n)‖
      = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∫ t : ℝ, G t * F q ψ t‖ := by
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [mellin_sep hG Hx hHx _ _ (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
      (fun n hn => by rw [Finset.mem_Ioc] at hn; omega) α β (hc q hq) ψ]
  rw [h1]
  refine sum_norm_integral_le hG _ _ (fun q => by positivity) _ F ?_ ?_ _ ?_
  · intro q ψ
    simp only [hF]
    exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (I * t * Real.log (c q))).mul
      (continuous_tpoly _ _ _)).mul (continuous_tpoly _ _ _)
  · intro q ψ
    refine ⟨(∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖,
      fun t => ?_⟩
    rw [hnF]
    exact mul_le_mul (norm_tpoly_le _ _ _ _) (norm_tpoly_le _ _ _ _) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => norm_nonneg _)
  · intro t
    have h := large_sieve_bilinear Q M₁ N₁ M₂ N₂ (fun m => α m * Complex.exp (I * t * Real.log m))
      (fun n => β n * Complex.exp (I * t * Real.log n))
    simp only [norm_mul, norm_exp_I_mul, mul_one] at h
    simp only [hnF, tpoly]
    exact h
theorem sqrt_sum_div_le (S : Finset ℕ) (α : ℕ → ℂ) (M : ℕ) (hM : ∀ m ∈ S, M + 1 ≤ m) :
    Real.sqrt (∑ m ∈ S, ‖α m / (m : ℂ) ^ 2‖ ^ 2)
      ≤ 1 / ((M : ℝ) + 1) ^ 2 * Real.sqrt (∑ m ∈ S, ‖α m‖ ^ 2) := by
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h1 : ∑ m ∈ S, ‖α m / (m : ℂ) ^ 2‖ ^ 2
      ≤ (1 / ((M : ℝ) + 1) ^ 2) ^ 2 * ∑ m ∈ S, ‖α m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : (M : ℝ) + 1 ≤ m := by exact_mod_cast hM m hm
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hM0 hm'
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hM0.le hm' 2)) 2
  refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
theorem min_sq_bounds {X P : ℝ} (hX : 1 ≤ X) (hP : 1 ≤ P) :
    min 1 ((X / P) ^ 2) * P ≤ X ∧ min 1 ((X / P) ^ 2) * Real.sqrt P ≤ Real.sqrt X := by
  have hP0 : 0 < P := by linarith
  have hX0 : 0 < X := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  rcases le_or_gt P X with h | h
  · have hu : min 1 ((X / P) ^ 2) ≤ 1 := min_le_left _ _
    constructor
    · calc min 1 ((X / P) ^ 2) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hu hP0.le
        _ ≤ X := by linarith
    · calc min 1 ((X / P) ^ 2) * Real.sqrt P ≤ 1 * Real.sqrt P :=
            mul_le_mul_of_nonneg_right hu hsP.le
        _ ≤ Real.sqrt X := by rw [one_mul]; exact Real.sqrt_le_sqrt h
  · have hr1 : X / P ≤ 1 := by rw [div_le_one hP0]; exact h.le
    have hr0 : 0 ≤ X / P := by positivity
    have hu : min 1 ((X / P) ^ 2) ≤ X / P := le_trans (min_le_right _ _) (by nlinarith)
    constructor
    · calc min 1 ((X / P) ^ 2) * P ≤ X / P * P := mul_le_mul_of_nonneg_right hu hP0.le
        _ = X := div_mul_cancel₀ _ hP0.ne'
    · calc min 1 ((X / P) ^ 2) * Real.sqrt P ≤ X / P * Real.sqrt P :=
            mul_le_mul_of_nonneg_right hu hsP.le
        _ = X / Real.sqrt P := by
            rw [div_mul_eq_mul_div, div_eq_div_iff hP0.ne' hsP.ne', mul_assoc,
              Real.mul_self_sqrt hP0.le]
        _ ≤ Real.sqrt X := by
            rw [div_le_iff₀ hsP]
            calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
              _ ≤ Real.sqrt X * Real.sqrt P :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) (Real.sqrt_nonneg _)
theorem sqrt_add_sq_le {M Q : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    Real.sqrt (M + Q ^ 2) ≤ Real.sqrt M + Q := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hM
  have h2 := Real.sqrt_nonneg M
  nlinarith [mul_nonneg h2 hQ]
theorem box_term_le {X A M N Q : ℝ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMA : M ≤ A)
    (hNA : N ≤ A) (hQ : 0 ≤ Q) :
    min 1 ((X / (M * N)) ^ 2) * Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2)) * Real.sqrt (M * N)
      ≤ 2 * (X + Q * Real.sqrt (X * A) + Q ^ 2 * Real.sqrt X) := by
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hP : 1 ≤ M * N := by nlinarith
  obtain ⟨h1, h2⟩ := min_sq_bounds hX hP
  set u : ℝ := min 1 ((X / (M * N)) ^ 2) with hu
  have hu0 : 0 ≤ u := le_min zero_le_one (sq_nonneg _)
  have hsM : Real.sqrt M ≤ Real.sqrt A := Real.sqrt_le_sqrt hMA
  have hsN : Real.sqrt N ≤ Real.sqrt A := Real.sqrt_le_sqrt hNA
  have hsP : Real.sqrt (M * N) = Real.sqrt M * Real.sqrt N := Real.sqrt_mul hM0 N
  have hsXA : Real.sqrt (X * A) = Real.sqrt X * Real.sqrt A := Real.sqrt_mul hX0 A
  have hsq : Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2))
      ≤ (Real.sqrt M + Q) * (Real.sqrt N + Q) := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul (sqrt_add_sq_le hM0 hQ) (sqrt_add_sq_le hN0 hQ) (Real.sqrt_nonneg _)
      (by positivity)
  have h3 : Real.sqrt (M * N) * Real.sqrt (M * N) = M * N := Real.mul_self_sqrt (by positivity)
  have hsP0 : 0 ≤ Real.sqrt (M * N) := Real.sqrt_nonneg _
  have hsX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hsA0 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hsM0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hsN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  calc u * Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2)) * Real.sqrt (M * N)
      ≤ u * ((Real.sqrt M + Q) * (Real.sqrt N + Q)) * Real.sqrt (M * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hu0) hsP0
    _ = u * (M * N) + (u * Real.sqrt (M * N)) * (Q * (Real.sqrt M + Real.sqrt N))
          + (u * Real.sqrt (M * N)) * Q ^ 2 := by
        have e : M * N = (Real.sqrt M * Real.sqrt N) * (Real.sqrt M * Real.sqrt N) := by
          rw [← hsP, h3]
        rw [hsP, e]; ring
    _ ≤ X + Real.sqrt X * (Q * (Real.sqrt A + Real.sqrt A)) + Real.sqrt X * Q ^ 2 := by
        have ha : (u * Real.sqrt (M * N)) * (Q * (Real.sqrt M + Real.sqrt N))
            ≤ Real.sqrt X * (Q * (Real.sqrt A + Real.sqrt A)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left (add_le_add hsM hsN) hQ) (by positivity)
            hsX0
        have hb : (u * Real.sqrt (M * N)) * Q ^ 2 ≤ Real.sqrt X * Q ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        linarith
    _ ≤ 2 * (X + Q * Real.sqrt (X * A) + Q ^ 2 * Real.sqrt X) := by
        rw [hsXA]
        have : 0 ≤ Q ^ 2 * Real.sqrt X := by positivity
        nlinarith
theorem DB_of_box {α : ℕ → ℝ} {M : ℕ} (hα : ∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) :
    DB 1 (∑ m ∈ Finset.Ico M (2 * M), |α m|) α := by
  intro n
  have hB : 0 ≤ ∑ m ∈ Finset.Ico M (2 * M), |α m| := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  by_cases h : α n = 0
  · rw [h, abs_zero]
    exact mul_nonneg (mul_nonneg hB (by positivity)) (dtau_nonneg 1 n)
  · obtain ⟨h1, h2⟩ := hα n h
    rw [dtau_one (by omega), mul_one, pow_one]
    have h3 : |α n| ≤ ∑ m ∈ Finset.Ico M (2 * M), |α m| :=
      Finset.single_le_sum (f := fun m => |α m|) (fun m _ => abs_nonneg _)
        (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    nlinarith
theorem TW0_box {H : ℝ → ℝ} (hH : Adm H) {α β : ℕ → ℝ} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hα : ∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) (hβ : ∀ n, β n ≠ 0 → N ≤ n ∧ n < 2 * N) {c : ℝ}
    (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    TW0 H (dconv α β) c ψ
      = ∑ m ∈ Finset.Ioc (M - 1) (M - 1 + M), ∑ n ∈ Finset.Ioc (N - 1) (N - 1 + N),
        (α m : ℂ) * (β n : ℂ) * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c * m * n) : ℂ) := by
  rw [(TW0_dconv hH (DB_of_box hα) (DB_of_box hβ) hc ψ).2]
  rw [tsum_eq_sum (s := Finset.Ioc (M - 1) (M - 1 + M) ×ˢ Finset.Ioc (N - 1) (N - 1 + N)),
    Finset.sum_product]
  intro p hp
  rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
  by_cases h1 : α p.1 = 0
  · simp [h1]
  by_cases h2 : β p.2 = 0
  · simp [h2]
  exfalso
  have := hα _ h1
  have := hβ _ h2
  omega
theorem eps_pos {θ : ℝ} (hθ' : θ < 1 / 2) : 0 < eps θ := by unfold eps; linarith
theorem X0_eq {θ T : ℝ} (hT : 0 < T) : X0 θ T = T * T ^ θ * T ^ (2 * eps θ) := by
  unfold X0
  rw [Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]
theorem TW0_tail {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (b : ℕ → ℝ), 1 ≤ g₀ → 0 ≤ B →
      DB s B b → SuppGt (X0 θ T / g₀) b → ∀ (r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ r →
      1 ≤ q → ((g₀ * r * q : ℕ) : ℝ) ≤ 2 * T ^ θ →
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ C * B / T ^ 3 := by
  have hε := eps_pos hθ'
  set K₁ : ℕ := ⌈(4 * (s : ℝ) + 5) / (2 * eps θ)⌉₊ with hK₁
  have hK₁' : 4 * (s : ℝ) + 5 ≤ 2 * eps θ * K₁ := by
    have h := Nat.le_ceil ((4 * (s : ℝ) + 5) / (2 * eps θ))
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  obtain ⟨CK, hCK, hdec⟩ := hH.decay' (K₁ + (2 * s + 2))
  obtain ⟨C', hC', htd⟩ := DB.tsum_decay_le s
  have hpi := Real.pi_gt_three
  refine ⟨CK * C', 2 * π, by positivity, by linarith, ?_⟩
  intro T hT g₀ B b hg₀ hB hb hsupp r q ψ hr hq hgrq
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hg0 : (0 : ℝ) < g₀ := by linarith
  have hgrq' : (g₀ : ℝ) * r * q ≤ 2 * T ^ θ := by exact_mod_cast hgrq
  have hqr1 : (1 : ℝ) ≤ q * r := by nlinarith
  have hTθ : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  set c : ℝ := 2 * π / (q * r * T) with hc
  have hc0 : 0 < c := by positivity
  set X : ℝ := q * r * T / (2 * π) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    nlinarith
  have hX0 : 0 < X := by linarith
  have hcX : ∀ m : ℕ, c * m = m / X := by
    intro m; rw [hc, hX]; field_simp
  set D : ℝ := T ^ (2 * eps θ) with hD
  have hD1 : 1 ≤ D := Real.one_le_rpow hT1 (by positivity)
  have hD0 : 0 < D := by linarith
  have hXT : X ≤ T ^ 2 := by
    rw [hX, div_le_iff₀ (by positivity)]
    have h1 : (q : ℝ) * r ≤ g₀ * r * q := by nlinarith
    have h2 : (q : ℝ) * r ≤ 2 * T := by linarith
    have h3 : (q : ℝ) * r * T ≤ 2 * T * T := mul_le_mul_of_nonneg_right h2 hT0.le
    nlinarith [sq_nonneg T]
  have hpt : ∀ m : ℕ, |b m| * |H (c * m)|
      ≤ CK / D ^ K₁ * (|b m| / (1 + m / X) ^ (2 * s + 2)) := by
    intro m
    by_cases hbm : b m = 0
    · simp [hbm]
    have hm : X0 θ T / g₀ < m := by
      by_contra h
      exact hbm (hsupp m (not_lt.mp h))
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hcm : D ≤ 1 + c * m := by
      have h1 : D * (q * r * T) * g₀ ≤ 2 * X0 θ T := by
        rw [X0_eq hT0]
        have := mul_le_mul_of_nonneg_left hgrq' (mul_pos hD0 hT0).le
        nlinarith
      have h2 : X0 θ T < m * g₀ := (div_lt_iff₀ hg0).mp hm
      have h3 : D * (q * r * T) * g₀ < 2 * π * m * g₀ := by
        have : (0 : ℝ) ≤ m * g₀ := by positivity
        nlinarith
      have h4 : D * (q * r * T) < 2 * π * m := lt_of_mul_lt_mul_right h3 hg0.le
      have h5 : D < c * m := by
        rw [hc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        exact h4
      linarith
    have hcm0 : 0 ≤ c * m := by positivity
    have h1 := hdec (c * m) hcm0
    have h6 : CK / (1 + c * m) ^ (K₁ + (2 * s + 2))
        ≤ CK / D ^ K₁ * (1 / (1 + m / X) ^ (2 * s + 2)) := by
      rw [pow_add, hcX, div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left hCK.le (by positivity) ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0.le ?_ _) (by positivity)
      rw [← hcX]; exact hcm
    calc |b m| * |H (c * m)| ≤ |b m| * (CK / D ^ K₁ * (1 / (1 + m / X) ^ (2 * s + 2))) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h6) (abs_nonneg _)
      _ = _ := by ring
  have hsum_g : Summable (fun m : ℕ => |b m| / (1 + m / X) ^ (2 * s + 2)) := by
    have h0 := hb.summable_decay (c := 1 / X) (by positivity)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h0
    have e : 1 + 1 / X * m = 1 + m / X := by ring
    rw [e]
    have h1 : (1 : ℝ) ≤ 1 + m / X := by
      have : (0 : ℝ) ≤ m / X := by positivity
      linarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ h1 (by omega))
  have hsumL : Summable (fun m : ℕ => |b m| * |H (c * m)|) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hpt (hsum_g.mul_left _)
  have h2 : ∑' m : ℕ, |b m| * |H (c * m)|
      ≤ CK / D ^ K₁ * ∑' m : ℕ, |b m| / (1 + m / X) ^ (2 * s + 2) := by
    rw [← tsum_mul_left]
    exact hsumL.tsum_le_tsum hpt (hsum_g.mul_left _)
  have h3 := htd B b hB hb X hX1
  have hlogX : 1 + Real.log X ≤ X := by
    have h := Real.add_one_le_exp (Real.log X)
    rw [Real.exp_log hX0] at h
    linarith
  have hlog0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX1
    linarith
  have h4 : X * (1 + Real.log X) ^ (2 * s) ≤ T ^ (4 * s + 2) := by
    calc X * (1 + Real.log X) ^ (2 * s) ≤ X * X ^ (2 * s) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogX _) hX0.le
      _ = X ^ (2 * s + 1) := by ring
      _ ≤ (T ^ 2) ^ (2 * s + 1) := pow_le_pow_left₀ hX0.le hXT _
      _ = T ^ (4 * s + 2) := by rw [← pow_mul]; ring_nf
  have h5 : T ^ (4 * s + 5) ≤ D ^ K₁ := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
  have hT5 : (0 : ℝ) < T ^ (4 * s + 5) := by positivity
  calc ‖TW0 H b c ψ‖ ≤ ∑' m : ℕ, |b m| * |H (c * m)| := norm_TW0_le hH hb hc0 ψ
    _ ≤ CK / D ^ K₁ * ∑' m : ℕ, |b m| / (1 + m / X) ^ (2 * s + 2) := h2
    _ ≤ CK / D ^ K₁ * (C' * B * X * (1 + Real.log X) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ CK / T ^ (4 * s + 5) * (C' * B * T ^ (4 * s + 2)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left hCK.le hT5 h5) ?_ (by positivity)
          (by positivity)
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC'.le hB)
        linarith
    _ = CK * C' * B / T ^ 3 := by
        have e : T ^ (4 * s + 5) = T ^ (4 * s + 2) * T ^ 3 := by rw [← pow_add]
        rw [e]
        field_simp
theorem P0_sum_le {H : ℝ → ℝ} (hH : Adm H) {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ)
    (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) {r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hT : 0 < T)
    (Q : ℕ) :
    P0 H (fun m => ∑ i ∈ S, b i m) r T Q ≤ ∑ i ∈ S, P0 H (b i) r T Q := by
  classical
  unfold P0
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
  rw [Finset.mem_Ioc] at hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [TW0_sum hH S b hb (by positivity) ψ]
  exact norm_sum_le _ _
theorem dconv_sum_sum {ι κ : Type*} (S : Finset ι) (S' : Finset κ) (a : ι → ℕ → ℝ)
    (b : κ → ℕ → ℝ) :
    dconv (fun n => ∑ i ∈ S, a i n) (fun n => ∑ j ∈ S', b j n)
      = fun m => ∑ p ∈ S ×ˢ S', dconv (a p.1) (b p.2) m := by
  funext m
  simp only [dconv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_product]
def dy (a : ℕ → ℝ) (j : ℕ) (n : ℕ) : ℝ := if 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) then a n else 0
theorem dy_ne_zero {a : ℕ → ℝ} {j m : ℕ} (h : dy a j m ≠ 0) : 2 ^ j ≤ m ∧ m < 2 * 2 ^ j := by
  unfold dy at h
  split_ifs at h with h1
  · rw [pow_succ] at h1; omega
  · exact absurd rfl h
theorem DB_dy {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (hB : 0 ≤ B) (j : ℕ) :
    DB s B (dy a j) := by
  intro n
  unfold dy
  split_ifs
  · exact ha n
  · rw [abs_zero]
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) (dtau_nonneg s n)
theorem sqrt_sum_dy_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (hB : 0 ≤ B) {A T : ℝ}
    (hsupp : SuppLe A a) (hAT : A ≤ T) (hT : Real.exp 1 ≤ T) (j : ℕ) :
    Real.sqrt (∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2)
      ≤ if (2 : ℝ) ^ j ≤ A then
          2 * B * (3 * Real.log T) ^ (2 * s + s * s) * Real.sqrt ((2 : ℝ) ^ j) else 0 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  split_ifs with h
  · have h1 := (DB_dy ha hB j).sum_sq_le hB (2 * 2 ^ j)
    have hsub : Finset.Ico (2 ^ j) (2 * 2 ^ j) ⊆ Finset.Icc 1 (2 * 2 ^ j) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_Icc]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have h2 : ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 (2 * 2 ^ j), dy a j m ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hlog : 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) ≤ 3 * Real.log T := by
      push_cast
      rw [Real.log_mul (by norm_num) hp.ne']
      have h3 : Real.log ((2 : ℝ) ^ j) ≤ Real.log T := Real.log_le_log hp (le_trans h hAT)
      have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hlog0 : 0 ≤ 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by
      have := Real.log_natCast_nonneg (2 * 2 ^ j)
      linarith
    have h3L : 1 ≤ 3 * Real.log T := by linarith
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, le_trans h2 (le_trans h1 ?_)⟩
    have h5 : (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
        ≤ ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 := by
      calc (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
          ≤ (3 * Real.log T) ^ (2 * s + s * s) := pow_le_pow_left₀ hlog0 hlog _
        _ ≤ ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 :=
            le_self_pow₀ (one_le_pow₀ h3L) (by norm_num)
    have h6 : B ^ 2 * ((2 * 2 ^ j : ℕ) : ℝ) * (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
        ≤ B ^ 2 * ((2 * 2 ^ j : ℕ) : ℝ) * ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have e : (2 * B * (3 * Real.log T) ^ (2 * s + s * s) * Real.sqrt ((2 : ℝ) ^ j)) ^ 2
        = B ^ 2 * (4 * 2 ^ j) * ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; ring
    rw [e]
    refine le_trans h6 ?_
    push_cast
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)) (sq_nonneg _)
    linarith
  · have h0 : ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have hm' : A < (m : ℝ) := by
        rw [not_le] at h
        have : ((2 ^ j : ℕ) : ℝ) ≤ m := by exact_mod_cast hm.1
        push_cast at this
        linarith
      unfold dy
      rw [hsupp m hm']
      simp
    rw [h0, Real.sqrt_zero]
theorem typeII_arith {θ : ℝ} (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) {r Q : ℕ} (hr : 1 ≤ r)
    (hQ : 1 ≤ Q) (hQT : (Q : ℝ) ≤ T ^ θ) :
    (Q : ℝ) * r * T + Q * Real.sqrt ((Q : ℝ) * r * T * A0 θ T)
        + (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T)
      ≤ 2 * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by
  have hε := eps_pos hθ'
  have hT0 : 0 < T := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = T ^ (1 - eps θ) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.rpow_pos_of_pos hT0 _
  have hWe : W = T * T ^ (-eps θ) := by
    rw [hW, sub_eq_add_neg, Real.rpow_add hT0, Real.rpow_one]
  have hQ32 : (Q : ℝ) ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ0,
      Real.rpow_one]
  have h1 : T * A0 θ T ≤ W ^ 2 := by
    unfold A0
    rw [hW, ← Real.rpow_natCast (T ^ (1 - eps θ)) 2, ← Real.rpow_mul hT0.le]
    nth_rewrite 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have h2 : (Q : ℝ) * Real.sqrt T ≤ W := by
    calc (Q : ℝ) * Real.sqrt T ≤ T ^ θ * Real.sqrt T :=
          mul_le_mul_of_nonneg_right hQT (Real.sqrt_nonneg _)
      _ = T ^ (θ + 1 / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
      _ ≤ W := by
          rw [hW]
          exact Real.rpow_le_rpow_of_exponent_le hT (by unfold eps at *; linarith)
  have h3 : Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Real.sqrt Q * (r * W) := by
    have h : (Q : ℝ) * r * T * A0 θ T ≤ Q * (r * W) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h1 (mul_pos hQ0 hr0).le
      have h' : (Q : ℝ) * r * W ^ 2 ≤ Q * (r * r) * W ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hQ0.le) (sq_nonneg _)
        nlinarith
      nlinarith
    calc Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Real.sqrt (Q * (r * W) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt Q * (r * W) := by
          rw [Real.sqrt_mul hQ0.le, Real.sqrt_sq (by positivity)]
  have h4 : Real.sqrt ((Q : ℝ) * r * T) ≤ Real.sqrt Q * (r * Real.sqrt T) := by
    have h : (Q : ℝ) * r * T ≤ Q * (r * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT0.le]
      have h' : (Q : ℝ) * r * T ≤ Q * (r * r) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hQ0.le) hT0.le
      nlinarith
    calc Real.sqrt ((Q : ℝ) * r * T) ≤ Real.sqrt (Q * (r * Real.sqrt T) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt Q * (r * Real.sqrt T) := by
          rw [Real.sqrt_mul hQ0.le, Real.sqrt_sq (by positivity)]
  rw [hQ32]
  have h5 : (Q : ℝ) * Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Q * Real.sqrt Q * r * W := by
    have := mul_le_mul_of_nonneg_left h3 hQ0.le
    linarith
  have h6 : (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T) ≤ Q * Real.sqrt Q * r * W := by
    calc (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T)
        ≤ (Q : ℝ) ^ 2 * (Real.sqrt Q * (r * Real.sqrt T)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Q * Real.sqrt Q * r * (Q * Real.sqrt T) := by ring
      _ ≤ Q * Real.sqrt Q * r * W := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [hWe] at h5 h6
  have h7 : 0 ≤ (Q : ℝ) * r * T := by positivity
  linarith
theorem box_combine {C₁ mn sq Sa Sb Ra Rb : ℝ} {pa pb : Prop} [Decidable pa] [Decidable pb]
    (hC₁ : 0 ≤ C₁) (hmn : 0 ≤ mn) (hsq : 0 ≤ sq) (hSa0 : 0 ≤ Sa) (hSb0 : 0 ≤ Sb) (hRa : 0 ≤ Ra)
    (ha : Sa ≤ if pa then Ra else 0) (hb : Sb ≤ if pb then Rb else 0) :
    C₁ * mn * sq * Sa * Sb ≤ if pa ∧ pb then C₁ * mn * sq * Ra * Rb else 0 := by
  by_cases h1 : pa
  · by_cases h2 : pb
    · rw [if_pos ⟨h1, h2⟩]
      rw [if_pos h1] at ha
      rw [if_pos h2] at hb
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb hSb0 (by positivity)
    · rw [if_neg (fun h => h2 h.2)]
      rw [if_neg h2] at hb
      rw [le_antisymm hb hSb0, mul_zero]
  · rw [if_neg (fun h => h1 h.1)]
    rw [if_neg h1] at ha
    rw [le_antisymm ha hSa0, mul_zero, zero_mul]
theorem suppGt_mono {X Y : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) (h : Y ≤ X) : SuppGt Y a :=
  fun n hn => ha n (le_trans hn h)
theorem SuppGt_cut {X : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) (Y : ℝ) : SuppGt X (cut Y a) := by
  intro n hn
  unfold cut
  split_ifs
  · exact ha n hn
  · rfl
theorem LCB_add {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {g₀ : ℕ}
    {b₁ b₂ : ℕ → ℝ} {K₁ K₂ : ℝ} (hb₁ : ∃ (s : ℕ) (B : ℝ), DB s B b₁)
    (hb₂ : ∃ (s : ℕ) (B : ℝ), DB s B b₂) (h₁ : LCB θ H T g₀ b₁ K₁) (h₂ : LCB θ H T g₀ b₂ K₂) :
    LCB θ H T g₀ (fun m => b₁ m + b₂ m) (K₁ + K₂) := by
  have h := LCB.sum (θ := θ) hH hT (g₀ := g₀) (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then b₁ else b₂) (fun i => if i = 0 then K₁ else K₂)
    (by intro i _; fin_cases i <;> simpa) (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h
theorem X0_le_A0_mul_sqrt {θ T : ℝ} (hθ' : θ < 1 / 2) (hT : 1 ≤ T) :
    X0 θ T ≤ A0 θ T * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  unfold X0 A0
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT (by unfold eps; linarith)
end BHB.Arith.T2
end
end Src_BHB_Arith_TypeIIAux1
section Src_BHB_Arith_TypeII
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Arith
open scoped Classical in
theorem mellin_bilinear (H : ℝ → ℝ) (hH : Adm H) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q M₁ N₁ M₂ N₂ : ℕ) (α β : ℕ → ℂ) (c : ℕ → ℝ) (c₁ : ℝ), 0 < c₁ →
      (∀ q ∈ Finset.Icc 1 Q, c₁ ≤ c q) →
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)‖
      ≤ C * min 1 (1 / (c₁ * (M₁ + 1) * (M₂ + 1)) ^ 2)
          * Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) := by
  obtain ⟨G₀, hG₀, hrep₀⟩ := hH.mellin0
  obtain ⟨G₂, hG₂, hrep₂⟩ := hH.mellin2
  have hI₀ : 0 ≤ ∫ t, ‖G₀ t‖ := integral_nonneg fun t => norm_nonneg _
  have hI₂ : 0 ≤ ∫ t, ‖G₂ t‖ := integral_nonneg fun t => norm_nonneg _
  refine ⟨max (∫ t, ‖G₀ t‖) (∫ t, ‖G₂ t‖) + 1,
    lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_of_le_left hI₀)), ?_⟩
  intro Q M₁ N₁ M₂ N₂ α β c c₁ hc₁ hc
  have hcq : ∀ q ∈ Finset.Icc 1 Q, 0 < c q := fun q hq => lt_of_lt_of_le hc₁ (hc q hq)
  set LS : ℝ := Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2)) with hLS
  set Sa : ℝ := Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2) with hSa
  set Sb : ℝ := Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) with hSb
  have hLS0 : 0 ≤ LS := Real.sqrt_nonneg _
  have hSa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  set C : ℝ := max (∫ t, ‖G₀ t‖) (∫ t, ‖G₂ t‖) + 1 with hC
  have hC0 : (∫ t, ‖G₀ t‖) ≤ C := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hC2 : (∫ t, ‖G₂ t‖) ≤ C := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨Sf, hSf⟩ : ∃ Sf : (q : ℕ) → DirichletCharacter ℂ q → ℝ, ∀ q ψ, Sf q ψ
      = ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)‖ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Zf, hZf⟩ : ∃ Zf : (q : ℕ) → DirichletCharacter ℂ q → ℝ, ∀ q ψ, Zf q ψ
      = ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          α m / (m : ℂ) ^ 2 * (β n / (n : ℂ) ^ 2) * ψ (m : ZMod q) * ψ (n : ZMod q)
            * ((((c q * m * n) ^ 2 * H (c q * m * n) : ℝ)) : ℂ)‖ :=
    ⟨_, fun _ _ => rfl⟩
  have hA := T2.mellin_core hG₀ (fun x => (H x : ℂ)) hrep₀ Q M₁ N₁ M₂ N₂ α β c hcq
  have hB := T2.mellin_core hG₂ (fun x => ((x ^ 2 * H x : ℝ) : ℂ)) hrep₂ Q M₁ N₁ M₂ N₂
    (fun m => α m / (m : ℂ) ^ 2) (fun n => β n / (n : ℂ) ^ 2) c hcq
  simp only [← hSf] at hA ⊢
  simp only [← hZf] at hB
  rw [← hLS, ← hSa] at hA
  rw [← hLS] at hB
  have key : ∀ q ∈ Finset.Icc 1 Q, ∀ ψ : DirichletCharacter ℂ q,
      Sf q ψ ≤ 1 / c₁ ^ 2 * Zf q ψ := by
    intro q hq ψ
    have hq0 := hcq q hq
    have e : ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)
        = ((1 / c q ^ 2 : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m / (m : ℂ) ^ 2 * (β n / (n : ℂ) ^ 2) * ψ (m : ZMod q) * ψ (n : ZMod q)
              * ((((c q * m * n) ^ 2 * H (c q * m * n) : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm0 : (m : ℂ) ≠ 0 := by
        rw [Finset.mem_Ioc] at hm; exact_mod_cast (by omega : m ≠ 0)
      have hn0 : (n : ℂ) ≠ 0 := by
        rw [Finset.mem_Ioc] at hn; exact_mod_cast (by omega : n ≠ 0)
      have hc0 : ((c q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      push_cast
      field_simp
    rw [hSf, hZf, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (pow_pos hc₁ 2) (pow_le_pow_left₀ hc₁.le (hc q hq) 2))
      (norm_nonneg _)
  have hB' : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ 1 / c₁ ^ 2 * ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Zf q ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hw : (0 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
            Sf q ψ
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
            1 / c₁ ^ 2 * Zf q ψ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => key q hq ψ) hw
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hSa' := T2.sqrt_sum_div_le (Finset.Ioc M₁ (M₁ + N₁)) α M₁
    (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
  have hSb' := T2.sqrt_sum_div_le (Finset.Ioc M₂ (M₂ + N₂)) β M₂
    (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
  rw [← hSa] at hSa'
  rw [← hSb] at hSb'
  have hx : 1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2
      = 1 / c₁ ^ 2 * (1 / ((M₁ : ℝ) + 1) ^ 2) * (1 / ((M₂ : ℝ) + 1) ^ 2) := by
    rw [mul_pow, mul_pow]; field_simp
  have hB2 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ C * (1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2) * LS * Sa * Sb := by
    refine le_trans hB' ?_
    have h3 : (∫ t, ‖G₂ t‖) * (LS
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m / (m : ℂ) ^ 2‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n / (n : ℂ) ^ 2‖ ^ 2))
        ≤ C * (LS * (1 / ((M₁ : ℝ) + 1) ^ 2 * Sa) * (1 / ((M₂ : ℝ) + 1) ^ 2 * Sb)) := by
      refine mul_le_mul hC2 ?_ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hSa' hLS0) hSb' (Real.sqrt_nonneg _)
        (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (le_trans hB h3) (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 2)
    refine le_trans h4 (le_of_eq ?_)
    rw [hx]; ring
  have hA2 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ C * 1 * LS * Sa * Sb := by
    refine le_trans hA (le_trans (mul_le_mul_of_nonneg_right hC0 (by positivity)) (le_of_eq ?_))
    ring
  rcases le_total 1 (1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2) with h | h
  · rw [min_eq_left h]; exact hA2
  · rw [min_eq_right h]; exact hB2
theorem P0_box_le (H : ℝ → ℝ) (hH : Adm H) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (r Q M N : ℕ) (α β : ℕ → ℝ), 0 < T → 1 ≤ r → 1 ≤ Q → 1 ≤ M → 1 ≤ N →
      (∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) → (∀ n, β n ≠ 0 → N ≤ n ∧ n < 2 * N) →
      P0 H (dconv α β) r T Q
        ≤ C * min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2)
          * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ico M (2 * M), α m ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ico N (2 * N), β n ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hmb⟩ := mellin_bilinear H hH
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro T r Q M N α β hT hr hQ hM hN hα hβ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc₁ : 0 < π / (Q * r * T) := by positivity
  have hcq : ∀ q ∈ Finset.Icc 1 (2 * Q), π / (Q * r * T) ≤ 2 * π / ((q : ℝ) * r * T) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hq2 : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hq.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q : ℝ) * r * T ≤ 2 * Q * r * T := by
      have := mul_le_mul_of_nonneg_right hq2 (mul_pos hr0 hT).le
      nlinarith
    nlinarith [Real.pi_pos]
  have h := hmb (2 * Q) (M - 1) M (N - 1) N (fun m => (α m : ℂ)) (fun n => (β n : ℂ))
    (fun q => 2 * π / ((q : ℝ) * r * T)) (π / (Q * r * T)) hc₁ hcq
  have hI1 : Finset.Ioc (M - 1) (M - 1 + M) = Finset.Ico M (2 * M) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hI2 : Finset.Ioc (N - 1) (N - 1 + N) = Finset.Ico N (2 * N) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hP : P0 H (dconv α β) r T Q ≤ ∑ q ∈ Finset.Icc 1 (2 * Q), ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc (M - 1) (M - 1 + M), ∑ n ∈ Finset.Ioc (N - 1) (N - 1 + N),
            (α m : ℂ) * (β n : ℂ) * ψ (m : ZMod q) * ψ (n : ZMod q)
              * (H (2 * π / ((q : ℝ) * r * T) * m * n) : ℂ)‖ := by
    unfold P0
    have hsub : Finset.Ioc Q (2 * Q) ⊆ Finset.Icc 1 (2 * Q) := by
      intro q hq; rw [Finset.mem_Ioc] at hq; rw [Finset.mem_Icc]; omega
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_)
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Ioc] at hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      congr 1
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [T2.TW0_box hH hM hN hα hβ (by positivity) ψ]
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ψ _ => norm_nonneg _)
  refine le_trans hP (le_trans h ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hI1, hI2]
  have hc1 : (((M - 1 : ℕ) : ℝ) + 1) = M := by
    rw [Nat.cast_sub hM]; simp
  have hc2 : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub hN]; simp
  rw [hc1, hc2]
  set Sa : ℝ := Real.sqrt (∑ m ∈ Finset.Ico M (2 * M), α m ^ 2) with hSa
  set Sb : ℝ := Real.sqrt (∑ n ∈ Finset.Ico N (2 * N), β n ^ 2) with hSb
  have hSa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hmin : min 1 (1 / (π / (Q * r * T) * M * N) ^ 2)
      ≤ min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2) := by
    refine min_le_min_left _ ?_
    rw [one_div, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (3 : ℝ) < π := Real.pi_gt_three
    have e : (Q : ℝ) * r * T * (π / (Q * r * T) * M * N) = π * (M * N) := by
      field_simp
    rw [e]
    nlinarith [mul_pos hM0 hN0]
  have hmin0 : 0 ≤ min 1 (1 / (π / (Q * r * T) * M * N) ^ 2) := le_min zero_le_one (by positivity)
  have hsq : Real.sqrt ((π * M + ((2 * Q : ℕ) : ℝ) ^ 2) * (π * N + ((2 * Q : ℕ) : ℝ) ^ 2))
      ≤ 4 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : π ≤ 4 := Real.pi_le_four
    push_cast
    have e1 : π * M + (2 * (Q : ℝ)) ^ 2 ≤ 4 * ((M : ℝ) + (Q : ℝ) ^ 2) := by nlinarith
    have e2 : π * N + (2 * (Q : ℝ)) ^ 2 ≤ 4 * ((N : ℝ) + (Q : ℝ) ^ 2) := by nlinarith
    have := mul_le_mul e1 e2 (by positivity) (by positivity)
    nlinarith
  calc C₀ * min 1 (1 / (π / (Q * r * T) * M * N) ^ 2)
        * Real.sqrt ((π * M + ((2 * Q : ℕ) : ℝ) ^ 2) * (π * N + ((2 * Q : ℕ) : ℝ) ^ 2)) * Sa * Sb
      ≤ C₀ * min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2)
        * (4 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2))) * Sa * Sb := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSa0) hSb0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmin hC₀.le) hsq (Real.sqrt_nonneg _)
          (mul_nonneg hC₀.le (le_min zero_le_one (sq_nonneg _)))
    _ = _ := by ring
theorem dyadic_decomp (a : ℕ → ℝ) (ha : a 0 = 0) {J : ℕ} (hJ : ∀ n : ℕ, 2 ^ J ≤ n → a n = 0) :
    a = fun n => ∑ j ∈ Finset.range J, (if 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) then a n else 0) := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ha]; symm; exact Finset.sum_eq_zero fun j _ => by simp
  by_cases hnJ : 2 ^ J ≤ n
  · rw [hJ n hnJ]; symm; exact Finset.sum_eq_zero fun j _ => by simp
  · rw [not_le] at hnJ
    have hlog : Nat.log 2 n < J := Nat.log_lt_of_lt_pow hn.ne' hnJ
    rw [Finset.sum_eq_single (Nat.log 2 n)]
    · rw [if_pos ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by norm_num) n⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hj (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
    · intro h; exact absurd (Finset.mem_range.mpr hlog) h
theorem box_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ (J Q : ℕ) (X A : ℝ), 1 ≤ X → 1 ≤ A → 1 ≤ Q →
    ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
      (if (2 : ℝ) ^ a ≤ A ∧ (2 : ℝ) ^ b ≤ A then
        min 1 ((X / ((2 : ℝ) ^ a * 2 ^ b)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ a + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ b + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ a * 2 ^ b) else 0)
      ≤ C * (J : ℝ) ^ 2 * (X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X) := by
  refine ⟨2, by norm_num, ?_⟩
  intro J Q X A hX hA hQ
  have hE : 0 ≤ X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X := by positivity
  have hterm : ∀ a b : ℕ,
      (if (2 : ℝ) ^ a ≤ A ∧ (2 : ℝ) ^ b ≤ A then
        min 1 ((X / ((2 : ℝ) ^ a * 2 ^ b)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ a + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ b + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ a * 2 ^ b) else 0)
      ≤ 2 * (X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X) := by
    intro a b
    split_ifs with h
    · exact T2.box_term_le hX (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) h.1 h.2
        (Nat.cast_nonneg Q)
    · linarith
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b)
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
theorem LCB_typeII {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B B' : ℝ) (α β : ℕ → ℝ), 1 ≤ g₀ →
      0 ≤ B → 0 ≤ B' → DB s B α → DB s B' β → SuppLe (A0 θ T) α → SuppLe (A0 θ T) β →
      LCB θ H T g₀ (dconv α β) (C * B * B' * Real.log T ^ c) := by
  have hε := T2.eps_pos hθ'
  obtain ⟨C₁, hC₁, hbox⟩ := P0_box_le H hH
  obtain ⟨C₂, hC₂, hbs⟩ := box_sum_le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * s + s * s := ⟨_, rfl⟩
  refine ⟨72 * 3 ^ (2 * k) * C₁ * C₂, Real.exp 1, 2 * k + 2, by positivity, ?_⟩
  intro T hT g₀ B B' α β hg₀ hB hB' hα hβ hsα hsβ r Q hr hQ hgrQ
  have hT2 : 2 ≤ T := by have := Real.add_one_le_exp 1; linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hgrQ' : (g₀ : ℝ) * r * Q ≤ T ^ θ := by exact_mod_cast hgrQ
  have hQT : (Q : ℝ) ≤ T ^ θ := by
    have h1 : (1 : ℝ) ≤ g₀ * r := by nlinarith
    nlinarith
  have hA1 : 1 ≤ A0 θ T := Real.one_le_rpow hT1 (by unfold eps at *; linarith)
  have hAT : A0 θ T ≤ T := by
    calc A0 θ T ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 ⌊T⌋₊ + 1 := ⟨_, rfl⟩
  have hJT : T < (2 : ℝ) ^ J := by
    have h1 : ⌊T⌋₊ < 2 ^ J := by rw [hJ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 := Nat.lt_of_floor_lt h1
    exact_mod_cast h2
  have hJz : ∀ {a : ℕ → ℝ}, SuppLe (A0 θ T) a → ∀ n : ℕ, 2 ^ J ≤ n → a n = 0 := by
    intro a ha n hn
    apply ha
    have h : ((2 ^ J : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h
    linarith
  have hJL : (J : ℝ) ≤ 3 * Real.log T := by
    have h1 : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hT1).ne'
    have h2 : ((2 ^ Nat.log 2 ⌊T⌋₊ : ℕ) : ℝ) ≤ T :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le hT0.le)
    push_cast at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (Nat.log 2 ⌊T⌋₊ : ℝ) ≤ 2 * Real.log T := by nlinarith
    rw [hJ]; push_cast; linarith
  have e1 : α = fun n => ∑ j ∈ Finset.range J, T2.dy α j n := dyadic_decomp α hα.zero (hJz hsα)
  have e2 : β = fun n => ∑ j ∈ Finset.range J, T2.dy β j n := dyadic_decomp β hβ.zero (hJz hsβ)
  have hdec : dconv α β
      = fun m => ∑ p ∈ Finset.range J ×ˢ Finset.range J, dconv (T2.dy α p.1) (T2.dy β p.2) m :=
    (congrArg₂ dconv e1 e2).trans (T2.dconv_sum_sum _ _ _ _)
  rw [hdec]
  have hsub := T2.P0_sum_le hH (Finset.range J ×ˢ Finset.range J)
    (fun p => dconv (T2.dy α p.1) (T2.dy β p.2))
    (fun p _ => ⟨s + s, B * B', (T2.DB_dy hα hB p.1).dconv (T2.DB_dy hβ hB' p.2) hB hB'⟩) hr hT0 Q
  refine le_trans hsub ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Q : ℝ) * r * T := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]
    have h1 : (1 : ℝ) ≤ Q * r := by nlinarith
    nlinarith
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℝ, Lk = (3 * Real.log T) ^ k := ⟨_, rfl⟩
  have hLk0 : 0 ≤ Lk := by rw [hLk]; positivity
  have hterm : ∀ p : ℕ × ℕ, P0 H (dconv (T2.dy α p.1) (T2.dy β p.2)) r T Q
      ≤ 4 * C₁ * B * B' * Lk ^ 2 *
        (if (2 : ℝ) ^ p.1 ≤ A0 θ T ∧ (2 : ℝ) ^ p.2 ≤ A0 θ T then
          min 1 ((X / ((2 : ℝ) ^ p.1 * 2 ^ p.2)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ p.1 + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ p.2 + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ p.1 * 2 ^ p.2) else 0) := by
    intro p
    have h1 := hbox T r Q (2 ^ p.1) (2 ^ p.2) (T2.dy α p.1) (T2.dy β p.2) hT0 hr hQ
      Nat.one_le_two_pow Nat.one_le_two_pow (fun m hm => T2.dy_ne_zero hm) (fun m hm => T2.dy_ne_zero hm)
    have ha := T2.sqrt_sum_dy_le hα hB hsα hAT hT p.1
    have hb := T2.sqrt_sum_dy_le hβ hB' hsβ hAT hT p.2
    rw [← hk, ← hLk] at ha hb
    push_cast at h1
    rw [← hX] at h1
    refine le_trans h1 (le_trans (T2.box_combine hC₁.le (le_min zero_le_one (sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) ha hb)
      (le_of_eq ?_))
    split_ifs
    · rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ p.1) (2 ^ p.2)]; ring
    · rw [mul_zero]
  refine le_trans (Finset.sum_le_sum fun p _ => hterm p) ?_
  rw [← Finset.mul_sum, Finset.sum_product]
  have hbs' := hbs J Q X (A0 θ T) hX1 hA1 hQ
  have harith := T2.typeII_arith hθ' hT1 hr hQ hQT
  rw [← hX] at harith
  have hJ2 : (J : ℝ) ^ 2 ≤ (3 * Real.log T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2
  have hE0 : 0 ≤ X + Q * Real.sqrt (X * A0 θ T) + (Q : ℝ) ^ 2 * Real.sqrt X := by positivity
  calc 4 * C₁ * B * B' * Lk ^ 2 * _
      ≤ 4 * C₁ * B * B' * Lk ^ 2 *
          (C₂ * (J : ℝ) ^ 2 * (X + Q * Real.sqrt (X * A0 θ T) + (Q : ℝ) ^ 2 * Real.sqrt X)) :=
        mul_le_mul_of_nonneg_left hbs' (by positivity)
    _ ≤ 4 * C₁ * B * B' * Lk ^ 2 * (C₂ * (3 * Real.log T) ^ 2 *
          (2 * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hJ2 hC₂.le) harith hE0 (by positivity)
    _ = _ := by rw [hLk]; ring
theorem LCB_tail {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (b : ℕ → ℝ), 1 ≤ g₀ → 0 ≤ B → DB s B b →
      SuppGt (X0 θ T / g₀) b → LCB θ H T g₀ b (C * B / T) := by
  obtain ⟨C, T₀, hC, hT₀, h⟩ := T2.TW0_tail hθ hθ' H hH s
  refine ⟨2 * C, T₀, by positivity, ?_⟩
  intro T hT g₀ B b hg₀ hB hb hsupp r Q hr hQ hgrQ
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hT0 : 0 < T := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hgrQ' : (g₀ : ℝ) * r * Q ≤ T ^ θ := by exact_mod_cast hgrQ
  have hTθ : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hbound : ∀ q ∈ Finset.Ioc Q (2 * Q), ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ C * B / T ^ 3 := by
    intro q hq ψ _
    rw [Finset.mem_Ioc] at hq
    refine h T hT g₀ B b hg₀ hB hb hsupp r q ψ hr (by omega) ?_
    have hq2 : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hq.2
    push_cast
    have : (g₀ : ℝ) * r * q ≤ g₀ * r * (2 * Q) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    linarith
  have hP := P0_le_of_forall H b r T Q (by positivity) hbound
  have hQT : (Q : ℝ) ^ 2 ≤ T ^ 2 := by
    have h1 : (Q : ℝ) ≤ g₀ * r * Q := by
      have : (1 : ℝ) ≤ g₀ * r := by nlinarith
      nlinarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hrpow : (0 : ℝ) ≤ (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by positivity
  have hone : 1 ≤ (r : ℝ) * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by
    have h1 : (1 : ℝ) ≤ r * T := by nlinarith
    have h2 : (1 : ℝ) ≤ Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by linarith
    nlinarith
  have hCB : 0 ≤ 2 * C * B / T := by positivity
  calc P0 H b r T Q ≤ 2 * (Q : ℝ) ^ 2 * (C * B / T ^ 3) := hP
    _ ≤ 2 * T ^ 2 * (C * B / T ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = 2 * C * B / T := by field_simp
    _ ≤ 2 * C * B / T * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) :=
        le_mul_of_one_le_right hCB hone
theorem LCB_vaughanII {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B B' : ℝ) (M G : ℕ → ℝ), 1 ≤ g₀ →
      0 ≤ B → 0 ≤ B' → DB s B M → DB s B' G → SuppGt (Real.sqrt T / g₀) M →
      SuppGt (Real.sqrt T / g₀) G → LCB θ H T g₀ (dconv M G) (C * B * B' * Real.log T ^ c) := by
  obtain ⟨C₁, T₁, c, hC₁, h1⟩ := LCB_typeII hθ hθ' H hH s
  obtain ⟨C₂, T₂, hC₂, h2⟩ := LCB_tail hθ hθ' H hH (s + s)
  refine ⟨C₁ + 2 * C₂, max (max T₁ T₂) (Real.exp 1), c, by positivity, ?_⟩
  intro T hT g₀ B B' M G hg₀ hB hB' hM hG hsM hsG
  have hTa : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTb : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by have := Real.add_one_le_exp 1; linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hTe
  have hg0 : (0 : ℝ) < g₀ := by exact_mod_cast hg₀
  have hA0 : 0 ≤ A0 θ T := by unfold A0; positivity
  have hsq0 : 0 ≤ Real.sqrt T / g₀ := by positivity
  have hX : X0 θ T / g₀ ≤ A0 θ T * (Real.sqrt T / g₀) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (T2.X0_le_A0_mul_sqrt hθ' hT1) hg0.le
  have hBB : 0 ≤ B * B' := mul_nonneg hB hB'
  have hDB1 := (hM.cut hB (A0 θ T)).dconv (hG.cut hB' (A0 θ T)) hB hB'
  have hDB2 := (hM.cut hB (A0 θ T)).dconv (hG.cutgt hB' (A0 θ T)) hB hB'
  have hDB3 := (hM.cutgt hB (A0 θ T)).dconv hG hB hB'
  have hS2 : SuppGt (X0 θ T / g₀) (dconv (cut (A0 θ T) M) (cutgt (A0 θ T) G)) :=
    T2.suppGt_mono ((T2.SuppGt_cut hsM _).dconv (SuppGt_cutgt (A0 θ T) G) hsq0 hA0)
      (by rw [mul_comm]; exact hX)
  have hS3 : SuppGt (X0 θ T / g₀) (dconv (cutgt (A0 θ T) M) G) :=
    T2.suppGt_mono ((SuppGt_cutgt (A0 θ T) M).dconv hsG hA0 hsq0) hX
  have hL1 := h1 T hTa g₀ B B' (cut (A0 θ T) M) (cut (A0 θ T) G) hg₀ hB hB'
    (hM.cut hB _) (hG.cut hB' _) (SuppLe_cut _ _) (SuppLe_cut _ _)
  have hL2 := h2 T hTb g₀ (B * B') _ hg₀ hBB hDB2 hS2
  have hL3 := h2 T hTb g₀ (B * B') _ hg₀ hBB hDB3 hS3
  have hdec : dconv M G = fun m => dconv (cut (A0 θ T) M) (cut (A0 θ T) G) m
      + (dconv (cut (A0 θ T) M) (cutgt (A0 θ T) G) m + dconv (cutgt (A0 θ T) M) G m) := by
    funext m
    have e1 := congrFun (dconv_add_left (cut (A0 θ T) M) (cutgt (A0 θ T) M) G) m
    rw [cut_add_cutgt] at e1
    have e2 := congrFun (dconv_add_right (cut (A0 θ T) M) (cut (A0 θ T) G) (cutgt (A0 θ T) G)) m
    rw [cut_add_cutgt] at e2
    rw [e1, e2]
    ring
  rw [hdec]
  refine LCB.mono (T2.LCB_add hH hT0 ⟨_, _, hDB1⟩ ⟨_, _, (hDB2.add hDB3)⟩ hL1
    (T2.LCB_add hH hT0 ⟨_, _, hDB2⟩ ⟨_, _, hDB3⟩ hL2 hL3)) ?_ hT0
  have hLc : 1 ≤ Real.log T ^ c := one_le_pow₀ hL
  have h3 : C₂ * (B * B') / T ≤ C₂ * B * B' * Real.log T ^ c := by
    rw [div_le_iff₀ hT0]
    have h4 : 0 ≤ C₂ * B * B' := by positivity
    nlinarith [mul_nonneg h4 (by linarith : (0 : ℝ) ≤ Real.log T ^ c - 1),
      mul_nonneg (mul_nonneg h4 (by linarith : (0 : ℝ) ≤ Real.log T ^ c)) (by linarith : (0 : ℝ) ≤ T - 1)]
  linarith
end BHB.Arith
end
end Src_BHB_Arith_TypeII
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
