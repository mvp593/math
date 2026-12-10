/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part21
import Lean
section Src_D9_Vocab

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

abbrev θ : ℝ := ShortProbe.RealResidual.lengthExponent

abbrev βc : ℝ := 9999999 / 20000000

def fU (x : ℝ) : ℝ := 1 - x / 5 - 9 * x ^ 2 / 20

def xs (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

abbrev cU (T : ℝ) (p : ℕ) : ℝ := vcoef fU T p

def pairSet (T : ℝ) : Finset ℕ :=
  ((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)

def ycoef (T : ℝ) (n : ℕ) : ℝ :=
  if n ∈ pairSet T then 2 * cU T n.minFac * cU T (n / n.minFac) else 0

def pairGt (T : ℝ) : Finset ℕ := (pairSet T).filter (fun n => T ^ βc < (n : ℝ))

def dirPoly (S : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) : ℂ := ∑ n ∈ S, (c n : ℂ) * (n : ℂ) ^ (-s)

namespace VocabAux

theorem minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p ∧ p * q / (p * q).minFac = q := by
  have hm : (p * q).minFac = p := by
    have hne : p * q ≠ 1 := by
      have h4 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    have hpr : (p * q).minFac.Prime := Nat.minFac_prime hne
    have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    rcases (Nat.Prime.dvd_mul hpr).mp (Nat.minFac_dvd _) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      omega
  refine ⟨hm, ?_⟩
  rw [hm]
  exact Nat.mul_div_cancel_left q hp.pos

theorem mem_pairSet_iff {T : ℝ} {n : ℕ} : n ∈ pairSet T ↔
    ∃ p ∈ primeSet θ T, ∃ q ∈ primeSet θ T, p < q ∧ n = p * q := by
  unfold pairSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

theorem pair_spec {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) :
    n.minFac ∈ primeSet θ T ∧ n / n.minFac ∈ primeSet θ T ∧ n.minFac < n / n.minFac ∧
      n = n.minFac * (n / n.minFac) := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSet_iff.mp hn
  obtain ⟨h1, h2⟩ := minFac_pair (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
  rw [h2, h1]
  exact ⟨hp, hq, hpq, rfl⟩

theorem ycoef_pair {T : ℝ} {p q : ℕ} (hp : p ∈ primeSet θ T) (hq : q ∈ primeSet θ T) (hpq : p < q) :
    ycoef T (p * q) = 2 * cU T p * cU T q := by
  have hmem : p * q ∈ pairSet T := mem_pairSet_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩
  obtain ⟨h1, h2⟩ := minFac_pair (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
  unfold ycoef
  rw [if_pos hmem, h2, h1]

theorem pair_injOn (T : ℝ) : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
    ((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2) : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
  have hx' := minFac_pair (Finset.mem_filter.mp hx.1.1).2 (Finset.mem_filter.mp hx.1.2).2 hx.2
  have hy' := minFac_pair (Finset.mem_filter.mp hy.1.1).2 (Finset.mem_filter.mp hy.1.2).2 hy.2
  simp only at hxy
  rw [hxy] at hx'
  exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)

theorem cU_bounds {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ primeSet θ T) :
    0 ≤ cU T p ∧ cU T p ≤ Real.log p / Real.log T ∧ Real.log p / Real.log T ≤ θ := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hmem := (Finset.mem_filter.mp hp).1
  have h1 : 1 ≤ p := BHB.Red.one_le_of_mem_Krange hmem
  have h2 : (p : ℝ) ≤ T ^ θ := BHB.Red.le_of_mem_Krange hT0.le hmem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h1
  have hlogp : Real.log p ≤ θ * Real.log T := by
    have := Real.log_le_log hp0 h2
    rwa [Real.log_rpow hT0] at this
  have hc : cU T p = Real.log p / Real.log T * fU (Real.log p / Real.log T) := rfl
  have hx0 : 0 ≤ Real.log p / Real.log T := div_nonneg (Real.log_natCast_nonneg p) hL.le
  have hxθ : Real.log p / Real.log T ≤ θ := by rw [div_le_iff₀ hL]; exact hlogp
  have hθ : θ = 4999999 / 10000000 := rfl
  refine ⟨?_, ?_, hxθ⟩
  · rw [hc]
    refine mul_nonneg hx0 ?_
    unfold fU
    have hx1 : Real.log p / Real.log T ≤ 1 / 2 := by rw [hθ] at hxθ; linarith
    nlinarith
  · rw [hc]
    refine mul_le_of_le_one_right hx0 ?_
    unfold fU
    nlinarith

theorem cU_le_half {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ primeSet θ T) : cU T p ≤ 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := cU_bounds hT hp
  have hθ : θ = 4999999 / 10000000 := rfl
  rw [hθ] at h2
  linarith

end VocabAux

theorem mem_pairSet {T : ℝ} {n : ℕ} : n ∈ pairSet T ↔
    ∃ p ∈ primeSet θ T, ∃ q ∈ primeSet θ T, p < q ∧ n = p * q :=
  VocabAux.mem_pairSet_iff

theorem pair_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p ∧ p * q / (p * q).minFac = q :=
  VocabAux.minFac_pair hp hq hpq

theorem ycoef_abs_le {T : ℝ} (hT : 2 ≤ T) (n : ℕ) : |ycoef T n| ≤ 1 / 2 := by
  have hT1 : 1 < T := by linarith
  by_cases hn : n ∈ pairSet T
  · obtain ⟨hp, hq, -, -⟩ := VocabAux.pair_spec hn
    have a0 := (VocabAux.cU_bounds hT1 hp).1
    have b0 := (VocabAux.cU_bounds hT1 hq).1
    have a1 := VocabAux.cU_le_half hT1 hp
    have b1 := VocabAux.cU_le_half hT1 hq
    have hy : ycoef T n = 2 * cU T n.minFac * cU T (n / n.minFac) := if_pos hn
    rw [hy, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0) b0)]
    nlinarith [mul_le_mul a1 b1 b0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · have hy : ycoef T n = 0 := if_neg hn
    rw [hy, abs_zero]
    norm_num

theorem sum_ycoef_le : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∑ n ∈ pairSet T, |ycoef T n| / n ≤ C := by
  refine ⟨2 * (θ + (Real.log 4 + 4) / Real.log 2) ^ 2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  have hnn : ∀ p ∈ primeSet θ T, 0 ≤ cU T p / p := fun p hp =>
    div_nonneg (VocabAux.cU_bounds hT1 hp).1 (Nat.cast_nonneg p)
  have hP0 : 0 ≤ ∑ p ∈ primeSet θ T, cU T p / p := Finset.sum_nonneg hnn
  have hP : ∑ p ∈ primeSet θ T, cU T p / p ≤ θ + (Real.log 4 + 4) / Real.log 2 := by
    have hm := LowBand.BoundsAux.sum_primeSet_log_div_le (a := θ)
      (by norm_num [θ, ShortProbe.RealResidual.lengthExponent]) hT1.le
    calc ∑ p ∈ primeSet θ T, cU T p / p
        ≤ ∑ p ∈ primeSet θ T, (Real.log p / p) / Real.log T := by
          refine Finset.sum_le_sum fun p hp => ?_
          calc cU T p / p ≤ (Real.log p / Real.log T) / p :=
                div_le_div_of_nonneg_right (VocabAux.cU_bounds hT1 hp).2.1 (Nat.cast_nonneg p)
            _ = (Real.log p / p) / Real.log T := by ring
      _ = (∑ p ∈ primeSet θ T, Real.log p / p) / Real.log T := (Finset.sum_div _ _ _).symm
      _ ≤ (θ * Real.log T + (Real.log 4 + 4)) / Real.log T := div_le_div_of_nonneg_right hm hL.le
      _ = θ + (Real.log 4 + 4) / Real.log T := by field_simp
      _ ≤ θ + (Real.log 4 + 4) / Real.log 2 := by
          have := div_le_div_of_nonneg_left hK0 hl2 hL2
          linarith
  unfold pairSet
  rw [Finset.sum_image (VocabAux.pair_injOn T)]
  calc ∑ x ∈ (primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2),
        |ycoef T (x.1 * x.2)| / ((x.1 * x.2 : ℕ) : ℝ)
      = ∑ x ∈ (primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2),
          2 * (cU T x.1 / x.1 * (cU T x.2 / x.2)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hx1, hpq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx1
        rw [VocabAux.ycoef_pair hp hq hpq, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (VocabAux.cU_bounds hT1 hp).1) (VocabAux.cU_bounds hT1 hq).1)]
        push_cast
        ring
    _ ≤ ∑ x ∈ primeSet θ T ×ˢ primeSet θ T, 2 * (cU T x.1 / x.1 * (cU T x.2 / x.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => ?_
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx
        exact mul_nonneg (by norm_num) (mul_nonneg (hnn _ hp) (hnn _ hq))
    _ = 2 * ((∑ p ∈ primeSet θ T, cU T p / p) * (∑ q ∈ primeSet θ T, cU T q / q)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 2 * (θ + (Real.log 4 + 4) / Real.log 2) ^ 2 := by
        nlinarith [mul_le_mul hP hP hP0 (hP0.trans hP)]

def fext (P : ℝ → ℝ) (θ' x : ℝ) : ℝ := if x ≤ θ' then ptaper P θ' x else 0

def Iext (P : ℝ → ℝ) (θ' x : ℝ) : ℝ := if x ≤ θ' then ∫ t in x..θ', ptaper P θ' t else 0

def density2 (P : ℝ → ℝ) (θ' u₁ u₂ : ℝ) : ℝ :=
  (fext P θ' 0 * (1/2 - (u₁+u₂) + (u₁+u₂)^2/2 - (u₁^2+u₂^2)) + (1 - (u₁+u₂)) * Iext P θ' 0)
  - (fext P θ' u₁ * (1/2 - u₂ + u₂^2/2 - u₂^2) + (1 - u₂) * Iext P θ' u₁)
  - (fext P θ' u₂ * (1/2 - u₁ + u₁^2/2 - u₁^2) + (1 - u₁) * Iext P θ' u₂)
  + (fext P θ' (u₁+u₂) * (1/2) + Iext P θ' (u₁+u₂))

def crossConst2 (P f : ℝ → ℝ) (θ' s₀ : ℝ) : ℝ :=
  ∫ u₁ in (0:ℝ)..s₀, ∫ u₂ in (0:ℝ)..s₀, f u₁ * f u₂ * density2 P θ' u₁ u₂

def C₂ : ℝ := crossConst2 taper78 fU θ θ

def Zcross (w : BHB.Weight) (T : ℝ) (A : ℂ → ℂ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (A s))

def dataU : LowBand.Data where
  P := taper78
  f := fU
  θ := θ
  s₀ := θ
  hP := by unfold taper78; fun_prop
  hf := by unfold fU; fun_prop
  hθ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hθ' := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hs := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hs' := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

end D9
end
end Src_D9_Vocab

section Src_D9_GData

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

structure GData where
  S : ℝ → Finset ℕ
  v : ℝ → ℕ → ℝ
  h : ℝ
  hh : 0 < h
  hh₁ : h < 1
  hS : ∀ T, 2 ≤ T → S T ⊆ Krange h T
  hv : ∀ T n, n ∉ S T → v T n = 0
  M : ℝ
  hM : 0 ≤ M ∧ ∀ T, 2 ≤ T → ∀ n, |v T n| ≤ M
  hτ : ∀ T, ∀ n ∈ S T, n.divisors.card ≤ 4
  hsum : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |v T n| / n ≤ C

def diagCoef (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m else 0

def forwCoef (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0

namespace GData
variable (D : GData)

def V (T : ℝ) (s : ℂ) : ℂ := dirPoly (D.S T) (D.v T) s

def ZV (w : BHB.Weight) (T : ℝ) : ℂ := Zcross w T (D.V T)

def LinVp (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k n M : ℂ) * wtwo w.h T ((M : ℝ) * n / k)

def AV (T : ℝ) (k u : ℕ) : ℝ := ∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0

def LinV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)

def MainV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)

def Gdiag (w : BHB.Weight) (T : ℝ) : ℂ :=
  Gam w T 1 * ((∑ n ∈ D.S T, D.v T n / n * diagCoef T n : ℝ) : ℂ)

def Forw (w : BHB.Weight) (T : ℝ) : ℂ :=
  ((T : ℂ) * w.k 0) * ((∑ n ∈ D.S T, D.v T n / n * forwCoef T n : ℝ) : ℂ)

def PhiSum (β : Betas) (T : ℝ) : ℝ := ∑ n ∈ D.S T, D.v T n / n * Phi dataU β T n

end GData

namespace GDataAux

theorem pair_bounds {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : n ∈ pairSet T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (2 * θ) := by
  obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_pairSet.mp hn
  have hp1 := BHB.Red.one_le_of_mem_Krange (Finset.mem_filter.mp hp).1
  have hq1 := BHB.Red.one_le_of_mem_Krange (Finset.mem_filter.mp hq).1
  have hpT := BHB.Red.le_of_mem_Krange hT.le (Finset.mem_filter.mp hp).1
  have hqT := BHB.Red.le_of_mem_Krange hT.le (Finset.mem_filter.mp hq).1
  refine ⟨le_trans (by norm_num) (Nat.mul_le_mul hp1 hq1), ?_⟩
  push_cast
  rw [two_mul, Real.rpow_add hT]
  exact mul_le_mul hpT hqT (Nat.cast_nonneg q) (Real.rpow_nonneg hT.le _)

theorem mem_Krange_of {h T : ℝ} {n : ℕ} (h1 : 1 ≤ n) (h2 : (n : ℝ) ≤ T ^ h) :
    n ∈ Krange h T :=
  Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (by simpa [ymol] using h2)⟩

theorem card_divisors_le {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) : n.divisors.card ≤ 4 := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSet.mp hn
  have hpp := (Finset.mem_filter.mp hp).2
  have hqq := (Finset.mem_filter.mp hq).2
  have hcop : p.Coprime q := (Nat.coprime_primes hpp hqq).mpr hpq.ne
  rw [Nat.Coprime.card_divisors_mul hcop, hpp.divisors, hqq.divisors]
  exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two

theorem ite_abs_le (S : Finset ℕ) {T : ℝ} (hT : 2 ≤ T) (n : ℕ) :
    |(if n ∈ S then ycoef T n else 0)| ≤ 2 := by
  split_ifs
  · exact (ycoef_abs_le hT n).trans (by norm_num)
  · simp

theorem hsum_of (S : ℝ → Finset ℕ) (hS : ∀ T, S T ⊆ pairSet T) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |(if n ∈ S T then ycoef T n else 0)| / n ≤ C := by
  obtain ⟨C, hC⟩ := sum_ycoef_le
  refine ⟨C, 2, fun T hT => ?_⟩
  calc ∑ n ∈ S T, |(if n ∈ S T then ycoef T n else 0)| / n = ∑ n ∈ S T, |ycoef T n| / n :=
        Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
    _ ≤ ∑ n ∈ pairSet T, |ycoef T n| / n :=
        Finset.sum_le_sum_of_subset_of_nonneg (hS T) fun n _ _ => by positivity
    _ ≤ C := hC T hT

end GDataAux

def longData : GData where
  S := pairGt
  v := fun T n => if n ∈ pairGt T then ycoef T n else 0
  h := 2 * θ
  hh := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hh₁ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hS := fun T hT n hn => GDataAux.mem_Krange_of
    (GDataAux.pair_bounds (by linarith) (Finset.mem_filter.mp hn).1).1
    (GDataAux.pair_bounds (by linarith) (Finset.mem_filter.mp hn).1).2
  hv := fun T n hn => by simp [hn]
  M := 2
  hM := ⟨by norm_num, fun T hT n => GDataAux.ite_abs_le (pairGt T) hT n⟩
  hτ := fun T n hn => GDataAux.card_divisors_le (Finset.mem_filter.mp hn).1
  hsum := GDataAux.hsum_of pairGt fun T => Finset.filter_subset _ _

def ylong (T : ℝ) (n : ℕ) : ℝ := if n ∈ pairGt T then ycoef T n else 0

end D9
end
end Src_D9_GData

section Src_D9_Short_Split

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

def cc (T : ℝ) (k m n : ℕ) : ℝ := bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n

def tri (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), F k m n

def ccs (T : ℝ) (k m n : ℕ) : ℂ := ((cc D T k m n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)

def ZD (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def Zp (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def ZE (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def PoleV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  (cc D T k m n : ℂ) * (Hc w (I / (2 * T)) / (n : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))

def GamV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def GoffV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  if m * k = n then 0 else ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def PsV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Pside w T ((m : ℝ) * k / n)

def ReflV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))

def pois (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
    ∑' ℓ : ℕ, (Λ ℓ : ℂ) * F k (ℓ * n)

def J0V (w : Weight) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0

def JneV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j

def LsumV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j

theorem θ_pos : 0 < θ := dataU.hθ
theorem θ_lt : θ < 1 / 2 := dataU.hθ'

theorem exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ M ∧ |deriv taper78 x| ≤ M :=
  dataU.exists_MP

theorem abs_b_le' {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange θ T) : |bcoefP taper78 θ T k| ≤ M :=
  abs_b_le dataU hM hT hk

theorem norm_B_le' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖BmolP taper78 θ T (1/2 + t*I)‖ ≤ C * T ^ (θ/2) :=
  norm_B_le dataU

theorem sums_k' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ C * T ^ θ ∧
    ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k ≤ C * Real.log T :=
  sums_k dataU

theorem mem_S {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h := by
  have h := D.hS T hT hn
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange (by linarith) h⟩

theorem norm_V_le {T : ℝ} (hT : 2 ≤ T) (t : ℝ) : ‖D.V T (1/2 + t*I)‖ ≤ 2 * D.M * T ^ (D.h/2) := by
  show ‖∑ n ∈ D.S T, (D.v T n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ _
  exact BoundsAux.norm_sum_le_of_subset (by linarith) D.hM.1 (D.hS T hT) (D.v T)
    (fun n _ => D.hM.2 T hT n) t

theorem sums_v (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| / n ≤ C ∧ ∑ n ∈ D.S T, |D.v T n| * (n:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ n ∈ D.S T, |D.v T n| ≤ C * T ^ D.h := by
  obtain ⟨C, T₀, hC⟩ := D.hsum
  have hM0 := D.hM.1
  refine ⟨max C D.M, max T₀ 2, le_max_of_le_right hM0, le_max_right _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h1 : ∑ n ∈ D.S T, |D.v T n| / n ≤ max C D.M := (hC T hTT).trans (le_max_left _ _)
  refine ⟨h1, le_trans (Finset.sum_le_sum fun n hn => ?_) h1, ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_S D hT2 hn).1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have hc : ((D.S T).card : ℝ) ≤ T ^ D.h :=
      (Nat.cast_le.mpr (Finset.card_le_card (D.hS T hT2))).trans (BHB.Red.BD.card_Krange_le hT0.le)
    calc ∑ n ∈ D.S T, |D.v T n| ≤ ∑ n ∈ D.S T, D.M := Finset.sum_le_sum fun n _ => D.hM.2 T hT2 n
      _ = (D.S T).card * D.M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.h * D.M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ max C D.M * T ^ D.h := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT0.le _)

theorem norm_BV_le (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((θ + D.h) / 2) := by
  obtain ⟨CB, hCB⟩ := norm_B_le'
  have hM0 := D.hM.1
  refine ⟨|CB| * (2 * D.M), mul_nonneg (abs_nonneg _) (by linarith), fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := norm_V_le D hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖BmolP taper78 θ T ρ‖ ≤ |CB| * T ^ (θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  have hV0 : 0 ≤ 2 * D.M * T ^ (D.h / 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hT0.le _)
  calc ‖BmolP taper78 θ T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (θ / 2)) * (2 * D.M * T ^ (D.h / 2)) :=
        mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    _ = |CB| * (2 * D.M) * T ^ ((θ + D.h) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring

theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le D hRH
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((θ + D.h) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((θ + D.h) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((θ + D.h) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((θ + D.h) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((θ + D.h) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem DBV_eq (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)) := by
    simp only [GData.V, dirPoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
      = (∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  unfold cc
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.ZV w T = -ZD D w T + Zp D w T + ZE D w T := by
  obtain ⟨h1, h2, h3⟩ := summable_pieces D hRH w hT
  unfold GData.ZV Zcross ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring

theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp D w T‖ ≤ C * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((θ + D.h) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => K / (1 + |s.im|) ^ 4) (ρ : ℂ) := by
    intro ρ
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    have h' : ‖ptr (Xtr T) ρ‖
        ≤ |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
      refine h.trans ?_
      gcongr
      exact le_abs_self C
    dsimp only
    rw [mul_assoc, norm_mul]
    calc ‖ptr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((θ + D.h) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w
    (F := fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => K / (1 + |s.im|) ^ 4) hF hsumm).2
  have h2 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)
        = K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  unfold Zp
  refine h1.trans ?_
  rw [h2]
  calc K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
      ≤ K * (|Z| / T ^ 2) :=
        mul_le_mul_of_nonneg_left (hle.trans (div_le_div_of_nonneg_right (le_abs_self Z) (by positivity)))
          hK0
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp

theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE D w T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((θ + D.h) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((θ + D.h) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [θ_lt, D.hh₁])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
      rw [hu]
      exact hM T hT ρ
    dsimp only
    rw [mul_assoc, norm_mul]
    by_cases hγ : T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im|
    · have h := hC₂ T hT (ρ : ℂ).im
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₂| * (1 + |(ρ : ℂ).im|) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      rw [if_pos hγ, mul_one]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₁| / T ^ 3) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = a := by rw [ha]; ring
  have hs0 := (hD₀ T hT).1
  have hs2 := (hD₂ T hT).1
  have hs3 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs2
    · have := w.h_nonneg ((ρ : ℂ).im / T)
      split_ifs <;> positivity
    · have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T) :=
        mul_nonneg (by positivity) (w.h_nonneg _)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h1
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)
        = a * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T))
          + b * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    intro ρ
    rw [pow_zero]
    ring
  have hsA := hs0.mul_left a
  have hsB := hs3.mul_left b
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)) :=
    (hsA.add hsB).congr fun ρ => (heq ρ).symm
  have h1 := (norm_zsum_le w
    (F := fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
      * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) hF hsumm).2
  rw [tsum_congr heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left] at h1
  have h0 := (hD₀ T hT).2
  have h3 := hD₃ T hT
  have hT3 : 0 < T ^ 3 := by positivity
  have hA : a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ M * (|C₁| * |D₀|) := by
    have e : D₀ * T ^ (0 + 1) * Real.log T ≤ |D₀| * T * Real.log T := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D₀) hT0.le) hlog0
    have huL : u * Real.log T ≤ T * T := mul_le_mul huT hlogT hlog0 hT0.le
    calc a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ a * (|D₀| * T * Real.log T) := mul_le_mul_of_nonneg_left (h0.trans e) ha0
      _ = M * (|C₁| * |D₀|) * ((u * Real.log T) / (T * T)) := by
          rw [ha]
          field_simp
      _ ≤ M * (|C₁| * |D₀|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact huL
      _ = M * (|C₁| * |D₀|) := mul_one _
  have hBd : b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ M * (|C₂| * |D₃|) := by
    have e : D₃ / T ^ 1 ≤ |D₃| / T := by
      rw [pow_one]
      exact div_le_div_of_nonneg_right (le_abs_self D₃) hT0.le
    calc b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ b * (|D₃| / T) := mul_le_mul_of_nonneg_left (h3.trans e) hb0
      _ = M * (|C₂| * |D₃|) * (u / T) := by rw [hb]; ring
      _ ≤ M * (|C₂| * |D₃|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hT0]
          exact huT
      _ = M * (|C₂| * |D₃|) := mul_one _
  unfold ZE
  exact h1.trans (add_le_add hA hBd)

theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = tri D T fun k m n => ccs D T k m n * Kx w.h T ((m:ℝ) * k / n) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), (mem_S D hT hp).1⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)))
    (fun i => (cc D T i.2.1 i.2.2 i.1 : ℂ))
    (fun i s => ((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s)))
    (fun i hi => (zsum_cpow_mul_conj hRH w hT0 (hN i hi).1 (hN i hi).2).1)]
  unfold tri
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
  have hN' := hN (p, (k, m)) (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hk, hm⟩⟩)
  have hmk : 1 ≤ m * k := hN'.1
  have hp1 : 1 ≤ p := hN'.2
  dsimp only
  rw [(zsum_cpow_mul_conj hRH w hT0 hmk hp1).2]
  unfold ccs
  push_cast
  ring

theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = PoleV D w T + GamV D w T - PsV D w T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri D hRH w hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT hp).1
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 0 < (m : ℝ) * k / p := by positivity
  dsimp only
  rw [Kx_eq hRH w hT0 hx]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((m : ℝ) * k / p) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx
  have hss : s * s * p = (m : ℝ) * k := by
    rw [hs, Real.mul_self_sqrt hx.le]
    field_simp
  have ha : Real.sqrt ((m : ℝ) * k * p) = s * p := by
    rw [show (m : ℝ) * k * p = (s * p) * (s * p) by rw [← hss]; ring]
    exact Real.sqrt_mul_self (by positivity)
  rw [← hs]
  unfold ccs
  rw [ha]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hp0.ne')
  have hssC : (m : ℂ) * k = (s : ℂ) * s * p := by exact_mod_cast hss.symm
  have e1 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (I / (2 * T)) * (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ)) := by
    push_cast
    field_simp
  have e2 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (-I / (2 * T)) / (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (-I / (2 * T)) / ((m : ℂ) * k)) := by
    rw [hssC]
    push_cast
    field_simp
  linear_combination e1 + e2

end ShortRed

end D9
end
end Src_D9_Short_Split

section Src_D9_Short_Gamma

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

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
    (((if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
      * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
  unfold GData.Forw tri forwCoef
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
      = (((if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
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
          = bcoefP taper78 θ T k * dco (Xtr T) m * Λ ℓ₀ * (D.v T n / n) := by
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
      (((bcoefP taper78 θ T k * dco (Xtr T) m) * (D.v T n / n) : ℝ) : ℂ) * Gam w T 1 else 0 := by
    unfold GData.Gdiag tri diagCoef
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
    ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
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
  have hSk : ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := GammaAux.sqrt_rpow_le hT1 θ_lt.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]

theorem near_sum {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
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
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol θ T⌋₊ hM hT)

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
  obtain ⟨MP, hMP1, hMP⟩ := exists_MP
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

  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T, ∀ m ∈ Mrange (Xtr T),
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
        have hb := abs_b_le' (fun x hx => (hMP x hx).1) hT1 hk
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
  have hlogK : 1 + Real.log (⌊ymol θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ θ ≤ T ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1.le (θ_lt.le.trans (by norm_num))
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol θ T⌋₊; linarith
  unfold GoffV tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) := by ring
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

end D9
end
end Src_D9_Short_Gamma

section Src_D9_Short_Poisson

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

theorem ReflV_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV D w T = J0V D w T + JneV D w T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 2 T₂, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT2 hp).1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))))
      (fun n j => Iterm1 w T k (n * p) j) ?_ ?_ ?_
  · beta_reduce
    rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have hlog : (m : ℝ) * k / ((p : ℝ) * n) = (m : ℝ) * k / ((n * p : ℕ) : ℝ) := by
      push_cast; ring
    have hsq : Real.sqrt ((m : ℝ) * k * p) * Real.sqrt n
        = Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hreal : bcoefP taper78 θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (bcoefP taper78 θ T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
            * (Λ n / Real.sqrt n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))) := by
          push_cast; ring
      _ = _ := by rw [hreal]; push_cast; ring
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hnp : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    have hnp' : (m : ℝ) * k * Real.exp (w.kappa / T) < ((n * p : ℕ) : ℝ) := hn'.trans_le hnp
    have hn0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := lt_trans (by positivity) hnp'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnp'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT1 hk1 (n := n * p) (Nat.mul_pos hn1 hp1)
  · refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
    have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
    have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    exact hT₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j

theorem norm_J0V_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V D w T‖ ≤ C * T ^ (1/2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D 1 one_pos
  refine ⟨C₀ * max Ck 0 * Cp, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := θ_lt.le.trans (by norm_num)
  have hs1 : D.h ≤ 1 := hD.le.trans (by norm_num)
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkT : (k : ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans (PoissonAux.rpow_le_self' hT1 hθ1)
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 hs1)
    have hppos : (0:ℝ) < p := by exact_mod_cast hp1
    have hzero : ∀ n ∉ Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1),
        (Λ n : ℂ) * Iterm1 w T k (n * p) 0 = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt (by omega)
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      rw [h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) 0, mul_zero]
    rw [tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    have hb := h₀ T hTT₀ k p hk1 hkT hp1 hpT' (Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
    have heq : ∀ n : ℕ, ‖(Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ = Λ n * ‖Iterm1 w T k (n * p) 0‖ := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [heq]
    refine hb.trans (le_of_eq ?_)
    rw [hA, Lin1Aux.Xtr_eq hT0]
    field_simp

  have hks : ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ max Ck 0 * T ^ θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (mem_S D hT2 hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ θ)) := by rw [Finset.sum_mul]
    _ ≤ Cp * (A * (max Ck 0 * T ^ θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).1 (by positivity)
    _ = C₀ * max Ck 0 * Cp * T ^ (1/2 + θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring

theorem norm_JneV_sub_LsumV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV D w T - LsumV D w T‖ ≤ C * T ^ (7/8 + θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - θ) / 2 := ⟨_, rfl⟩
  have hθ0 := θ_pos
  have hθ1 := θ_lt
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * Cp, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL1 : 1 ≤ Real.log T := by
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hsq2 : 2 ≤ T ^ (1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) hT4 (by norm_num : (0:ℝ) ≤ 1/2)
    have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T :=
      hkθ.trans (PoissonAux.rpow_le_self' hT1 (θ_lt.le.trans (by norm_num)))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (hD.le.trans (by norm_num)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 hD.le)
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le,
        (show T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T by rw [← Real.rpow_add hT0]; norm_num)]
    have hB := h₁ T hTT₁ k p hk1 hkT hp1 hpT' hS
    have hnpos : ∀ n : ℕ, Λ n ≠ 0 → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn
      · exact h
    have hI : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm1 w T k (n * p) j) := fun n hn =>
      Lin1Aux.summable_ite_ne_zero
        (summable_Iterm1 w hT1 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1))
    have hL : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Lterm1 w T k (n * p) j) := fun n hn =>
      (tsum_Lterm1 w hT0 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1)).1
    have hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, Iterm1 w T k (n * p) j = 0 := by
      refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      exact h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
    have hdiff := PoissonAux.tsum_sub_le_of_finite (lam := fun n => Λ n)
      (I := fun n j => Iterm1 w T k (n * p) j) (L := fun n j => Lterm1 w T k (n * p) j)
      (fun n => ArithmeticFunction.vonMangoldt_nonneg) hI hL hfin hB
    refine hdiff.trans ?_
    have hlogS : Real.log ((k:ℝ) * T / p) ≤ 2 * Real.log T := by
      have h1 : (k:ℝ) * T / p ≤ T * T := by
        rw [div_le_iff₀ hppos]
        nlinarith [mul_le_mul_of_nonneg_right hkT hT0.le,
          mul_le_mul_of_nonneg_left hp1' (by positivity : (0:ℝ) ≤ T * T)]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hT0.ne' hT0.ne'] at this
      linarith
    have hlogS0 : 0 ≤ Real.log ((k:ℝ) * T / p) := Real.log_nonneg (by linarith)
    have hpow : ((k:ℝ) * T / p) ^ (1 + ε) = k * (k:ℝ) ^ ε * T ^ (1 + ε) * (p:ℝ) ^ (-(1 + ε)) := by
      rw [Real.div_rpow (by positivity) hppos.le, Real.mul_rpow hkpos.le hT0.le,
        Real.rpow_neg hppos.le, Real.rpow_add hkpos, Real.rpow_one]
      ring
    have hkε : (k:ℝ) ^ ε ≤ T ^ (θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hkpos.le hkθ hε0.le
    have hTT : T ^ (-(1/2):ℝ) * T ^ (1 + ε) = T ^ (1/2 + ε) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have hkk : (k:ℝ) * (k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    calc C₁ / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε)
          * Real.log ((k:ℝ) * T / p)
        = C₁ * (k:ℝ) ^ ε * (T ^ (-(1/2):ℝ) * T ^ (1 + ε)) * (1 + Real.log T)
          * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hpow]
          linear_combination (C₁ * (k:ℝ) ^ ε * T ^ (-(1/2):ℝ) * T ^ (1 + ε) * (1 + Real.log T)
            * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε))) * hkk
      _ ≤ C₁ * T ^ (θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]

  have hks : ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ max Ck 0 * T ^ θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : θ * ε + (1/2 + ε) + θ ≤ 7/8 + θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (θ - 1/2)]
  have hTe : T ^ (θ * ε) * T ^ (1/2 + ε) * T ^ θ ≤ T ^ (7/8 + θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ θ)) := by
        rw [Finset.sum_mul]
    _ ≤ Cp * (Q * (max Ck 0 * T ^ θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).2.1 (by positivity)
    _ = (C₁ * max Ck 0 * Cp) * (T ^ (θ * ε) * T ^ (1/2 + ε) * T ^ θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * Cp) * T ^ (7/8 + θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * Cp * T ^ (7/8 + θ/4) * Real.log T ^ 2 := by ring

theorem LsumV_eq_LinVp (w : Weight) {T : ℝ} (hT : 2 ≤ T) : LsumV D w T = D.LinVp w T := by
  have hT0 : 0 < T := by linarith
  unfold LsumV GData.LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT0 hk1 hp1)]
    refine tsum_congr fun m => ?_
    unfold acoefV
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hnp1 : 1 ≤ n * p := Nat.mul_pos hn hp1
      rw [(tsum_Lterm1 w hT0 hk1 hnp1).2]
      have e1 : ∀ i : ℕ, (((i + 1) * (n * p) : ℕ) : ℝ) / k = (((i + 1) * n : ℕ) : ℝ) * p / k := by
        intro i; push_cast; ring
      have e2 : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n : ℝ) * p / k) := by
        rw [Nat.cast_mul]
      simp only [e1, e2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring

end ShortRed

end D9
end
end Src_D9_Short_Poisson

section Src_D9_Short_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

theorem norm_PoleV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV D w T‖ ≤ C * T ^ (1/2 + θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp, hTp2, hp⟩ := sums_v D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3⟩ := hp T hTp

  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 θ)
    linarith

  have hS : ‖PoleV D w T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |bcoefP taper78 θ T k| * dco (Xtr T) m
        + |D.v T p| * (|bcoefP taper78 θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT2 hp).1
    have hcc : |cc D T k m p| = |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |bcoefP taper78 θ T k| * dco (Xtr T) m
            + |D.v T p| * (|bcoefP taper78 θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS

  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.h * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.h ≤ T ^ (1 / 2 : ℝ) * T ^ θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [θ_pos])
    calc T ^ D.h * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV D w T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end ShortRed

namespace GData
variable (D : GData)

theorem reduction_short (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1/2 - θ) / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hη1 : η < 1 / 4 := by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθh : θ + D.h < 1 := by
    calc θ + D.h < 1 / 2 + 1 / 2 := add_lt_add ShortRed.θ_lt hD
      _ = 1 := by norm_num
  have hU5 : 3/4 + (θ + D.h)/2 - 2 < 1 - η := by
    have h1 : (θ + D.h) / 2 < 1 := by rw [div_lt_one two_pos]; exact hθh.trans one_lt_two
    generalize (θ + D.h) / 2 = X at h1 ⊢
    linarith
  obtain ⟨C1, T1, h1⟩ := ShortRed.norm_PoleV_le D w hD
  obtain ⟨C2, T2, h2⟩ := ShortRed.norm_GoffV_le D w hD
  obtain ⟨C3, T3, h3⟩ := ShortRed.norm_J0V_le D w hD
  obtain ⟨C4, T4, h4⟩ := ShortRed.norm_JneV_sub_LsumV_le D w hD
  obtain ⟨C5, T5, h5⟩ := ShortRed.norm_Zp_le D hRH w
  obtain ⟨C6, T6, h6⟩ := ShortRed.norm_ZE_le D hRH w
  obtain ⟨T7, h7⟩ := ShortRed.PsV_eq D w hD
  obtain ⟨T8, h8⟩ := ShortRed.ReflV_eq D w
  obtain ⟨U1, u1⟩ := eventually_rpow_log_le (a := 1/2 + θ) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 1
  obtain ⟨U2, u2⟩ := eventually_rpow_log_le (a := 1/4) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 3
  obtain ⟨U3, u3⟩ := eventually_rpow_log_le (a := 1/2 + θ) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 2
  obtain ⟨U4, u4⟩ := eventually_rpow_log_le (a := 7/8 + θ/4) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 2
  obtain ⟨U5, u5⟩ := eventually_rpow_log_le (a := 3/4 + (θ + D.h)/2 - 2) (c := 1 - η) hU5 1
  have ev : ∀ᶠ T in atTop, 2 ≤ T ∧ ‖ShortRed.PoleV D w T‖ ≤ C1 * T ^ (1/2 + θ) * Real.log T ∧
      ‖ShortRed.GoffV D w T‖ ≤ C2 * T ^ (1/4 : ℝ) * Real.log T ^ 3 ∧
      ‖ShortRed.J0V D w T‖ ≤ C3 * T ^ (1/2 + θ) * Real.log T ^ 2 ∧
      ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ C4 * T ^ (7/8 + θ/4) * Real.log T ^ 2 ∧
      ‖ShortRed.Zp D w T‖ ≤ C5 * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T ∧ ‖ShortRed.ZE D w T‖ ≤ C6 ∧
      ShortRed.PsV D w T = ShortRed.ReflV D w T + D.Forw w T ∧
      ShortRed.ReflV D w T = ShortRed.J0V D w T + ShortRed.JneV D w T ∧
      T ^ (1/2 + θ) * Real.log T ^ 1 ≤ T ^ (1 - η) ∧ T ^ (1/4 : ℝ) * Real.log T ^ 3 ≤ T ^ (1 - η) ∧
      T ^ (1/2 + θ) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧ T ^ (7/8 + θ/4) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧
      T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T ^ 1 ≤ T ^ (1 - η) := by
    refine (eventually_ge_atTop 2).and ?_
    refine (eventually_atTop.mpr ⟨T1, h1⟩).and ?_
    refine (eventually_atTop.mpr ⟨T2, h2⟩).and ?_
    refine (eventually_atTop.mpr ⟨T3, h3⟩).and ?_
    refine (eventually_atTop.mpr ⟨T4, h4⟩).and ?_
    refine (eventually_atTop.mpr ⟨T5, h5⟩).and ?_
    refine (eventually_atTop.mpr ⟨T6, h6⟩).and ?_
    refine (eventually_atTop.mpr ⟨T7, h7⟩).and ?_
    refine (eventually_atTop.mpr ⟨T8, h8⟩).and ?_
    refine (eventually_atTop.mpr ⟨U1, u1⟩).and ?_
    refine (eventually_atTop.mpr ⟨U2, u2⟩).and ?_
    refine (eventually_atTop.mpr ⟨U3, u3⟩).and ?_
    refine (eventually_atTop.mpr ⟨U4, u4⟩).and ?_
    exact eventually_atTop.mpr ⟨U5, u5⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ev
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6|, η, T₀, hηpos, fun T hT => ?_⟩
  obtain ⟨hT2, e1, e2, e3, e4, e5, e6, q7, q8, v1, v2, v3, v4, v5⟩ := hT₀ T hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : 1 ≤ T ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
  rw [pow_one] at v1 v5
  have hid : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      -ShortRed.PoleV D w T - ShortRed.GoffV D w T + ShortRed.J0V D w T
        + (ShortRed.JneV D w T - ShortRed.LsumV D w T) + ShortRed.Zp D w T + ShortRed.ZE D w T := by
    rw [ShortRed.ZV_split D hRH w hT2, ShortRed.ZD_eq D hRH w hT2, q7, ShortRed.GamV_eq D w hT2, q8,
      ← ShortRed.LsumV_eq_LinVp D w hT2]
    ring
  rw [hid]
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have b1 : ‖ShortRed.PoleV D w T‖ ≤ |C1| * T ^ (1 - η) := by
    rw [mul_assoc] at e1; exact e1.trans (mul_le_abs_mul (by positivity) v1)
  have b2 : ‖ShortRed.GoffV D w T‖ ≤ |C2| * T ^ (1 - η) := by
    rw [mul_assoc] at e2; exact e2.trans (mul_le_abs_mul (by positivity) v2)
  have b3 : ‖ShortRed.J0V D w T‖ ≤ |C3| * T ^ (1 - η) := by
    rw [mul_assoc] at e3; exact e3.trans (mul_le_abs_mul (by positivity) v3)
  have b4 : ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ |C4| * T ^ (1 - η) := by
    rw [mul_assoc] at e4; exact e4.trans (mul_le_abs_mul (by positivity) v4)
  have b5 : ‖ShortRed.Zp D w T‖ ≤ |C5| * T ^ (1 - η) := by
    rw [mul_assoc] at e5; exact e5.trans (mul_le_abs_mul (by positivity) v5)
  have b6 : ‖ShortRed.ZE D w T‖ ≤ |C6| * T ^ (1 - η) := by
    refine e6.trans ((le_abs_self C6).trans ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) hR
  have hsum : (|C1| + |C2| + |C3| + |C4| + |C5| + |C6|) * T ^ (1 - η) = |C1| * T ^ (1 - η) +
      |C2| * T ^ (1 - η) + |C3| * T ^ (1 - η) + |C4| * T ^ (1 - η) + |C5| * T ^ (1 - η) +
      |C6| * T ^ (1 - η) := by ring
  rw [hsum]
  linarith

end GData

end D9
end
end Src_D9_Short_Reduction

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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
