/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part27
import Lean
section Src_Distinct67_WPD_Asm_Main

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Asm

theorem summable_cross (hRH : RiemannHypothesis) (w : BHB.Weight) (L : LowBand.Data) {T : ℝ} (hT : 2 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (deriv riemannZeta ρ * BmolP L.P L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly S c ρ)) *
        (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨C, hC⟩ := BHB.Red.norm_deriv_zeta_le
  refine BHB.Red.summable_zsum_of_poly w hT
    (F := fun s => deriv riemannZeta s * BmolP L.P L.θ T s * (starRingEnd ℂ) (D9.dirPoly S c s))
    (M := C * ((∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n|)) 1 fun ρ => ?_
  have hρ := BHB.Red.zero_eq hRH ρ
  have h := hC (ρ : ℂ).im
  rw [← hρ] at h
  have hB : ‖BmolP L.P L.θ T ρ‖ ≤ ∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k| := by
    unfold BmolP
    rw [hρ]
    exact D9.AsmAux.norm_dir_le _ _ _
  have hA : ‖D9.dirPoly S c ρ‖ ≤ ∑ n ∈ S, |c n| := by
    unfold D9.dirPoly
    rw [hρ]
    exact D9.AsmAux.norm_dir_le _ _ _
  have hC0 : 0 ≤ C * (1 + |(ρ : ℂ).im|) := (norm_nonneg _).trans h
  show ‖deriv riemannZeta ρ * BmolP L.P L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly S c ρ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_one]
  calc ‖deriv riemannZeta ρ‖ * ‖BmolP L.P L.θ T ρ‖ * ‖D9.dirPoly S c ρ‖
      ≤ C * (1 + |(ρ : ℂ).im|) * (∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n| :=
        mul_le_mul (mul_le_mul h hB (norm_nonneg _) hC0) hA (norm_nonneg _)
          (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ = C * ((∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n|) * (1 + |(ρ : ℂ).im|) := by
        ring

def mainOf (D : NData) (T : ℝ) : ℝ :=
  ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n

theorem part_bound (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) (D : NData) (R : ℕ)
    (hR : ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R) {C1 C2 : ℝ}
    (h1 : ∀ᶠ T in atTop, ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C1 * T * Real.log T)
    (h2 : ∀ᶠ T in atTop, ‖D.LinV w T - D.MainV w T‖ ≤ C2 * T * Real.log T) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
  obtain ⟨C3, η3, T3, hη3, h3⟩ := D.MainV_approx_Phi w β hβ
  obtain ⟨C4, h4⟩ := D.main_ident w β R hR
  refine ⟨C1 + C2 + |C3| + C4, ?_⟩
  filter_upwards [h1, h2, h4, eventually_ge_atTop (max T3 3)] with T e1 e2 e4 hT
  have hT3 : T ≥ T3 := le_trans (le_max_left _ _) hT
  have hT0 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have e3 := h3 T hT3
  have e3' : C3 * T ^ (1 - η3) ≤ |C3| * T * Real.log T := D9.AsmAux.rpow_le_TL hη3 hT0
  rw [D.LinVp_eq_LinV w (by linarith)] at e1
  have key : D.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ) =
      (D.ZV w T - (D.LinV w T - D.Gdiag w T + D.Forw w T)) + (D.LinV w T - D.MainV w T) +
        (D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)) +
        (((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T -
          ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ)) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  have e4' := e4
  unfold mainOf
  linarith

def sideS : ℝ → ℕ → Prop := fun _ _ => True
def sideL (θ₁ : ℝ) : ℝ → ℕ → Prop := fun T n => T ^ θ₁ < (n : ℝ)

theorem coef_split {h θ₁ : ℝ} {R : ℕ} {M : ℝ} {a : ℝ → ℕ → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hc : CondN h R M T (a T)) (n : ℕ) :
    a T n = coef h R M a θ₁ sideS T n + coef h R M a h (sideL θ₁) T n := by
  classical
  unfold coef supp
  by_cases ha : a T n = 0
  · simp [ha]
  · obtain ⟨hn1, hnT, hR⟩ := hc.supp n ha
    by_cases hs : (n : ℝ) ≤ T ^ θ₁
    · have m1 : n ∈ (Krange θ₁ T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideS T n :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hs)⟩,
          hc, ha, hR, trivial⟩
      have m2 : n ∉ (Krange h T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideL θ₁ T n := by
        intro hm
        have := (Finset.mem_filter.mp hm).2.2.2.2
        exact absurd hs (not_le.mpr this)
      rw [if_pos m1, if_neg m2, add_zero]
    · push Not at hs
      have m1 : n ∉ (Krange θ₁ T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideS T n := by
        intro hm
        have := BHB.Red.le_of_mem_Krange (by linarith) (Finset.mem_filter.mp hm).1
        linarith
      have m2 : n ∈ (Krange h T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideL θ₁ T n :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩,
          hc, ha, hR, hs⟩
      rw [if_neg m1, if_pos m2, zero_add]

theorem supp_sub {h len : ℝ} {R : ℕ} {M : ℝ} {a : ℝ → ℕ → ℝ} {side : ℝ → ℕ → Prop} {T : ℝ}
    (hc : CondN h R M T (a T)) : supp h R M a len side T ⊆ Krange h T := by
  classical
  intro n hn
  have hm := Finset.mem_filter.mp hn
  obtain ⟨hn1, hnT, _⟩ := hc.supp n hm.2.2.1
  exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩

theorem mixed_core (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ)
    (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T := by
  intro ε hε
  classical
  set θ₁ := cutθ θ h with hθ₁
  have hθθ₁ : θ < θ₁ := lt_cutθ hθ' hh'
  have hθ₁h : θ₁ < 1 / 2 := cutθ_lt hθ' hh'
  have hθ₁0 : 0 < θ₁ := hθ.trans hθθ₁
  set Ds := numData P hθ hθ' hPb h R M a θ₁ hθ₁0 (by linarith) sideS with hDs
  set Dl := numData P hθ hθ' hPb h R M a h hh hh' (sideL θ₁) with hDl
  obtain ⟨β, hβ⟩ := LowBand.smooth_sums hRH w
  have hRs : ∀ D : NData, D = Ds ∨ D = Dl → ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R := by
    rintro D (rfl | rfl) <;>
    exact Eventually.of_forall fun T n hn => (Finset.mem_filter.mp hn).2.2.2.1

  obtain ⟨Cs, hCs⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖Ds.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Ds T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
    have hD : Ds.h < 1 / 2 := hθ₁h
    obtain ⟨C1, η1, T1, hη1, h1⟩ := Ds.reduction_short hRH w hD
    obtain ⟨C2, T2, h2⟩ := Ds.dev_short w hD
    refine part_bound w β hβ Ds R (hRs Ds (Or.inl rfl)) (C1 := |C1|) (C2 := |C2|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max T1 3)] with T hT
      exact (h1 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.rpow_le_TL hη1 (le_trans (le_max_right _ _) hT))
    · filter_upwards [eventually_ge_atTop (max T2 3)] with T hT
      exact (h2 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.lin_le_TL (le_trans (le_max_right _ _) hT))

  obtain ⟨Cl, hCl⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖Dl.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Dl T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
    have hlow : ∀ᶠ T in atTop, ∀ n ∈ Dl.S T, T ^ Dl.L.θ < (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with T hT n hn
      have hs : T ^ θ₁ < (n : ℝ) := (Finset.mem_filter.mp hn).2.2.2.2
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hT hθθ₁.le) hs
    obtain ⟨C1, h1⟩ := Dl.reduction_long hRH w hlow
    have hv : ∀ᶠ T : ℝ in atTop, ∀ n, Dl.v T n = if T ^ cutθ Dl.L.θ Dl.h < (n : ℝ) then a T n else 0 := by
      filter_upwards [ha, eventually_ge_atTop 1] with T hc hT n
      show coef h R M a h (sideL θ₁) T n = if T ^ θ₁ < (n : ℝ) then a T n else 0
      have hsplit := coef_split (θ₁ := θ₁) hT hc n
      split_ifs with hs
      · have h0 : coef h R M a θ₁ sideS T n = 0 := by
          unfold coef
          rw [if_neg]
          intro hm
          have := BHB.Red.le_of_mem_Krange (by linarith) (Finset.mem_filter.mp hm).1
          linarith
        linarith
      · unfold coef
        rw [if_neg]
        intro hm
        exact hs (Finset.mem_filter.mp hm).2.2.2.2
    obtain ⟨C2, h2⟩ := Dl.dev_long hRH w R M a ha hv
    exact part_bound w β hβ Dl R (hRs Dl (Or.inr rfl)) h1 h2

  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (2 * π * (|Cs| + |Cl|) / ε)
  filter_upwards [hCs, hCl, ha, hlog, eventually_ge_atTop 3] with T es el hc hL hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos hT1
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  set B : ℂ → ℂ := fun s => BmolP Ds.L.P Ds.L.θ T s

  have hX : ∀ s : ℂ, Xpoly (a T) s = Ds.V T s + Dl.V T s := by
    intro s
    have hfin : ∀ D : NData, D = Ds ∨ D = Dl → Summable fun n : ℕ => (D.v T n : ℂ) * (n : ℂ) ^ (-s) := by
      intro D _
      exact summable_of_ne_finset_zero (s := D.S T) fun n hn => by rw [D.hv T n hn]; simp
    have e1 : (∑' n : ℕ, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Ds.S T, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Ds.hv T n hn]; simp)
    have e2 : (∑' n : ℕ, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Dl.S T, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Dl.hv T n hn]; simp)
    unfold Xpoly NData.V D9.dirPoly
    rw [← e1, ← e2, ← (hfin Ds (Or.inl rfl)).tsum_add (hfin Dl (Or.inr rfl))]
    refine tsum_congr fun n => ?_
    rw [coef_split (θ₁ := θ₁) hT1.le hc n]
    show ((coef h R M a θ₁ sideS T n + coef h R M a h (sideL θ₁) T n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      (coef h R M a θ₁ sideS T n : ℂ) * (n : ℂ) ^ (-s) + (coef h R M a h (sideL θ₁) T n : ℂ) * (n : ℂ) ^ (-s)
    push_cast; ring

  have hss := summable_cross hRH w Ds.L hT2 (Ds.S T) (Ds.v T)
  have hsl := summable_cross hRH w Dl.L hT2 (Dl.S T) (Dl.v T)
  refine ⟨(Ds.ZV w T + Dl.ZV w T) / (L : ℂ), ?_, ?_⟩
  · have hsum := (hss.hasSum.add hsl.hasSum).div_const (L : ℂ)
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) =
        fun z : Zeta23.zetaZeroConfig.carrier => ((Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * BmolP Ds.L.P Ds.L.θ T z * (starRingEnd ℂ) (D9.dirPoly (Ds.S T) (Ds.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ) + (Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * BmolP Dl.L.P Dl.L.θ T z * (starRingEnd ℂ) (D9.dirPoly (Dl.S T) (Dl.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ)) / (L : ℂ) := by
      funext z
      rw [hX z]
      unfold TMA.cw detector
      simp only [star_add]
      show ((Zeta23.zeroMult (z : ℂ) * w.h ((z : ℂ).im / T) : ℝ) : ℂ) *
        (deriv riemannZeta z * BmolP Ds.L.P Ds.L.θ T z / (L : ℂ) *
          ((starRingEnd ℂ) (Ds.V T z) + (starRingEnd ℂ) (Dl.V T z))) = _
      have hLL : Dl.L = Ds.L := rfl
      push_cast
      unfold NData.V
      rw [hLL]
      ring
    rw [hfun]
    exact hsum
  ·
    have hMM : MM T (molCoef P θ T) (a T) = L⁻¹ ^ 2 * (mainOf Ds T + mainOf Dl T) := by
      unfold MM
      congr 1
      have hinner : ∀ k : ℕ, ∑' n : ℕ, molCoef P θ T k * a T n / n * ckn T k n =
          ∑ n ∈ Krange h T, molCoef P θ T k * a T n / n * ckn T k n := by
        intro k
        refine tsum_eq_sum fun n hn => ?_
        have : a T n = 0 := by
          by_contra ha0
          obtain ⟨hn1, hnT, _⟩ := hc.supp n ha0
          exact hn (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩)
        rw [this]; simp
      simp_rw [hinner]
      rw [tsum_eq_sum (s := Krange θ T) (fun k hk => by
        rw [molCoef_eq_zero P hθ hT1 hk]; simp), Finset.sum_comm]
      have hb : ∀ n ∈ Krange h T, ∑ k ∈ Krange θ T, molCoef P θ T k * a T n / n * ckn T k n =
          a T n / n * ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n := by
        intro n _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [molCoef_eq_b P hθ hθ' hT1 hk]
        ring
      rw [Finset.sum_congr rfl hb]
      have hsplit : ∀ n ∈ Krange h T, a T n / n * ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n =
          Ds.v T n / n * ∑ k ∈ Krange Ds.L.θ T, Ds.L.b T k * ckn T k n +
            Dl.v T n / n * ∑ k ∈ Krange Dl.L.θ T, Dl.L.b T k * ckn T k n := by
        intro n _
        set G := ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n
        show a T n / n * G = coef h R M a θ₁ sideS T n / n * G + coef h R M a h (sideL θ₁) T n / n * G
        rw [coef_split (θ₁ := θ₁) hT1.le hc n]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      unfold mainOf
      congr 1
      · exact (Finset.sum_subset (supp_sub hc) fun n _ hn => by rw [Ds.hv T n hn]; simp).symm
      · exact (Finset.sum_subset (supp_sub hc) fun n _ hn => by rw [Dl.hv T n hn]; simp).symm
    rw [hMM]
    have hDsc : TMA.Dsc T = T * L / (2 * π) := rfl
    have hkey : (Ds.ZV w T + Dl.ZV w T) / (L : ℂ) -
        ((w.kap1 * (L⁻¹ ^ 2 * (mainOf Ds T + mainOf Dl T)) * TMA.Dsc T : ℝ) : ℂ) =
        ((Ds.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Ds T : ℝ) : ℂ)) +
          (Dl.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Dl T : ℝ) : ℂ))) / (L : ℂ) := by
      rw [hDsc]
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
      push_cast
      field_simp
      ring
    rw [hkey, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_iff₀ hL0]
    have hDsc0 : TMA.Dsc T = T * L / (2 * π) := rfl
    rw [hDsc0]
    have hb := (norm_add_le _ _).trans (add_le_add es el)
    have hε' : 2 * π * (|Cs| + |Cl|) ≤ ε * L := by
      rw [div_le_iff₀ hε] at hL; linarith
    have hfin : Cs * T * L + Cl * T * L ≤ ε * (T * L / (2 * π)) * L := by
      have h1 : Cs * T * L + Cl * T * L ≤ (|Cs| + |Cl|) * T * L := by
        have := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self Cs) (le_abs_self Cl))
          (mul_nonneg hT0.le hL0.le)
        nlinarith
      have h2 : (|Cs| + |Cl|) * T * L ≤ ε * (T * L / (2 * π)) * L := by
        have e : ε * (T * L / (2 * π)) * L = (ε * L) * (T * L) / (2 * π) := by ring
        rw [e, le_div_iff₀ hπ]
        have := mul_le_mul_of_nonneg_right hε' (mul_nonneg hT0.le hL0.le)
        nlinarith
      linarith
    linarith

theorem Bmol_smul (P : Polynomial ℝ) (c θ T : ℝ) (s : ℂ) :
    Bmol (Polynomial.C c * P) θ T s = (c : ℂ) * Bmol P θ T s := by
  unfold Bmol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  push_cast; ring

theorem molCoef_smul (P : Polynomial ℝ) (c θ T : ℝ) (k : ℕ) :
    molCoef (Polynomial.C c * P) θ T k = c * molCoef P θ T k := by
  unfold molCoef Ptilde
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  · ring

theorem MM_smul (P : Polynomial ℝ) (c θ T : ℝ) (a : ℕ → ℝ) :
    MM T (molCoef (Polynomial.C c * P) θ T) a = c * MM T (molCoef P θ T) a := by
  unfold MM
  simp_rw [molCoef_smul]
  have : ∀ k n : ℕ, c * molCoef P θ T k * a n / n * ckn T k n = c * (molCoef P θ T k * a n / n * ckn T k n) :=
    fun _ _ => by ring
  simp_rw [this, tsum_mul_left]
  ring

end Asm

theorem mixed_general_c (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T := by
  have _ := hP
  intro ε hε
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc 0 1))
  set c : ℝ := 1 / (1 + |B|) with hcdef
  have hc0 : 0 < c := by positivity
  set P' := Polynomial.C c * P
  have hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P'.eval x| ≤ 1 := by
    intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hc0]
    have h1 : |P.eval x| ≤ |B| := (Real.norm_eq_abs _ ▸ hB x hx).trans (le_abs_self B)
    rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  filter_upwards [Asm.mixed_core hRH w P' hPb hθ hθ' hh hh' R M a ha (c * ε) (by positivity)]
    with T ⟨v, hv, hb⟩
  refine ⟨v / c, ?_, ?_⟩
  · have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) = fun z : Zeta23.zetaZeroConfig.carrier =>
          (TMA.cw w.h T z : ℂ) * (detector P' θ T z * star (Xpoly (a T) z)) / (c : ℂ) := by
      funext z
      unfold detector
      rw [Asm.Bmol_smul]
      field_simp
    rw [hfun]
    exact hv.div_const (c : ℂ)
  · rw [Asm.MM_smul] at hb
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have e : v / c - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ) =
        (v - ((w.kap1 * (c * MM T (molCoef P θ T) (a T)) * TMA.Dsc T : ℝ) : ℂ)) / c := by
      push_cast
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, div_le_iff₀ hc0]
    linarith

end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Main

section Src_Distinct67_WPD_MM_Comb

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

theorem mem_dpt_append {d r : ℕ} {Y : ℝ} {p : Fin d → ℕ} {q : Fin r → ℕ} :
    Fin.append p q ∈ distinctPrimeTuples (d + r) Y ↔
      p ∈ distinctPrimeTuples d Y ∧ q ∈ distinctPrimeTuples r Y ∧ ∀ i j, p i ≠ q j := by
  simp only [mem_dpt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => by simpa using h1 (Fin.castAdd r i), fun a b hab => ?_⟩,
      ⟨fun j => by simpa using h1 (Fin.natAdd d j), fun a b hab => ?_⟩, fun i j hij => ?_⟩
    · have := @h2 (Fin.castAdd r a) (Fin.castAdd r b) (by simpa using hab)
      exact Fin.castAdd_injective _ _ this
    · have := @h2 (Fin.natAdd d a) (Fin.natAdd d b) (by simpa using hab)
      exact Fin.natAdd_injective _ _ this
    · have := @h2 (Fin.castAdd r i) (Fin.natAdd d j) (by simpa using hij)
      have h3 := congrArg Fin.val this
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h3
      have := i.isLt
      omega
  · rintro ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hpq⟩
    refine ⟨fun k => ?_, fun a b hab => ?_⟩
    · induction k using Fin.addCases with
      | left i => simpa using hp1 i
      | right j => simpa using hq1 j
    · induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left] at hab
          rw [hp2 hab]
        | right j' =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact absurd hab (hpq i j')
      | right j =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact absurd hab.symm (hpq i' j)
        | right j' =>
          simp only [Fin.append_right] at hab
          rw [hq2 hab]

theorem sum_dpt_append (d r : ℕ) (Y : ℝ) (F : (Fin (d + r) → ℕ) → ℝ) :
    ∑ w ∈ distinctPrimeTuples (d + r) Y, F w =
      ∑ p ∈ distinctPrimeTuples d Y, ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j),
        F (Fin.append p q) := by
  classical
  have e : ∑ x ∈ (distinctPrimeTuples d Y ×ˢ distinctPrimeTuples r Y).filter (fun x => ∀ i j, x.1 i ≠ x.2 j),
      F (Fin.append x.1 x.2) =
      ∑ p ∈ distinctPrimeTuples d Y, ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j),
        F (Fin.append p q) := by
    rw [Finset.sum_filter,
      Finset.sum_product' (f := fun p q => if ∀ i j, p i ≠ q j then F (Fin.append p q) else 0)]
    simp_rw [Finset.sum_filter]
  rw [← e]
  refine Finset.sum_nbij' (fun w => (fun i => w (Fin.castAdd r i), fun j => w (Fin.natAdd d j)))
    (fun x => Fin.append x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hw' : Fin.append (fun i => w (Fin.castAdd r i)) (fun j => w (Fin.natAdd d j)) ∈
        distinctPrimeTuples (d + r) Y := by
      rw [Fin.append_castAdd_natAdd]; exact hw
    obtain ⟨h1, h2, h3⟩ := mem_dpt_append.mp hw'
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    exact mem_dpt_append.mpr ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro x _
    refine Prod.ext ?_ ?_
    · funext i; exact Fin.append_left _ _ i
    · funext j; exact Fin.append_right _ _ j
  · intro w _
    simp only [Fin.append_castAdd_natAdd]

def Sk {d : ℕ} (p : Fin d → ℕ) (k : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i => p i ∣ k)

theorem prod_eq_prod_image' {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (A : Finset (Fin d)) :
    ∏ i ∈ A, p i = ∏ a ∈ A.image p, a := by
  classical
  exact (Finset.prod_image (f := fun a => a) (fun a _ b _ h => hp h)).symm

theorem prod_Sk_dvd {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) (k : ℕ) :
    ∏ i ∈ Sk p k, p i ∣ k := by
  classical
  rw [prod_eq_prod_image' hp]
  refine Finset.prod_primes_dvd k (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact (hpr i).prime
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2

theorem coprime_div_Sk {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) {k : ℕ}
    (hk : Squarefree k) : Nat.Coprime (k / ∏ i ∈ Sk p k, p i) (∏ i, p i) := by
  refine Nat.Coprime.prod_right fun i _ => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hpr i)]
  intro h
  have hg := prod_Sk_dvd hp hpr k
  have hdk : p i ∣ k := h.trans (Nat.div_dvd_of_dvd hg)
  have hi : i ∈ Sk p k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩
  have h1 : p i ∣ ∏ j ∈ Sk p k, p j := Finset.dvd_prod_of_mem p hi
  have h2 : p i * p i ∣ k := by
    have := Nat.mul_dvd_mul h1 h
    rwa [Nat.mul_div_cancel' hg] at this
  exact (hpr i).one_lt.ne' (Nat.isUnit_iff.mp (hk _ h2))

theorem Sk_mul {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (S : Finset (Fin d)) {k' : ℕ} (hk' : Nat.Coprime k' (∏ i, p i)) : Sk p ((∏ i ∈ S, p i) * k') = S := by
  ext i
  simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul (hpr i)).mp h with h1 | h1
    · exact (WPB.WK.dvd_prod_iff p hp hpr S i).mp h1
    · exfalso
      have h2 : p i ∣ ∏ j, p j := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have h3 : Nat.Coprime (p i) (∏ j, p j) := Nat.Coprime.coprime_dvd_left h1 hk'
      exact ((Nat.Prime.coprime_iff_not_dvd (hpr i)).mp h3) h2
  · intro h
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem p h) _

theorem sum_gcd_split {d : ℕ} (p : Fin d → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) (N : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k) :
    ∑ k ∈ Finset.Icc 1 N, f k =
      ∑ S : Finset (Fin d), ∑ k' ∈ (Finset.Icc 1 N).filter (fun k' => Nat.Coprime k' (∏ i, p i)),
        f ((∏ i ∈ S, p i) * k') := by
  classical
  rw [← Finset.sum_product' (f := fun S k' => f ((∏ i ∈ S, p i) * k'))]
  refine Finset.sum_bij_ne_zero (fun k _ _ => (Sk p k, k / ∏ i ∈ Sk p k, p i)) ?_ ?_ ?_ ?_
  · intro k _ hfk
    obtain ⟨h1, h2, h3⟩ := hf k hfk
    have hg := prod_Sk_dvd hp hpr k
    have hgpos : 0 < ∏ i ∈ Sk p k, p i := Finset.prod_pos fun i _ => (hpr i).pos
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg) hgpos, (Nat.div_le_self _ _).trans h2⟩,
      coprime_div_Sk hp hpr h3⟩
  · intro k₁ _ _ k₂ _ _ he
    simp only [Prod.mk.injEq] at he
    calc k₁ = (∏ i ∈ Sk p k₁, p i) * (k₁ / ∏ i ∈ Sk p k₁, p i) :=
          (Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k₁)).symm
      _ = (∏ i ∈ Sk p k₂, p i) * (k₂ / ∏ i ∈ Sk p k₂, p i) := by rw [he.2, he.1]
      _ = k₂ := Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k₂)
  · rintro ⟨S, k'⟩ hx hne
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hx
    obtain ⟨h1, h2, -⟩ := hf _ hne
    refine ⟨(∏ i ∈ S, p i) * k', Finset.mem_Icc.mpr ⟨h1, h2⟩, hne, ?_⟩
    have hS := Sk_mul hp hpr S hx.2
    simp only [hS, Prod.mk.injEq, true_and]
    exact Nat.mul_div_cancel_left k' (Finset.prod_pos fun i _ => (hpr i).pos)
  · intro k _ _
    simp only
    rw [Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k)]

theorem coprime_tuple_iff {d r : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) {q : Fin r → ℕ}
    (hqr : ∀ j, (q j).Prime) : Nat.Coprime (∏ j, q j) (∏ i, p i) ↔ ∀ i j, p i ≠ q j := by
  constructor
  · intro h i j hij
    have := Nat.coprime_prod_right_iff.mp (Nat.coprime_prod_left_iff.mp h j (Finset.mem_univ _)) i
      (Finset.mem_univ _)
    rw [Nat.coprime_primes (hqr j) (hpr i)] at this
    exact this hij.symm
  · intro h
    refine Nat.Coprime.prod_left fun j _ => Nat.Coprime.prod_right fun i _ => ?_
    rw [Nat.coprime_primes (hqr j) (hpr i)]
    exact fun hij => h i j hij.symm

theorem sum_coprime_split {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) (N : ℕ) (Y : ℝ) (hNY : N ≤ ⌊Y⌋₊)
    (f : ℕ → ℝ)
    (hf : ∀ k, Nat.Coprime k (∏ i, p i) → f k ≠ 0 → k ≤ N ∧ Squarefree k ∧ k.primeFactors.card < 3) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k (∏ i, p i)), f k =
      ∑ r ∈ Finset.range 3, ((r.factorial : ℝ))⁻¹ *
        ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j), f (∏ j, q j) := by
  classical
  set F : ℕ → ℝ := fun k => if Nat.Coprime k (∏ i, p i) then f k else 0 with hF
  have hFf : ∀ k, F k ≠ 0 → Nat.Coprime k (∏ i, p i) ∧ f k ≠ 0 := by
    intro k hk
    by_cases hc : Nat.Coprime k (∏ i, p i)
    · refine ⟨hc, fun h => hk ?_⟩
      simp only [hF, h, ite_self]
    · exact absurd (by simp only [hF, hc, if_false]) hk
  rw [Finset.sum_filter]
  show ∑ k ∈ Finset.Icc 1 N, F k = _
  rw [sum_split_card (Finset.Icc 1 N) F 3 (fun k _ hk => (hf k (hFf k hk).1 (hFf k hk).2).2.2)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors.card = r), F k =
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k.primeFactors.card = r), F k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : F k = 0
    · simp [hk]
    · have hsq := (hf k (hFf k hk).1 (hFf k hk).2).2.1
      simp [hsq]
  have e2 := sum_dpt_prod r N Y hNY F (fun q _ hne => (hf _ (hFf _ hne).1 (hFf _ hne).2).1)
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [e1, eq_inv_mul_iff_mul_eq₀ hfac, ← e2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq).1 j).2
  by_cases h : ∀ i j, p i ≠ q j
  · rw [if_pos h]
    simp only [hF, if_pos ((coprime_tuple_iff hpr hqr).mpr h)]
  · rw [if_neg h]
    simp only [hF]
    rw [if_neg (fun hc => h ((coprime_tuple_iff hpr hqr).mp hc))]

theorem sort_image_getD {d : ℕ} {p : Fin d → ℕ} (hp : StrictMono p) (i : Fin d) :
    ((Finset.univ.image p).sort (· ≤ ·)).getD i 0 = p i := by
  classical
  have hc : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  have h := Finset.orderEmbOfFin_unique hc (f := p) (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hp
  have hlen : (i : ℕ) < ((Finset.univ.image p).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, hc]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hlen, congrFun h i, Finset.orderEmbOfFin_apply]
  rfl

theorem kernCoef_tuple {d : ℕ} (K : (Fin d → ℝ) → ℝ) (hKs : FnSymm K) (T : ℝ) {p : Fin d → ℕ}
    (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    kernCoef d K T (∏ i, p i) = (∏ i, un T (p i)) * K (fun i => un T (p i)) := by
  classical
  rw [kernCoef, if_pos ⟨squarefree_prod_tuple hp hpr, card_primeFactors_prod_tuple hp hpr⟩,
    primeFactors_prod_tuple hp hpr, Finset.prod_image (fun a _ b _ h => hp h)]
  congr 1
  set σ := Tuple.sort p
  have hmono : StrictMono (p ∘ σ) := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  have himg : Finset.univ.image p = Finset.univ.image (p ∘ σ) := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]
  rw [himg]
  simp_rw [sort_image_getD hmono]
  exact hKs σ (fun i => un T (p i))

theorem squarefree_prod_sub {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : Squarefree (∏ i ∈ A, p i) :=
  (squarefree_prod_tuple hp hpr).squarefree_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ A))

theorem varpi_prod {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : varpi (∏ i ∈ A, p i) = ∑ i ∈ A, Real.log (p i) ^ 2 := by
  classical
  have hpr' : ∀ a ∈ A.image p, a.Prime := fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha; exact hpr i
  have hsq := squarefree_prod_sub hp hpr A
  rw [varpi, ← Finset.sum_filter_of_ne (p := Nat.Prime) ?_]
  · rw [← Nat.primeFactors_eq_to_filter_divisors_prime, prod_eq_prod_image' hp, Nat.primeFactors_prod hpr',
      Finset.sum_image (fun a _ b _ h => hp h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (hpr i), sq]
  · intro e he hne
    have hΛ : ArithmeticFunction.vonMangoldt e ≠ 0 := left_ne_zero_of_mul hne
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he), hΛ⟩

theorem moebius_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : (ArithmeticFunction.moebius (∏ i ∈ A, p i) : ℝ) = (-1) ^ A.card := by
  have h : ArithmeticFunction.moebius (∏ i ∈ A, p i) = ∏ i ∈ A, ArithmeticFunction.moebius (p i) :=
    ArithmeticFunction.isMultiplicative_moebius.map_prod p A fun i _ j _ hij =>
      (Nat.coprime_primes (hpr i) (hpr j)).mpr (hp.ne hij)
  rw [h, Finset.prod_congr rfl fun i _ => ArithmeticFunction.moebius_apply_prime (hpr i), Finset.prod_const]
  push_cast
  ring

def cexp (T : ℝ) (k' n' : ℕ) : ℝ :=
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0

theorem ckn_eq (T : ℝ) (k n : ℕ) : ckn T k n = cexp T (k / Nat.gcd k n) (n / Nat.gcd k n) := rfl

theorem ckn_mul (T : ℝ) {g k' m : ℕ} (hg : 0 < g) (hcop : Nat.Coprime k' m) :
    ckn T (g * k') (g * m) = cexp T k' m := by
  rw [ckn_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hg,
    Nat.mul_div_cancel_left _ hg]

theorem cexp_support {T : ℝ} {k' m : ℕ} (h : cexp T k' m ≠ 0) :
    Squarefree k' ∧ k'.primeFactors.card < 3 := by
  unfold cexp at h
  split_ifs at h with h1 h2 h3
  · subst h1; simp
  · refine ⟨h2.prime.squarefree, ?_⟩
    rw [h2.primeFactors]; simp
  · exact ⟨h3.1, by omega⟩
  · exact absurd rfl h

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Comb

section Src_Distinct67_WPD_MM_Ident

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

def lam (q : ℕ) : ℝ := Real.log q / q

def c2 (q : ℕ) : ℝ := Real.log q / ((q : ℝ) - 1)

def eps (q : ℕ) : ℝ := Real.log q / ((q : ℝ) * ((q : ℝ) - 1))

def dl (d : ℕ) {e : ℕ} (i : Fin e) (q : ℕ) : ℝ := if d ≤ (i : ℕ) then eps q else 0

def Pc (P : Polynomial ℝ) (θ t : ℝ) : ℝ := P.eval (1 - min (max t 0) θ / θ)

def ind (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

def psi (r : ℕ) {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  match r with
  | 0 => (1 - ∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2
  | 1 => 1 - ∑ i ∈ Sᶜ, u i - s / 2
  | _ => 1

def Hr (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (Pc P θ (∑ i ∈ S, u i + s) * psi r S u s)

def Gr (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (x : Fin (d + r) → ℝ) : ℝ :=
  K (fun i => x (Fin.castAdd r i)) * (∏ j : Fin r, ind (x (Fin.natAdd d j))) *
    Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j))

theorem Pc_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    Ptilde P θ t = Pc P θ t := by
  rw [Ptilde_eqOn hP hθ (Set.mem_Ici.mpr ht), Pc, max_eq_left ht]

theorem lam_add_eps {q : ℕ} (hq : 2 ≤ q) : lam q + eps q = c2 q := by
  have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (q : ℝ) ≠ 0 := by linarith
  simp only [lam, eps, c2]
  field_simp
  ring

theorem un_nonneg {T : ℝ} (hT : 1 < T) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ un T q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_pos hT).le

theorem un_prod {T : ℝ} {ι : Type*} (A : Finset ι) {f : ι → ℕ} (hf : ∀ i ∈ A, f i ≠ 0) :
    un T (∏ i ∈ A, f i) = ∑ i ∈ A, un T (f i) := by
  simp only [un]
  rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod (fun i hi => by exact_mod_cast hf i hi)]

theorem un_mul {T : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : un T (a * b) = un T a + un T b := by
  simp only [un]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), add_div]

theorem le_floor_of_un_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) {R' R : ℝ} (hk' : un T k ≤ R')
    (hR : R' ≤ R) : k ≤ ⌊T ^ R⌋₊ := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log k ≤ Real.log T * R' := by
    rw [un, div_le_iff₀ hL] at hk'; linarith
  apply Nat.le_floor
  calc (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hk0).symm
    _ ≤ Real.exp (Real.log T * R') := Real.exp_le_exp.mpr h1
    _ = T ^ R' := (Real.rpow_def_of_pos (by linarith) R').symm
    _ ≤ T ^ R := Real.rpow_le_rpow_of_exponent_le hT.le hR

theorem molCoef_supp {P : Polynomial ℝ} {θ T R : ℝ} (hT : 1 < T) (hθR : θ ≤ R) {k : ℕ}
    (hk : molCoef P θ T k ≠ 0) : 1 ≤ k ∧ k ≤ ⌊T ^ R⌋₊ ∧ Squarefree k := by
  have hμ : ArithmeticFunction.moebius k ≠ 0 := by
    intro h; apply hk; simp [molCoef, h]
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hPt : Ptilde P θ (un T k) ≠ 0 := right_ne_zero_of_mul hk
  have hu : un T k ≤ θ := by
    by_contra h
    apply hPt
    simp only [Ptilde]
    rw [if_neg (fun h' => h h'.2)]
  exact ⟨hk1, le_floor_of_un_le hT hk1 hu hθR, hsq⟩

theorem cexp_eval {T : ℝ} (hT : 1 < T) {d r : ℕ} (hr : r < 3) {p : Fin d → ℕ} (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime)
    (S : Finset (Fin d)) :
    (-1 : ℝ) ^ r * cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) * (Real.log T)⁻¹ ^ 2 =
      (Real.log T)⁻¹ ^ r * (∏ j, c2 (q j)) * psi r S (fun i => un T (p i)) (∑ j, un T (q j)) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hLne : Real.log T ≠ 0 := hL.ne'
  have hlogm : Real.log ((∏ i ∈ Sᶜ, p i : ℕ) : ℝ) = Real.log T * ∑ i ∈ Sᶜ, un T (p i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [un]; field_simp
  have hvarpi : varpi (∏ i ∈ Sᶜ, p i) = Real.log T ^ 2 * ∑ i ∈ Sᶜ, un T (p i) ^ 2 := by
    rw [varpi_prod hp hpr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [un]; field_simp
  interval_cases r
  · simp only [Fin.prod_univ_zero, cexp, ↓reduceIte, psi, pow_zero, one_mul]
    rw [hlogm, hvarpi]
    field_simp
  · rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one]
    have h0 := hqr 0
    rw [cexp, if_neg h0.one_lt.ne', if_pos h0, hlogm]
    rw [show Real.log (q 0 : ℝ) / ((q 0 : ℝ) - 1) = c2 (q 0) from rfl]
    simp only [psi, un]
    field_simp
    ring
  · have hc := card_primeFactors_prod_tuple hq hqr
    have hsq := squarefree_prod_tuple hq hqr
    have hne1 : ∏ j, q j ≠ 1 := fun h => by rw [h] at hc; simp at hc
    have hnp : ¬ (∏ j, q j).Prime := fun h => by rw [h.primeFactors] at hc; simp at hc
    rw [cexp, if_neg hne1, if_neg hnp, if_pos ⟨hsq, hc⟩, primeFactors_prod_tuple hq hqr,
      Finset.prod_image (fun a _ b _ h => hq h)]
    simp only [psi, c2]
    ring

theorem term_eval {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {T : ℝ} (hT : 1 < T) {r : ℕ} (hr : r < 3)
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ((Real.log T)⁻¹ ^ 2 * (molCoef P θ T ((∏ i ∈ S, p i) * ∏ j, q j) *
        ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i))) =
    (Real.log T)⁻¹ ^ (d + r) * ((∏ i, lam (p i)) * ∏ j, c2 (q j)) *
      (K (fun i => un T (p i)) * ((-1 : ℝ) ^ S.card *
        (Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          psi r S (fun i => un T (p i)) (∑ j, un T (q j))))) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hP0 : ∏ i, (p i : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hpr i).ne_zero
  have h1 : kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) := by
    rw [kernCoef_tuple K hKs T hp hpr, prod_un_eq, Nat.cast_prod]
    simp only [lam, Finset.prod_div_distrib]
    field_simp
  have hqp : Nat.Coprime (∏ j, q j) (∏ i, p i) := (coprime_tuple_iff hpr hqr).mpr hpq
  have hcopS : Nat.Coprime (∏ i ∈ S, p i) (∏ j, q j) :=
    (hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S))).symm
  have hS0 : ∀ i ∈ S, p i ≠ 0 := fun i _ => (hpr i).ne_zero
  have hq0 : ∀ j ∈ (Finset.univ : Finset (Fin r)), q j ≠ 0 := fun j _ => (hqr j).ne_zero
  have hun : un T ((∏ i ∈ S, p i) * ∏ j, q j) = ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) := by
    rw [un_mul (Finset.prod_ne_zero_iff.mpr hS0) (Finset.prod_ne_zero_iff.mpr hq0), un_prod S hS0,
      un_prod Finset.univ hq0]
  have hnn : 0 ≤ ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) :=
    add_nonneg (Finset.sum_nonneg fun i _ => un_nonneg hT (hpr i).one_lt.le)
      (Finset.sum_nonneg fun j _ => un_nonneg hT (hqr j).one_lt.le)
  have h2 : molCoef P θ T ((∏ i ∈ S, p i) * ∏ j, q j) =
      (-1) ^ S.card * (-1) ^ r * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) := by
    rw [molCoef, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopS, hun,
      Pc_eq hP hθ hnn]
    push_cast
    rw [moebius_prod_tuple hp hpr S]
    have := moebius_prod_tuple hq hqr Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
  have hcop' : Nat.Coprime (∏ j, q j) (∏ i ∈ Sᶜ, p i) :=
    hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ))
  have h3 : ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i) = cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) := by
    rw [← Finset.prod_mul_prod_compl S p]
    exact ckn_mul T (Finset.prod_pos fun i _ => (hpr i).pos) hcop'
  have h4 := cexp_eval hT hr hp hpr hq hqr S
  rw [h1, h2, h3]
  calc (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((Real.log T)⁻¹ ^ 2 * ((-1) ^ S.card * (-1) ^ r * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i)))
      = (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((-1) ^ S.card * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          ((-1 : ℝ) ^ r * cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) * (Real.log T)⁻¹ ^ 2)) := by ring
    _ = _ := by rw [h4, pow_add]; ring

theorem Gr_append {P : Polynomial ℝ} {θ : ℝ} {d : ℕ} (K : (Fin d → ℝ) → ℝ) {r : ℕ} {T : ℝ} (hT : 1 < T)
    (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    Gr P θ K r (fun i => un T (Fin.append p q i)) =
      K (fun i => un T (p i)) * Hr P θ r (fun i => un T (p i)) (∑ j, un T (q j)) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  rw [Finset.prod_eq_one (fun j _ => by rw [ind, if_pos (un_nonneg hT (hqr j).one_lt.le)]), mul_one]

theorem weight_append {d r : ℕ} (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    ∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i)) = (∏ i, lam (p i)) * ∏ j, c2 (q j) := by
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.append_left, dl, if_neg (by simp), add_zero]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.append_right, dl, if_pos (by simp), lam_add_eps (hqr j).two_le]

theorem inner_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R : ℝ} (hθR : θ ≤ R) {T : ℝ} (hT : 1 < T)
    {p : Fin d → ℕ} (hpd : p ∈ distinctPrimeTuples d (T ^ R)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ∑ k ∈ Finset.Icc 1 ⌊T ^ R⌋₊, (Real.log T)⁻¹ ^ 2 * (molCoef P θ T k * ckn T k (∏ i, p i)) =
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
      ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P θ K r (fun i => un T (Fin.append p q i))) := by
  classical
  have hp : Function.Injective p := (mem_dpt.mp hpd).2
  have hpr : ∀ i, (p i).Prime := fun i => ((mem_dpt.mp hpd).1 i).2
  set N := ⌊T ^ R⌋₊ with hN
  set f : ℕ → ℝ := fun k => (Real.log T)⁻¹ ^ 2 * (molCoef P θ T k * ckn T k (∏ i, p i)) with hfdef
  have hfmol : ∀ k, f k ≠ 0 → molCoef P θ T k ≠ 0 := fun k hk h => hk (by simp [hfdef, h])
  have hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k := fun k hk => molCoef_supp hT hθR (hfmol k hk)
  have hfS : ∀ S : Finset (Fin d), ∀ k', Nat.Coprime k' (∏ i, p i) → f ((∏ i ∈ S, p i) * k') ≠ 0 →
      k' ≤ N ∧ Squarefree k' ∧ k'.primeFactors.card < 3 := by
    intro S k' hk' hne
    obtain ⟨h1, h2, h3⟩ := hf _ hne
    have hg : 0 < ∏ i ∈ S, p i := Finset.prod_pos fun i _ => (hpr i).pos
    have hc : ckn T ((∏ i ∈ S, p i) * k') (∏ i, p i) ≠ 0 := fun h => hne (by simp [hfdef, h])
    rw [← Finset.prod_mul_prod_compl S p,
      ckn_mul T hg (hk'.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ)))]
      at hc
    exact ⟨(Nat.le_mul_of_pos_left k' hg).trans h2, h3.squarefree_of_dvd (Dvd.intro_left _ rfl),
      (cexp_support hc).2⟩
  have key : ∀ r ∈ Finset.range 3, ∀ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
      ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * f ((∏ i ∈ S, p i) * ∏ j, q j) =
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P θ K r (fun i => un T (Fin.append p q i))) := by
    intro r hr q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqi : Function.Injective q := (mem_dpt.mp hq1).2
    have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq1).1 j).2
    have hr3 : r < 3 := Finset.mem_range.mp hr
    simp only [hfdef]
    rw [Finset.sum_congr rfl fun S _ => term_eval hP hθ hKs hT hr3 hp hpr hqi hqr hq2 S,
      ← Finset.mul_sum, Gr_append K hT p hqr, weight_append p hqr]
    simp only [← Finset.mul_sum, Hr]
    ring
  calc kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, f k
      = kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ S : Finset (Fin d),
          ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
            ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        rw [sum_gcd_split p hp hpr N f hf]
        congr 1
        exact Finset.sum_congr rfl fun S _ =>
          sum_coprime_split hpr N (T ^ R) le_rfl (fun k' => f ((∏ i ∈ S, p i) * k')) (hfS S)
    _ = ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
          ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
            ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1
        exact Finset.sum_congr rfl fun q hq => key r hr q hq

theorem kernCoef_supp {d : ℕ} {K : (Fin d → ℝ) → ℝ} {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : kernCoef d K T n ≠ 0) :
    (1 ≤ n ∧ n ≤ ⌊T ^ R⌋₊) ∧ Squarefree n ∧ n.primeFactors.card = d := by
  unfold kernCoef at hn
  split_ifs at hn with hc
  · refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hc.1.ne_zero, ?_⟩, hc⟩
    have hK := right_ne_zero_of_mul hn
    have hpf : ∀ ℓ ∈ n.primeFactors, (ℓ : ℝ) ≤ T ^ R₀ := by
      intro ℓ hℓ
      have hmem : ℓ ∈ n.primeFactors.sort (· ≤ ·) := (Finset.mem_sort _).mpr hℓ
      obtain ⟨i, hi, hiℓ⟩ := List.getElem_of_mem hmem
      have hlen : (n.primeFactors.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hc.2]
      have hid : i < d := hlen ▸ hi
      have h1 := hR₀ _ hK ⟨i, hid⟩
      simp only [List.getD_eq_getElem _ _ hi, hiℓ] at h1
      have hℓ1 : 1 ≤ ℓ := (Nat.prime_of_mem_primeFactors hℓ).one_lt.le
      have hL : 0 < Real.log T := Real.log_pos hT
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have h2 : Real.log ℓ ≤ Real.log T * R₀ := by rw [un, div_le_iff₀ hL] at h1; linarith
      calc (ℓ : ℝ) = Real.exp (Real.log ℓ) := (Real.exp_log hℓ0).symm
        _ ≤ Real.exp (Real.log T * R₀) := Real.exp_le_exp.mpr h2
        _ = T ^ R₀ := (Real.rpow_def_of_pos (by linarith) R₀).symm
    apply Nat.le_floor
    have hT0 : 0 ≤ T ^ R₀ := Real.rpow_nonneg (by linarith) R₀
    calc (n : ℝ) = ∏ ℓ ∈ n.primeFactors, (ℓ : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hc.1]
      _ ≤ ∏ _ℓ ∈ n.primeFactors, T ^ R₀ :=
          Finset.prod_le_prod (fun ℓ _ => Nat.cast_nonneg ℓ) hpf
      _ = T ^ ((d : ℝ) * R₀) := by
          rw [Finset.prod_const, hc.2, mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ T ^ R := Real.rpow_le_rpow_of_exponent_le hT.le hdR
  · exact absurd rfl hn

theorem MM_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hθR : θ ≤ R) (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) :
    MM T (molCoef P θ T) (kernCoef d K T) =
      (d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
          (∏ i, (lam (w i) + dl d i (w i))) * Gr P θ K r (fun i => un T (w i))) := by
  classical
  set N := ⌊T ^ R⌋₊ with hN
  set x := molCoef P θ T
  set a := kernCoef d K T
  have hxs : ∀ k, x k ≠ 0 → k ∈ Finset.Icc 1 N := fun k hk => by
    obtain ⟨h1, h2, -⟩ := molCoef_supp hT hθR hk
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have has : ∀ n, a n ≠ 0 → (1 ≤ n ∧ n ≤ N) ∧ Squarefree n ∧ n.primeFactors.card = d :=
    fun n hn => kernCoef_supp hR₀ hdR hT hn

  have h1 : MM T x a = ∑ n ∈ Finset.Icc 1 N, a n / n *
      ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) := by
    have hin : ∀ k, ∑' n : ℕ, x k * a n / n * ckn T k n =
        ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      intro k
      refine tsum_eq_sum fun n hn => ?_
      have : a n = 0 := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr (has n h).1)
      simp [this]
    have hout : ∑' k : ℕ, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n =
        ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      refine tsum_eq_sum fun k hk => ?_
      have : x k = 0 := by
        by_contra h
        exact hk (hxs k h)
      simp [this]
    rw [MM]
    simp_rw [hin]
    rw [hout]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

  set Φ : ℕ → ℝ := fun n => a n / n * ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) with hΦ
  have hΦa : ∀ n, Φ n ≠ 0 → a n ≠ 0 := fun n hn h => hn (by simp [hΦ, h])
  have h2 : ∑ n ∈ Finset.Icc 1 N, Φ n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors.card = d), Φ n :=
    (Finset.sum_filter_of_ne fun n _ hn => (has n (hΦa n hn)).2).symm
  have h3 := sum_dpt_prod d N (T ^ R) le_rfl Φ (fun p _ hne => (has _ (hΦa _ hne)).1.2)
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : MM T x a = (d.factorial : ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples d (T ^ R), Φ (∏ i, p i) := by
    rw [h1, h3, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact h2
  rw [h4]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => inner_eq hP hθ hKs hθR hT hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_dpt_append d r (T ^ R)]
  simp only [Finset.mul_sum]

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Ident

section Src_Distinct67_WPD_MM_Reg

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67

theorem Pc_continuous (P : Polynomial ℝ) (θ : ℝ) : Continuous (Pc P θ) := by
  unfold Pc; fun_prop

theorem Pc_bdd (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) : ∃ M, 0 ≤ M ∧ ∀ t, |Pc P θ t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.continuous P).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  have h1 : 0 ≤ min (max t 0) θ := le_min (le_max_right _ _) hθ.le
  have h2 : min (max t 0) θ ≤ θ := min_le_right _ _
  have hx : 1 - min (max t 0) θ / θ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hθ]; exact h2
    · have := div_nonneg h1 hθ.le; linarith
  have := hM _ hx
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem Pc_eq_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : θ ≤ t) :
    Pc P θ t = 0 := by
  rw [Pc, max_eq_left (hθ.le.trans ht), min_eq_right ht, div_self hθ.ne', sub_self, hP]

theorem ind_measurable : Measurable ind :=
  Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) measurable_const measurable_const

theorem ind_nonneg (t : ℝ) : 0 ≤ ind t := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (t : ℝ) : ind t ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ind t = 1 := if_pos ht

theorem ind_of_neg {t : ℝ} (ht : t < 0) : ind t = 0 := if_neg (not_le.mpr ht)

theorem ind_continuousAt {t : ℝ} (ht : t ≠ 0) : ContinuousAt ind t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have : ind =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact ind_of_neg hx
    exact continuousAt_const.congr this.symm
  · have : ind =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact ind_of_nonneg (le_of_lt hx)
    exact continuousAt_const.congr this.symm

theorem psi_continuous (r : ℕ) {d : ℕ} (S : Finset (Fin d)) :
    Continuous (fun y : (Fin d → ℝ) × ℝ => psi r S y.1 y.2) := by
  rcases r with _ | _ | r
  · simp only [psi]; fun_prop
  · simp only [psi]; fun_prop
  · simp only [psi]; fun_prop

theorem Hr_continuous (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} :
    Continuous (fun y : (Fin d → ℝ) × ℝ => Hr P θ r y.1 y.2) := by
  unfold Hr
  refine continuous_finsetSum _ fun S _ => continuous_const.mul
    (((Pc_continuous P θ).comp ?_).mul (psi_continuous r S))
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).add continuous_snd

theorem Hr_eq_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (r : ℕ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs : θ ≤ s) : Hr P θ r u s = 0 := by
  unfold Hr
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Pc_eq_zero hP hθ (by linarith), zero_mul, mul_zero]

theorem ae_castAdd_of_ae {d r : ℕ} {p : (Fin d → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin d → ℝ)), p v) :
    ∀ᵐ w ∂(volume : Measure (Fin (d + r) → ℝ)), p (fun i => w (Fin.castAdd r i)) := by
  let L : (Fin (d + r) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd r)
  have hsurj : Function.Surjective L :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castAdd_injective d r)
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin (d + r) → ℝ)) (volume : Measure (Fin d → ℝ)) hsurj
  have hq : Measure.QuasiMeasurePreserving L (volume : Measure (Fin (d + r) → ℝ))
      (volume : Measure (Fin d → ℝ)) :=
    ⟨L.continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp

theorem ae_coord_ne_zero {e : ℕ} (k : Fin e) : ∀ᵐ x ∂(volume : Measure (Fin e → ℝ)), x k ≠ 0 := by
  rw [ae_iff]
  have h := Measure.pi_eval_preimage_null (fun _ : Fin e => (volume : Measure ℝ)) (i := k) (s := {0})
    Real.volume_singleton
  have hs : {a : Fin e → ℝ | ¬a k ≠ 0} = Function.eval k ⁻¹' {0} := by
    ext x; simp
  rw [hs]
  exact h

theorem fnRegular_of_mul {e : ℕ} {A B : (Fin e → ℝ) → ℝ} (hAm : Measurable A) {CA : ℝ} (hA : ∀ x, |A x| ≤ CA)
    (hAc : ∀ᵐ x ∂(volume : Measure (Fin e → ℝ)), ContinuousAt A x) (hB : Continuous B) {R : ℝ}
    (hsupp : ∀ x, A x * B x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) : FnRegular (fun x => A x * B x) where
  meas := hAm.mul hB.measurable
  bdd := by
    obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : Fin e → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
      hB.continuousOn
    have hCA : 0 ≤ CA := (abs_nonneg _).trans (hA 0)
    refine ⟨CA * max MB 0, fun x => ?_⟩
    by_cases h : A x * B x = 0
    · rw [h, abs_zero]; exact mul_nonneg hCA (le_max_right _ _)
    · have hx : x ∈ Set.Icc (0 : Fin e → ℝ) (fun _ => R) :=
        ⟨fun i => (hsupp x h i).1, fun i => (hsupp x h i).2⟩
      rw [abs_mul]
      have := hMB x hx
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul (hA x) (this.trans (le_max_left _ _)) (abs_nonneg _) hCA
  supp := ⟨R, hsupp⟩
  ae_cont := hAc.mono fun _ hx => hx.mul hB.continuousAt

theorem Gr_supp {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀) (r : ℕ)
    (x : Fin (d + r) → ℝ) (hx : Gr P θ K r x ≠ 0) : ∀ i, 0 ≤ x i ∧ x i ≤ max R₀ θ := by
  unfold Gr at hx
  have hK : K (fun i => x (Fin.castAdd r i)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hI : ∏ j : Fin r, ind (x (Fin.natAdd d j)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hH : Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j)) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hu := hR₀ _ hK
  have hv : ∀ j, 0 ≤ x (Fin.natAdd d j) := by
    intro j
    by_contra h
    exact hI (Finset.prod_eq_zero (Finset.mem_univ j) (ind_of_neg (not_le.mp h)))
  have hs : ∑ j : Fin r, x (Fin.natAdd d j) < θ := by
    by_contra h
    exact hH (Hr_eq_zero hP hθ r (fun i => (hu i).1) (not_lt.mp h))
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨(hu i).1, (hu i).2.trans (le_max_left _ _)⟩
  | right j =>
    refine ⟨hv j, ?_⟩
    have := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j)
    exact (this.trans hs.le).trans (le_max_right _ _)

theorem Gr_regular {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) : FnRegular (Gr P θ K r) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hproj : Continuous (fun x : Fin (d + r) → ℝ => fun i => x (Fin.castAdd r i)) :=
    continuous_pi fun i => continuous_apply _
  have hAm : Measurable (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) :=
    (hK.meas.comp hproj.measurable).mul
      (Finset.measurable_prod _ fun j _ => ind_measurable.comp (measurable_pi_apply _))
  have hA : ∀ x : Fin (d + r) → ℝ,
      |K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))| ≤ CK := by
    intro x
    rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ j : Fin r, |ind (x (Fin.natAdd d j))| ≤ 1 :=
      Finset.prod_le_one (fun j _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    calc |K (fun i => x (Fin.castAdd r i))| * ∏ j : Fin r, |ind (x (Fin.natAdd d j))|
        ≤ CK * 1 := mul_le_mul (hCK _) h1 (Finset.prod_nonneg fun j _ => abs_nonneg _)
          ((abs_nonneg _).trans (hCK 0))
      _ = CK := mul_one _
  have hAc : ∀ᵐ x ∂(volume : Measure (Fin (d + r) → ℝ)), ContinuousAt (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) x := by
    filter_upwards [ae_castAdd_of_ae (r := r) hK.ae_cont,
      ae_all_iff.mpr (fun j : Fin r => ae_coord_ne_zero (Fin.natAdd d j))] with x hx1 hx2
    refine (hx1.comp hproj.continuousAt).mul ?_
    exact tendsto_finsetProd (f := fun j (y : Fin (d + r) → ℝ) => ind (y (Fin.natAdd d j)))
      (a := fun j => ind (x (Fin.natAdd d j))) Finset.univ fun j _ =>
      ContinuousAt.comp (f := fun y : Fin (d + r) → ℝ => y (Fin.natAdd d j)) (g := ind)
        (ind_continuousAt (hx2 j)) (continuous_apply _).continuousAt
  have hB : Continuous (fun x : Fin (d + r) → ℝ =>
      Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j))) :=
    (Hr_continuous P θ r).comp (f := fun x : Fin (d + r) → ℝ =>
      ((fun i => x (Fin.castAdd r i)), ∑ j : Fin r, x (Fin.natAdd d j)))
      (hproj.prodMk (continuous_finsetSum _ fun j _ => continuous_apply _))
  have hGr : Gr P θ K r = fun x => (K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) *
      Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j)) := rfl
  have hs := Gr_supp hP hθ hR₀ r
  rw [hGr] at hs ⊢
  exact fnRegular_of_mul hAm hA hAc hB hs

theorem integrable_of_fnRegular {e : ℕ} {F : (Fin e → ℝ) → ℝ} (hF : FnRegular F) : Integrable F := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  set B : Set (Fin e → ℝ) := Set.Icc 0 (fun _ => R)
  have hgi : Integrable (B.indicator fun _ => C) :=
    (integrableOn_const (μ := volume) (s := B) (C := C) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi hF.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact hC x
  · have h0 : F x = 0 := by
      by_contra h
      exact hx ⟨fun i => (hR x h i).1, fun i => (hR x h i).2⟩
    rw [Set.indicator_of_notMem hx, h0, norm_zero]

theorem setIntegral_Ici_of_fnRegular {e : ℕ} {F : (Fin e → ℝ) → ℝ} (hF : FnRegular F) :
    ∫ x in Set.Ici (0 : Fin e → ℝ), F x = ∫ x, F x := by
  obtain ⟨R, hR⟩ := hF.supp
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra h
  exact hx (Set.mem_Ici.mpr fun i => (hR x h i).1)

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Reg

section Src_Distinct67_WPD_MM_Err

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

theorem abs_sum_dpt_le (e : ℕ) (Y : ℝ) (ω : Fin e → ℕ → ℝ) (H : (Fin e → ℕ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ w, |H w| ≤ C) :
    |∑ w ∈ distinctPrimeTuples e Y, (∏ i, ω i (w i)) * H w| ≤
      C * ∏ i, ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, |ω i q| := by
  classical
  calc |∑ w ∈ distinctPrimeTuples e Y, (∏ i, ω i (w i)) * H w|
      ≤ ∑ w ∈ distinctPrimeTuples e Y, |(∏ i, ω i (w i)) * H w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ distinctPrimeTuples e Y, C * ∏ i, |ω i (w i)| := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, Finset.abs_prod, mul_comm]
        exact mul_le_mul_of_nonneg_right (hH w) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ ≤ ∑ w ∈ Fintype.piFinset (fun _ : Fin e => (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime),
          C * ∏ i, |ω i (w i)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (by unfold distinctPrimeTuples; exact Finset.filter_subset _ _)
          (fun w _ _ => mul_nonneg hC (Finset.prod_nonneg fun i _ => abs_nonneg _))
    _ = C * ∏ i, ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, |ω i q| := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]

theorem lam_nonneg (q : ℕ) : 0 ≤ lam q := div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)

theorem sum_lam_le {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) :
    ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |lam q| ≤ R * Real.log T + (Real.log 4 + 4) := by
  set N := ⌊T ^ R⌋₊
  have hTR : 1 ≤ T ^ R := Real.one_le_rpow hT.le hR
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hTR)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN1)
  rw [Nat.floor_natCast] at hM
  have h1 : ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |lam q| ≤
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n / n := by
    calc ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |lam q|
        = ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt q / q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [abs_of_nonneg (lam_nonneg q), lam,
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun n _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
  have h2 : Real.log N ≤ R * Real.log T := by
    calc Real.log N ≤ Real.log (T ^ R) := Real.log_le_log hN0 (Nat.floor_le (by linarith))
      _ = R * Real.log T := Real.log_rpow (by linarith) R
  have h3 := (abs_le.mp hM).2
  linarith

def E0 : ℝ := 4 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹

theorem eps_le {q : ℕ} (hq : 2 ≤ q) : |eps q| ≤ 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hs : (q : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt q := (Real.sqrt_eq_rpow q).symm
  have hlog : Real.log q ≤ 2 * Real.sqrt q := by
    have := Real.log_le_rpow_div hq0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hs] at this
    linarith
  have h32 : (q : ℝ) ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one, hs]
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hspos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq0 (by linarith)
  rw [eps, abs_of_nonneg (div_nonneg hlog0 hden.le), h32, div_le_iff₀ hden]
  have key : 2 * Real.sqrt q ≤ 4 * ((q : ℝ) * Real.sqrt q)⁻¹ * ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [show 4 * ((q : ℝ) * Real.sqrt q)⁻¹ * ((q : ℝ) * ((q : ℝ) - 1)) = 4 * ((q : ℝ) - 1) / Real.sqrt q by
      field_simp]
    rw [le_div_iff₀ hspos]
    nlinarith [hsq]
  exact hlog.trans key

theorem sum_eps_le (N : ℕ) : ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |eps q| ≤ E0 := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num)
  calc ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |eps q|
      ≤ ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Finset.sum_le_sum fun q hq => eps_le (Finset.mem_filter.mp hq).2.two_le
    _ = 4 * ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ E0 := by
        unfold E0
        refine mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun n _ => ?_) (by norm_num)
        exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem prod_add_sub_prod {e : ℕ} (a b : Fin e → ℝ) :
    (∏ i, (a i + b i)) - ∏ i, a i =
      ∑ t ∈ (Finset.univ.powerset).erase ∅, ∏ i, (if i ∈ t then b i else a i) := by
  classical
  have h1 : ∏ i, (a i + b i) = ∏ i, (b i + a i) := by simp_rw [add_comm]
  rw [h1, Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

theorem err_tendsto (e : ℕ) (δ : Fin e → ℕ → ℝ) {E : ℝ}
    (hδ : ∀ i N, ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |δ i q| ≤ E)
    (G : (Fin e → ℝ) → ℝ) {C : ℝ} (hG : ∀ x, |G x| ≤ C) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ e * ∑ w ∈ distinctPrimeTuples e (T ^ R),
      ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i))) atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [show (fun T : ℝ => (Real.log T)⁻¹ ^ (0:ℕ) *
        ∑ w ∈ distinctPrimeTuples 0 (T ^ R),
          ((∏ i : Fin 0, (lam (w i) + δ i (w i))) - ∏ i : Fin 0, lam (w i)) * G (fun i => un T (w i)))
        = fun _ => 0 by
      funext T; simp [distinctPrimeTuples]]
    exact tendsto_const_nhds
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0)
  have hE : 0 ≤ E := (Finset.sum_nonneg fun q _ => abs_nonneg _).trans (hδ ⟨0, he⟩ 0)
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hc0pos : 0 ≤ c0 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith

  have hbound : ∀ T : ℝ, 1 < T →
      ‖(Real.log T)⁻¹ ^ e * ∑ w ∈ distinctPrimeTuples e (T ^ R),
        ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i))‖ ≤
      2 ^ e * (C * E) * ((Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1)) := by
    intro T hT
    have hL : 0 < Real.log T := Real.log_pos hT
    set B : ℝ := R * Real.log T + c0 with hB
    have hB0 : 0 ≤ B := add_nonneg (mul_nonneg hR hL.le) hc0pos
    set M : ℝ := E + 1 + B with hM
    have hEM : E ≤ M := by linarith
    have hBM : B ≤ M := by linarith

    have hexp : ∑ w ∈ distinctPrimeTuples e (T ^ R),
        ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i)) =
        ∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [prod_add_sub_prod (fun i => lam (w i)) (fun i => δ i (w i)), Finset.sum_mul]
    have hterm : ∀ t ∈ (Finset.univ.powerset).erase ∅,
        |∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))| ≤
        C * (E * M ^ (e - 1)) := by
      intro t ht
      have ht0 : t ≠ ∅ := Finset.ne_of_mem_erase ht
      obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
      have h1 := abs_sum_dpt_le e (T ^ R) (fun i q => if i ∈ t then δ i q else lam q)
        (fun w => G (fun i => un T (w i))) hC (fun w => hG _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      set a : Fin e → ℝ := fun i => ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
        |if i ∈ t then δ i q else lam q| with ha
      have ha0 : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg fun q _ => abs_nonneg _
      have haM : ∀ i, a i ≤ M := by
        intro i
        by_cases hi : i ∈ t
        · simp only [ha, hi, if_true]; exact (hδ i _).trans hEM
        · simp only [ha, hi, if_false]; exact (sum_lam_le hT hR).trans hBM
      have ha1 : a i₁ ≤ E := by simp only [ha, hi₁, if_true]; exact hδ i₁ _
      show ∏ i, a i ≤ E * M ^ (e - 1)
      rw [Fintype.prod_eq_mul_prod_compl i₁]
      have hcard : ({i₁}ᶜ : Finset (Fin e)).card = e - 1 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      have h2 : ∏ i ∈ ({i₁}ᶜ : Finset (Fin e)), a i ≤ M ^ (e - 1) := by
        calc ∏ i ∈ ({i₁}ᶜ : Finset (Fin e)), a i ≤ ∏ _i ∈ ({i₁}ᶜ : Finset (Fin e)), M :=
              Finset.prod_le_prod (fun i _ => ha0 i) fun i _ => haM i
          _ = M ^ (e - 1) := by rw [Finset.prod_const, hcard]
      exact mul_le_mul ha1 h2 (Finset.prod_nonneg fun i _ => ha0 i) hE
    have hsum : |∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))| ≤
        2 ^ e * (C * (E * M ^ (e - 1))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hc : (((Finset.univ : Finset (Fin e)).powerset.erase ∅).card : ℝ) ≤ 2 ^ e := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin e)).powerset) (a := ∅)
        rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hC (mul_nonneg hE (pow_nonneg (by linarith) _)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _), hexp]
    have hLM : (Real.log T)⁻¹ ^ e * M ^ (e - 1) =
        (Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1) := by
      have he' : e = (e - 1) + 1 := by omega
      rw [show (Real.log T)⁻¹ * (E + 1 + c0) + R = (Real.log T)⁻¹ * M by
        rw [hM, hB]; field_simp; ring]
      conv_lhs => rw [he', pow_succ]
      rw [mul_pow, Nat.add_sub_cancel]
      ring
    calc (Real.log T)⁻¹ ^ e * |∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))|
        ≤ (Real.log T)⁻¹ ^ e * (2 ^ e * (C * (E * M ^ (e - 1)))) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg (inv_nonneg.mpr hL.le) _)
      _ = 2 ^ e * (C * E) * ((Real.log T)⁻¹ ^ e * M ^ (e - 1)) := by ring
      _ = _ := by rw [hLM]

  have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun T : ℝ =>
      2 ^ e * (C * E) * ((Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ => (Real.log T)⁻¹ * (E + 1 + c0) + R) atTop (nhds (0 * (E + 1 + c0) + R)) :=
      (hinv.mul_const _).add_const R
    have h2 := (hinv.mul (h1.pow (e - 1))).const_mul (2 ^ e * (C * E))
    simpa using h2
  exact squeeze_zero_norm' ((eventually_gt_atTop 1).mono hbound) hlim

theorem sum_dl_le (d : ℕ) {e : ℕ} (i : Fin e) (N : ℕ) :
    ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |dl d i q| ≤ E0 := by
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (sum_eps_le N)
  unfold dl
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem part_tendsto {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀)
    (hθR : θ ≤ R) (hR₀R : R₀ ≤ R) (r : ℕ) :
    Tendsto (fun T => (Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
        (∏ i, (lam (w i) + dl d i (w i))) * Gr P θ K r (fun i => un T (w i))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x)) := by
  have hG := Gr_regular hP hθ hK r
  have hM := mertens_all (d + r) (Gr P θ K r) hG R
    (fun x hx i => (Gr_supp hP hθ hR₀ r x hx i).2.trans (max_le hR₀R hθR))
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto (d + r) (fun i q => dl d i q) (fun i N => sum_dl_le d i N) (Gr P θ K r) hC
    (R := R) (by linarith)
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [lam]
  ring

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Err

section Src_Distinct67_WPD_MM_Integral

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67

def eA (d r : ℕ) : (Fin d → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (d + r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv)

theorem eA_apply (d r : ℕ) (x : (Fin d → ℝ) × (Fin r → ℝ)) : eA d r x = Fin.append x.1 x.2 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  | right j =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem eA_mp (d r : ℕ) : MeasurePreserving (eA d r) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin r => ℝ))

theorem integral_append {d r : ℕ} {F : (Fin (d + r) → ℝ) → ℝ} (hF : Integrable F) :
    Integrable (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, F (Fin.append u v)) ∧
      ∫ w, F w = ∫ u : Fin d → ℝ, ∫ v : Fin r → ℝ, F (Fin.append u v) := by
  have hmp := eA_mp d r
  have hFe : Integrable (F ∘ eA d r) ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin r → ℝ))) :=
    (hmp.integrable_comp_emb (eA d r).measurableEmbedding).mpr hF
  have hcomp : (F ∘ eA d r) = fun x => F (Fin.append x.1 x.2) := by
    funext x; simp only [Function.comp_apply, eA_apply]
  rw [hcomp] at hFe
  refine ⟨hFe.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' F]
  simp_rw [eA_apply]
  exact integral_prod (fun x : (Fin d → ℝ) × (Fin r → ℝ) => F (Fin.append x.1 x.2)) hFe

theorem integral_fin0 (H : (Fin 0 → ℝ) → ℝ) : ∫ v : Fin 0 → ℝ, H v = H 0 := by
  rw [MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

theorem integral_fin1 (H : (Fin 1 → ℝ) → ℝ) : ∫ v : Fin 1 → ℝ, H v = ∫ t : ℝ, H (fun _ => t) := by
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' H
  refine h.symm.trans ?_
  congr 1

theorem integral_fin2 (H : (Fin 2 → ℝ) → ℝ) :
    ∫ v : Fin 2 → ℝ, H v = ∫ z : ℝ × ℝ, H (Fin.cons z.1 (Fin.cons z.2 finZeroElim)) := by
  have h := ((volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _).integral_comp' H
  rw [← h, MeasurableEquiv.piFinTwo_symm_apply]

theorem ind_mul_eq_indicator {f : ℝ → ℝ} {θ : ℝ} (hf : ∀ t, θ < t → f t = 0) :
    (fun t => ind t * f t) = (Set.Icc 0 θ).indicator f := by
  funext t
  by_cases h0 : 0 ≤ t
  · by_cases h1 : t ≤ θ
    · rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 θ from ⟨h0, h1⟩), ind_of_nonneg h0, one_mul]
    · rw [Set.indicator_of_notMem (fun h => h1 h.2), hf t (not_le.mp h1), mul_zero]
  · rw [Set.indicator_of_notMem (fun h => h0 h.1), ind_of_neg (not_le.mp h0), zero_mul]

theorem integral_ind_mul {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hf : ∀ t, θ < t → f t = 0) :
    ∫ t, ind t * f t = ∫ t in (0 : ℝ)..θ, f t := by
  rw [ind_mul_eq_indicator hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hθ]

theorem integrable_ind_mul {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ} (hf0 : ∀ t, θ < t → f t = 0) :
    Integrable (fun t => ind t * f t) := by
  rw [ind_mul_eq_indicator hf0]
  exact (hf.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem integrable_ind2 {g : ℝ → ℝ} (hg : Continuous g) {θ M : ℝ} (hg0 : ∀ t, θ ≤ t → g t = 0)
    (hM : ∀ t, |g t| ≤ M) : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) := by
  set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (θ, θ) with hB
  have hgi : Integrable (B.indicator fun _ => M) :=
    (integrableOn_const (μ := volume) (s := B) (C := M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hmeas : Measurable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) :=
    ((ind_measurable.comp measurable_fst).mul (ind_measurable.comp measurable_snd)).mul
      (hg.measurable.comp (measurable_fst.add measurable_snd))
  refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hmem : z ∈ B ↔ (0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (z.1 ≤ θ ∧ z.2 ≤ θ) := by
    simp only [hB, Set.mem_Icc, Prod.le_def]
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
    have h1 := ind_le_one z.1
    have h2 := ind_le_one z.2
    have h3 := hM (z.1 + z.2)
    have h4 := ind_nonneg z.1
    have h5 := ind_nonneg z.2
    calc ind z.1 * ind z.2 * |g (z.1 + z.2)| ≤ 1 * 1 * |g (z.1 + z.2)| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul h1 h2 h5 zero_le_one
      _ ≤ M := by rw [one_mul, one_mul]; exact h3
  · rw [Set.indicator_of_notMem hz]
    have h0 : ind z.1 * ind z.2 * g (z.1 + z.2) = 0 := by
      by_cases h1 : 0 ≤ z.1
      · by_cases h2 : 0 ≤ z.2
        · have h3 : θ ≤ z.1 + z.2 := by
            by_contra h
            replace h := not_le.mp h
            exact hz ((hmem).mpr ⟨⟨h1, h2⟩, by linarith, by linarith⟩)
          rw [hg0 _ h3, mul_zero]
        · rw [ind_of_neg (not_le.mp h2), mul_zero, zero_mul]
      · rw [ind_of_neg (not_le.mp h1), zero_mul, zero_mul]
    rw [h0, abs_zero]

theorem Pc_shift_continuous (P : Polynomial ℝ) (θ s : ℝ) : Continuous (fun t => Pc P θ (s + t)) :=
  (Pc_continuous P θ).comp (continuous_const.add continuous_id)

theorem integral_Pc_shift {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..θ, Pc P θ (s + t) = ∫ t in Set.Ioi s, Ptilde P θ t := by
  rw [intervalIntegral.integral_comp_add_left (fun t => Pc P θ t) s, add_zero]
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc s (s + θ)) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_]
  · rw [← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact Pc_eq hP hθ (hs.trans ht.1)
  · rintro t ⟨ht1, ht2⟩
    simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht1 ht2
    have := ht2 ht1
    simp only [Ptilde]
    rw [if_neg (fun h => by linarith [h.2])]

theorem integral_term1 {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s)
    (ub : ℝ) :
    ∫ t, ind t * (Pc P θ (s + t) * (1 - ub - t / 2)) =
      (1 - ub) * (∫ t in (0 : ℝ)..θ, Pc P θ (s + t)) - 1 / 2 * ∫ t in (0 : ℝ)..θ, t * Pc P θ (s + t) := by
  rw [integral_ind_mul hθ.le (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), zero_mul])]
  have hc := Pc_shift_continuous P θ s
  have e : (fun t => Pc P θ (s + t) * (1 - ub - t / 2)) =
      fun t => (1 - ub) * Pc P θ (s + t) - 1 / 2 * (t * Pc P θ (s + t)) := by
    funext t; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact Continuous.intervalIntegrable (μ := volume) (u := fun t => (1 - ub) * Pc P θ (s + t))
      (continuous_const.mul hc) 0 θ
  · exact Continuous.intervalIntegrable (μ := volume) (u := fun t => 1 / 2 * (t * Pc P θ (s + t)))
      (continuous_const.mul (continuous_id.mul hc)) 0 θ

theorem integral_term2 {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (Pc P θ (s + (z.1 + z.2)) * 1) =
      ∫ t in (0 : ℝ)..θ, t * Pc P θ (s + t) := by
  set g : ℝ → ℝ := fun t => Pc P θ (s + t) with hg
  have hgc : Continuous g := Pc_shift_continuous P θ s
  have hg0 : ∀ t, θ ≤ t → g t = 0 := fun t ht => Pc_eq_zero hP hθ (by linarith)
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  have hint : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) :=
    integrable_ind2 hgc hg0 (fun t => hM _)
  have e0 : (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (Pc P θ (s + (z.1 + z.2)) * 1)) =
      fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2) := by
    funext z; rw [mul_one]
  rw [e0]
  have hprod := integral_prod (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) hint
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, hprod]
  set Ψ : ℝ → ℝ := fun a => ∫ b in (0 : ℝ)..θ, g (a + b) with hΨ
  have hinner : ∀ a : ℝ, ∫ b, ind a * ind b * g (a + b) = ind a * Ψ a := by
    intro a
    have e1 : (fun b => ind a * ind b * g (a + b)) = fun b => ind a * (ind b * g (a + b)) := by
      funext b; ring
    rw [e1, integral_const_mul]
    by_cases ha : 0 ≤ a
    · rw [integral_ind_mul hθ.le (fun b hb => hg0 (a + b) (by linarith))]
    · rw [ind_of_neg (not_le.mp ha), zero_mul, zero_mul]
  simp only [hinner]
  have hΨ0 : ∀ a, θ < a → Ψ a = 0 := by
    intro a ha
    simp only [hΨ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun b hb => ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hθ.le] at hb
    exact hg0 _ (by linarith [hb.1])
  rw [integral_ind_mul hθ.le hΨ0]
  have hΨΦ : Set.EqOn Ψ (fun a => ∫ t in a..θ, g t) (Set.uIcc 0 θ) := by
    intro a ha
    rw [Set.uIcc_of_le hθ.le] at ha
    simp only [hΨ]
    rw [intervalIntegral.integral_comp_add_left g a, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (b := θ) (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)]
    have h0 : ∫ t in θ..a + θ, g t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_), intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith [ha.1])] at ht
      exact hg0 t ht.1
    rw [h0, add_zero]
  rw [intervalIntegral.integral_congr hΨΦ]
  have hderiv : ∀ x ∈ Set.uIcc 0 θ, HasDerivAt (fun a => ∫ t in a..θ, g t) (-g x) x := fun x _ =>
    intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable _ _) (hgc.stronglyMeasurableAtFilter _ _)
      hgc.continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := θ)
    (u := fun a => ∫ t in a..θ, g t) (u' := fun x => -g x) (v := fun x => x) (v' := fun _ => 1) hderiv
    (fun x _ => hasDerivAt_id' x) (hgc.neg.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_same, zero_mul, mul_zero, sub_zero, zero_sub] at hibp
  rw [hibp]
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

def Jr (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∫ v : Fin r → ℝ, (∏ j, ind (v j)) * Hr P θ r u (∑ j, v j)

theorem Jr_zero (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) : Jr P θ 0 u = Hr P θ 0 u 0 := by
  rw [Jr, integral_fin0]
  simp

theorem Jr_one (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P θ 1 u = ∫ t, ind t * Hr P θ 1 u t := by
  rw [Jr, integral_fin1]
  simp

theorem Jr_two (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P θ 2 u = ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * Hr P θ 2 u (z.1 + z.2) := by
  rw [Jr, integral_fin2]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

theorem Jr_one_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 1 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      ∫ t, ind t * (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2)) := by
  rw [Jr_one]
  unfold Hr
  simp only [psi, Finset.mul_sum]
  rw [integral_finsetSum _ (fun S _ => ?_)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  · have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have hc : Continuous (fun t => (-1 : ℝ) ^ S.card *
        (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) :=
      continuous_const.mul ((Pc_shift_continuous P θ _).mul (by fun_prop))
    exact integrable_ind_mul hc (θ := θ) (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith)]; ring)

theorem Jr_two_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 2 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1) := by
  rw [Jr_two]
  unfold Hr
  simp only [psi, Finset.mul_sum]
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  rw [integral_finsetSum _ (fun S _ => ?_)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  · have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have hc : Continuous (fun t => (-1 : ℝ) ^ S.card * (Pc P θ (∑ i ∈ S, u i + t) * 1)) :=
      continuous_const.mul ((Pc_shift_continuous P θ _).mul continuous_const)
    refine integrable_ind2 hc (θ := θ) (M := M) (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith)]; ring)
      (fun t => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one]
    exact hM _

theorem J_identity {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 0 u + Jr P θ 1 u + 1 / 2 * Jr P θ 2 u = Dd P θ d u := by
  rw [Jr_zero, Jr_one_eq hP hθ hu, Jr_two_eq hP hθ hu, Dd, Hr, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  simp only [psi]
  rw [integral_term1 hP hθ hs, integral_term2 hP hθ hs]
  rw [integral_Pc_shift hP hθ hs, add_zero, ← Pc_eq hP hθ hs]
  ring

theorem Gr_append_eq (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (u : Fin d → ℝ)
    (v : Fin r → ℝ) :
    Gr P θ K r (Fin.append u v) = K u * ((∏ j, ind (v j)) * Hr P θ r u (∑ j, v j)) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  ring

theorem integral_Gr {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) :
    Integrable (fun u : Fin d → ℝ => K u * Jr P θ r u) ∧
      ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x = ∫ u : Fin d → ℝ, K u * Jr P θ r u := by
  have hG := Gr_regular hP hθ hK r
  obtain ⟨h1, h2⟩ := integral_append (integrable_of_fnRegular hG)
  have he : (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, Gr P θ K r (Fin.append u v)) =
      fun u => K u * Jr P θ r u := by
    funext u
    simp only [Gr_append_eq]
    rw [integral_const_mul]
    rfl
  rw [he] at h1 h2
  exact ⟨h1, (setIntegral_Ici_of_fnRegular hG).trans h2⟩

theorem integral_identity {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) :
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x =
      ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u := by
  have hI := fun r => integral_Gr hP hθ hK r
  obtain ⟨R₀, hR₀⟩ := hK.supp
  calc ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x
      = ∑ r ∈ Finset.range 3, ∫ u : Fin d → ℝ, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) :=
        Finset.sum_congr rfl fun r _ => by rw [(hI r).2, integral_const_mul]
    _ = ∫ u : Fin d → ℝ, ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) :=
        (integral_finsetSum _ fun r _ => (hI r).1.const_mul _).symm
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
        have hK0 : K u = 0 := by
          by_contra h
          exact hu (Set.mem_Ici.mpr fun i => (hR₀ u h i).1)
        simp [hK0]
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u := by
        refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
        have hu' : ∀ i, 0 ≤ u i := fun i => Set.mem_Ici.mp hu i
        rw [← J_identity hP hθ hu']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
        ring

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Integral

section Src_Distinct67_WPD_MM_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

theorem mm_mertens (P : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (molCoef P θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u)) := by
  obtain ⟨R₀', hR₀'⟩ := hK.supp
  set R₀ : ℝ := max R₀' 0 with hR₀def
  have hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀ := fun u hu i =>
    ⟨(hR₀' u hu i).1, (hR₀' u hu i).2.trans (le_max_left _ _)⟩
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  set R : ℝ := ((d : ℝ) + 1) * max R₀ θ with hRdef
  have hm0 : 0 ≤ max R₀ θ := hR₀0.trans (le_max_left _ _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hle : max R₀ θ ≤ R := by
    rw [hRdef]; nlinarith
  have hθR : θ ≤ R := (le_max_right _ _).trans hle
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hle
  have hdR : (d : ℝ) * R₀ ≤ R := by
    rw [hRdef]
    have : (d : ℝ) * R₀ ≤ (d : ℝ) * max R₀ θ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd0
    nlinarith
  have hlim := ((tendsto_finsetSum (Finset.range 3) fun r _ =>
    (MMAux.part_tendsto hP hθ hK hR₀ hθR hR₀R r).const_mul ((r.factorial : ℝ)⁻¹)).const_mul
      ((d.factorial : ℝ)⁻¹))
  rw [← MMAux.integral_identity hP hθ hK]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact (MMAux.MM_eq hP hθ hKs (fun u hu i => (hR₀ u hu i).2) hθR hdR hT).symm

end Distinct67.WPD
end
end Src_Distinct67_WPD_MM_Main

section Src_Distinct67_WPD_Xu_Approx

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace Distinct67.WPD.XuAux

theorem abs_clamp_sub_le (lo hi a b : ℝ) : |max lo (min hi a) - max lo (min hi b)| ≤ |a - b| := by
  have h1 : |min hi a - min hi b| ≤ |a - b| := by
    have := abs_min_sub_min_le_max hi a hi b
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at this
  have h2 : |max lo (min hi a) - max lo (min hi b)| ≤ |min hi a - min hi b| := by
    have := abs_max_sub_max_le_max lo (min hi a) lo (min hi b)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (min hi a - min hi b))] at this
  exact h2.trans h1

def clampC (C x : ℝ) : ℝ := max (-C) (min C x)

theorem abs_clampC_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clampC C x| ≤ C := by
  unfold clampC
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampC_of_abs_le {C x : ℝ} (h : |x| ≤ C) : clampC C x = x := by
  unfold clampC
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_sub_clampC_le {C k : ℝ} (hk : |k| ≤ C) (x : ℝ) : |k - clampC C x| ≤ |k - x| := by
  calc |k - clampC C x| = |clampC C k - clampC C x| := by rw [clampC_of_abs_le hk]
    _ ≤ |k - x| := abs_clamp_sub_le _ _ _ _

theorem continuous_clampC (C : ℝ) : Continuous (clampC C) :=
  continuous_const.max (continuous_const.min continuous_id)

def cutoff (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : ℝ := max 0 (min 1 ((ψ' - ∑ i, u i) / (ψ' - ψ)))

theorem cutoff_nonneg (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : 0 ≤ cutoff ψ ψ' u := le_max_left _ _

theorem cutoff_le_one (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : cutoff ψ ψ' u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem abs_cutoff_le_one (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : |cutoff ψ ψ' u| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg _ _ _)]
  exact cutoff_le_one _ _ _

theorem cutoff_eq_one {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} {u : Fin d → ℝ} (hu : ∑ i, u i ≤ ψ) :
    cutoff ψ ψ' u = 1 := by
  unfold cutoff
  have h : 1 ≤ (ψ' - ∑ i, u i) / (ψ' - ψ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem sum_lt_of_cutoff_ne_zero {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} {u : Fin d → ℝ}
    (hu : cutoff ψ ψ' u ≠ 0) : ∑ i, u i < ψ' := by
  by_contra h
  push Not at h
  apply hu
  unfold cutoff
  have h1 : (ψ' - ∑ i, u i) / (ψ' - ψ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h1)

theorem continuous_cutoff (ψ ψ' : ℝ) (d : ℕ) : Continuous (cutoff ψ ψ' (d := d)) := by
  unfold cutoff
  exact continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).div_const _))

theorem cutoff_perm (ψ ψ' : ℝ) {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    cutoff ψ ψ' (u ∘ σ) = cutoff ψ ψ' u := by
  unfold cutoff
  rw [show ∑ i, (u ∘ σ) i = ∑ i, u i from Equiv.sum_comp σ u]

theorem abs_cutoff_sub_le {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} (x y : Fin d → ℝ) :
    |cutoff ψ ψ' x - cutoff ψ ψ' y| ≤ |∑ i, x i - ∑ i, y i| / (ψ' - ψ) := by
  unfold cutoff
  refine (abs_clamp_sub_le _ _ _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ψ' - ψ)]
  congr 1
  rw [← abs_neg]
  congr 1
  ring

def symmAvg {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)

theorem card_perm_eq (d : ℕ) : ((Finset.univ : Finset (Equiv.Perm (Fin d))).card : ℝ) = d.factorial := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem symmAvg_perm {d : ℕ} (g : (Fin d → ℝ) → ℝ) (τ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    symmAvg g (u ∘ τ) = symmAvg g u := by
  unfold symmAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
  rfl

theorem symmAvg_of_symm {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : FnSymm g) (u : Fin d → ℝ) : symmAvg g u = g u := by
  unfold symmAvg
  simp only [hg _ u, Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  have : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  field_simp

theorem abs_symmAvg_le {d : ℕ} {g : (Fin d → ℝ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) (u : Fin d → ℝ) :
    |symmAvg g u| ≤ C := by
  unfold symmAvg
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [abs_mul, abs_of_pos (inv_pos.mpr hf)]
  have h1 : |∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)| ≤ d.factorial * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (σ : Equiv.Perm (Fin d)) _ => hg (u ∘ σ)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  calc (d.factorial : ℝ)⁻¹ * |∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)| ≤ (d.factorial : ℝ)⁻¹ * (d.factorial * C) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hf.le)
    _ = C := by field_simp

theorem norm_comp_perm_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : ‖x ∘ σ‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (σ i)

theorem symmAvg_lip {d : ℕ} {g : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : Fin d → ℝ) :
    |symmAvg g x - symmAvg g y| ≤ L * ‖x - y‖ := by
  unfold symmAvg
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hf)]
  have h1 : |∑ σ : Equiv.Perm (Fin d), (g (x ∘ σ) - g (y ∘ σ))| ≤ d.factorial * (L * ‖x - y‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => L * ‖x - y‖) fun σ _ => ?_).trans (le_of_eq ?_)
    · exact (hg _ _).trans (mul_le_mul_of_nonneg_left (by
        have : x ∘ σ - y ∘ σ = (x - y) ∘ σ := rfl
        rw [this]; exact norm_comp_perm_le σ _) hL)
    · rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  calc (d.factorial : ℝ)⁻¹ * |∑ σ : Equiv.Perm (Fin d), (g (x ∘ σ) - g (y ∘ σ))|
      ≤ (d.factorial : ℝ)⁻¹ * (d.factorial * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hf.le)
    _ = L * ‖x - y‖ := by field_simp

theorem continuous_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Continuous fun u : Fin d → ℝ => u ∘ σ :=
  continuous_pi fun i => continuous_apply (σ i)

theorem continuous_symmAvg {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) : Continuous (symmAvg g) := by
  unfold symmAvg
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ => hg.comp (continuous_comp_perm σ))

theorem piCongrLeft_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm) u = u ∘ σ := by
  funext b
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin d => ℝ) σ.symm u (σ b)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem integral_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (h : (Fin d → ℝ) → ℝ) :
    ∫ u, h (u ∘ σ) = ∫ u, h u := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  rw [← hp.integral_comp' h]
  simp only [piCongrLeft_symm_apply]

theorem integrable_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {h : (Fin d → ℝ) → ℝ} (hh : Integrable h) :
    Integrable fun u => h (u ∘ σ) := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  have := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hh
  simpa only [Function.comp_def, piCongrLeft_symm_apply] using this

theorem ae_coord_ne_zero (d : ℕ) : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)), ∀ i, u i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hs : LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have : (Pi.single i 1 : Fin d → ℝ) ∈ LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) :=
      h ▸ Submodule.mem_top
    simp at this
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) _ hs
  rw [ae_iff]
  convert h0 using 2
  ext u
  simp

theorem integrable_of_bdd {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Measurable F) {C R : ℝ} (hC : ∀ u, |F u| ≤ C)
    (hR : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) : Integrable F := by
  have h := integrableOn_Ici_of_bdd (G := F) hF.aestronglyMeasurable (C := C) (R := R) (fun x _ => hC x) hR
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  by_contra hne
  exact hx fun i => (hR x hne i).1

theorem FnRegular.integrable {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) : Integrable F := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  exact integrable_of_bdd hF.meas hC hR

theorem eVariationOn_Ici_le {F : ℝ → ℝ} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hlip : ∀ t s, 0 ≤ t → 0 ≤ s → |F t - F s| ≤ L * |t - s|) (hconst : ∀ t, b ≤ t → F t = F b) :
    eVariationOn F (Set.Ici 0) ≤ ENNReal.ofReal (L * b) := by
  have heq : Set.EqOn F (F ∘ fun t => min t b) (Set.Ici 0) := by
    intro t _
    simp only [Function.comp]
    rcases le_total t b with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hconst t h]
  rw [eVariationOn.eq_of_eqOn heq]
  have h1 : eVariationOn (F ∘ fun t => min t b) (Set.Ici 0) ≤ eVariationOn F (Set.Icc 0 b) :=
    eVariationOn.comp_le_of_monotoneOn F _ (fun x _ y _ hxy => min_le_min_right b hxy)
      (fun t ht => ⟨le_min ht hb, min_le_right _ _⟩)
  have hLip : LipschitzOnWith (Real.toNNReal L) F (Set.Icc 0 b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hlip x y hx.1 hy.1
  have h2 := hLip.comp_eVariationOn_le (g := id) (s := Set.Icc 0 b) (Set.mapsTo_id _)
  rw [Function.comp_id, eVariationOn_id_Icc, sub_zero] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul hL]
  rfl

theorem norm_cons_sub_le {e : ℕ} (t s : ℝ) (v : Fin e → ℝ) :
    ‖(Fin.cons t v : Fin (e + 1) → ℝ) - Fin.cons s v‖ ≤ |t - s| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Real.norm_eq_abs]
  · simp

theorem cons_mem_Ici {e : ℕ} {t : ℝ} (ht : 0 ≤ t) (v : Fin e → ℝ) :
    (Fin.cons t v : Fin (e + 1) → ℝ) ∈ Set.Ici 0 ↔ ∀ i, 0 ≤ v i := by
  simp only [Set.mem_Ici, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

theorem mem_Ici_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    u ∘ σ ∈ Set.Ici 0 ↔ u ∈ Set.Ici 0 := by
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Function.comp]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

def approxK {d : ℕ} (ψ ψ' C : ℝ) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  Set.indicator (Set.Ici 0) fun u => symmAvg (fun x => clampC C (g x)) u * cutoff ψ ψ' u

theorem exists_approx {e : ℕ} {ψ ψ' : ℝ} (hψψ' : ψ < ψ') (K : (Fin (e + 1) → ℝ) → ℝ) (hK : FnRegular K)
    (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) {C : ℝ} (hC : ∀ u, |K u| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₁ : (Fin (e + 1) → ℝ) → ℝ, FnRegular K₁ ∧ FnSymm K₁ ∧ (∀ u, |K₁ u| ≤ C) ∧
      (∀ u, K₁ u ≠ 0 → ∑ i, u i ≤ ψ') ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ (v : Fin e → ℝ) (t s : ℝ), 0 ≤ t → 0 ≤ s →
        |K₁ (Fin.cons t v) - K₁ (Fin.cons s v)| ≤ L * |t - s|) ∧
      ∫ u, |K u - K₁ u| ≤ δ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hψ' : 0 < ψ' - ψ := by linarith
  have hKi : Integrable K := FnRegular.integrable hK

  obtain ⟨g, hg_supp, hg_smooth, hg_err⟩ :=
    MemLp.exist_eLpNorm_sub_le (μ := (volume : Measure (Fin (e + 1) → ℝ))) (p := 1) ENNReal.one_ne_top le_rfl
      (memLp_one_iff_integrable.mpr hKi) hδ
  have hg_cont : Continuous g := hg_smooth.continuous
  have hgi : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hKg : ∫ u, |K u - g u| ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hKi.sub hgi)] at hg_err
    have := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hg_err
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using this
  obtain ⟨Lg, hLg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg_supp hg_smooth (by simp)
  have hglip : ∀ x y, |g x - g y| ≤ (Lg : ℝ) * ‖x - y‖ := fun x y => by
    have := hLg.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this

  set gt : (Fin (e + 1) → ℝ) → ℝ := fun x => clampC C (g x) with hgt
  set gs := symmAvg gt with hgs
  have hgt_lip : ∀ x y, |gt x - gt y| ≤ (Lg : ℝ) * ‖x - y‖ := fun x y =>
    (abs_clamp_sub_le _ _ _ _).trans (hglip x y)
  have hgs_bdd : ∀ u, |gs u| ≤ C := abs_symmAvg_le fun x => abs_clampC_le hC0 _
  have hgs_lip := symmAvg_lip (NNReal.coe_nonneg Lg) hgt_lip
  have hgs_cont : Continuous gs := continuous_symmAvg ((continuous_clampC C).comp hg_cont)
  set F : (Fin (e + 1) → ℝ) → ℝ := fun u => gs u * cutoff ψ ψ' u with hF
  have hF_cont : Continuous F := hgs_cont.mul (continuous_cutoff ψ ψ' (e + 1))
  have hF_bdd : ∀ u, |F u| ≤ C := fun u => by
    simp only [hF, abs_mul]
    have := mul_le_mul (hgs_bdd u) (abs_cutoff_le_one ψ ψ' u) (abs_nonneg _) hC0
    linarith
  set K₁ := approxK ψ ψ' C g with hK₁
  have hK₁F : K₁ = Set.indicator (Set.Ici 0) F := rfl
  have hK₁_bdd : ∀ u, |K₁ u| ≤ C := fun u => by
    rw [hK₁F]
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu]; exact hF_bdd u
    · rw [Set.indicator_of_notMem hu, abs_zero]; exact hC0
  have hK₁_ne : ∀ u, K₁ u ≠ 0 → u ∈ Set.Ici 0 ∧ ∑ i, u i < ψ' := fun u hu => by
    rw [hK₁F] at hu
    have hmem : u ∈ Set.Ici 0 := by
      by_contra h
      exact hu (Set.indicator_of_notMem h _)
    rw [Set.indicator_of_mem hmem] at hu
    exact ⟨hmem, sum_lt_of_cutoff_ne_zero hψψ' (right_ne_zero_of_mul hu)⟩
  have hK₁_supp : ∀ u, K₁ u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ ψ' := fun u hu i => by
    obtain ⟨h1, h2⟩ := hK₁_ne u hu
    have hi : u i ≤ ∑ j, u j := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
    exact ⟨h1 i, by linarith⟩
  have hK₁_meas : Measurable K₁ := hF_cont.measurable.indicator measurableSet_Ici
  have hK₁i : Integrable K₁ := integrable_of_bdd hK₁_meas hK₁_bdd hK₁_supp
  refine ⟨K₁, ⟨hK₁_meas, ⟨C, hK₁_bdd⟩, ⟨ψ', hK₁_supp⟩, ?_⟩, ?_, hK₁_bdd,
    fun u hu => (hK₁_ne u hu).2.le, ⟨Lg + C / (ψ' - ψ), by positivity, ?_⟩, ?_⟩
  ·
    filter_upwards [ae_coord_ne_zero (e + 1)] with u hu
    by_cases hpos : ∀ i, 0 < u i
    · have hU : IsOpen {x : Fin (e + 1) → ℝ | ∀ i, 0 < x i} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      have hev : F =ᶠ[𝓝 u] K₁ := Filter.eventually_of_mem (hU.mem_nhds hpos) fun x hx => by
        rw [hK₁F, Set.indicator_of_mem (show x ∈ Set.Ici 0 from fun i => (hx i).le)]
      exact hF_cont.continuousAt.congr hev
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi' : u i < 0 := lt_of_le_of_ne hi (hu i)
      have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 u] K₁ :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi')
          fun x hx => by
            have hx' : x ∉ Set.Ici 0 := fun h => absurd ((Set.mem_Ici.mp h : (0 : Fin (e + 1) → ℝ) ≤ x) i)
              (not_le.mpr hx)
            rw [hK₁F, Set.indicator_of_notMem hx']
      exact continuousAt_const.congr hev
  ·
    intro σ u
    rw [hK₁F]
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((mem_Ici_perm σ u).mpr hu)]
      simp only [hF, hgs, symmAvg_perm, cutoff_perm]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu ((mem_Ici_perm σ u).mp h))]
  ·
    intro v t s ht hs
    rw [hK₁F]
    by_cases hv : ∀ i, 0 ≤ v i
    · rw [Set.indicator_of_mem ((cons_mem_Ici ht v).mpr hv), Set.indicator_of_mem ((cons_mem_Ici hs v).mpr hv)]
      set x : Fin (e + 1) → ℝ := Fin.cons t v
      set y : Fin (e + 1) → ℝ := Fin.cons s v
      have hxy : ‖x - y‖ ≤ |t - s| := norm_cons_sub_le t s v
      have hsum : ∑ i, x i - ∑ i, y i = t - s := by
        simp only [x, y]
        rw [Fin.sum_cons, Fin.sum_cons]
        ring
      have e1 : F x - F y = (gs x - gs y) * cutoff ψ ψ' x + gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y) := by
        simp only [hF]; ring
      rw [e1]
      have h1 : |(gs x - gs y) * cutoff ψ ψ' x| ≤ Lg * |t - s| := by
        rw [abs_mul]
        calc |gs x - gs y| * |cutoff ψ ψ' x| ≤ (Lg * ‖x - y‖) * 1 :=
              mul_le_mul (hgs_lip x y) (abs_cutoff_le_one _ _ _) (abs_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
          _ ≤ Lg * |t - s| := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg _)
      have h2 : |gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)| ≤ C / (ψ' - ψ) * |t - s| := by
        rw [abs_mul]
        have h3 := abs_cutoff_sub_le hψψ' x y
        rw [hsum] at h3
        calc |gs y| * |cutoff ψ ψ' x - cutoff ψ ψ' y| ≤ C * (|t - s| / (ψ' - ψ)) :=
              mul_le_mul (hgs_bdd y) h3 (abs_nonneg _) hC0
          _ = C / (ψ' - ψ) * |t - s| := by ring
      calc |(gs x - gs y) * cutoff ψ ψ' x + gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)|
          ≤ |(gs x - gs y) * cutoff ψ ψ' x| + |gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)| := abs_add_le _ _
        _ ≤ Lg * |t - s| + C / (ψ' - ψ) * |t - s| := add_le_add h1 h2
        _ = (Lg + C / (ψ' - ψ)) * |t - s| := by ring
    · rw [Set.indicator_of_notMem (fun h => hv ((cons_mem_Ici ht v).mp h)),
        Set.indicator_of_notMem (fun h => hv ((cons_mem_Ici hs v).mp h)), sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
  ·
    have hpt : ∀ u, |K u - K₁ u| ≤
        ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| := by
      intro u
      have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
      have hstep : |K u - K₁ u| ≤ |K u - gs u| := by
        rw [hK₁F]
        by_cases hu : u ∈ Set.Ici 0
        · rw [Set.indicator_of_mem hu]
          by_cases hK0 : K u = 0
          · rw [hK0, zero_sub, zero_sub, abs_neg, abs_neg]
            simp only [hF, abs_mul]
            have := abs_cutoff_le_one ψ ψ' u
            have h0 := abs_nonneg (gs u)
            nlinarith
          · rw [show F u = gs u by simp only [hF, cutoff_eq_one hψψ' (hKψ u hK0), mul_one]]
        · have hK0 : K u = 0 := by
            by_contra h
            obtain ⟨R, hR⟩ := hK.supp
            exact hu fun i => (hR u h i).1
          rw [Set.indicator_of_notMem hu, hK0, sub_zero, zero_sub, abs_neg, abs_zero]
          exact abs_nonneg _
      have hKu : K u = ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), K (u ∘ σ) :=
        (symmAvg_of_symm hKs u).symm
      refine hstep.trans ?_
      rw [hKu]
      simp only [hgs, symmAvg]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hf)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ => ?_)) (inv_nonneg.mpr hf.le)
      exact abs_sub_clampC_le (hC _) _
    have hint : ∀ σ : Equiv.Perm (Fin (e + 1)), Integrable fun u => |K (u ∘ σ) - g (u ∘ σ)| := fun σ =>
      integrable_comp_perm σ (h := fun u => |K u - g u|) (hKi.sub hgi).abs
    have hR : Integrable fun u =>
        ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| :=
      (integrable_finsetSum _ fun σ _ => hint σ).const_mul _
    calc ∫ u, |K u - K₁ u| ≤ ∫ u, ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| :=
          integral_mono (hKi.sub hK₁i).abs hR hpt
      _ = ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), ∫ u, |K u - g u| := by
          rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint σ]
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact integral_comp_perm σ (fun u => |K u - g u|)
      _ = ∫ u, |K u - g u| := by
          rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
          have : ((e + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (e + 1)).ne'
          field_simp
      _ ≤ δ := hKg

end Distinct67.WPD.XuAux
end
end Src_Distinct67_WPD_Xu_Approx

section Src_Distinct67_WPD_Xu_Coef

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.XuAux

theorem un_nonneg' {T : ℝ} (hT : 1 < T) (p : ℕ) : 0 ≤ un T p :=
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hT).le

theorem prod_un_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ ∏ p ∈ n.primeFactors, un T p :=
  Finset.prod_nonneg fun p _ => un_nonneg' hT p

theorem sort_getD {s : Finset ℕ} {d : ℕ} (h : s.card = d) (i : Fin d) :
    (s.sort (· ≤ ·)).getD i 0 = s.orderEmbOfFin h i := by
  rw [Finset.orderEmbOfFin_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [Finset.length_sort, h]; exact i.2), Option.getD_some]
  rfl

theorem kernCoef_of {d : ℕ} (F : (Fin d → ℝ) → ℝ) (T : ℝ) {n : ℕ} (hn : Squarefree n)
    (hc : n.primeFactors.card = d) :
    kernCoef d F T n =
      (∏ p ∈ n.primeFactors, un T p) * F (fun i => un T (n.primeFactors.orderEmbOfFin hc i)) := by
  unfold kernCoef
  rw [if_pos ⟨hn, hc⟩]
  congr 2
  funext i
  rw [sort_getD hc]

theorem kernCoef_of_not {d : ℕ} (F : (Fin d → ℝ) → ℝ) (T : ℝ) {n : ℕ}
    (hn : ¬ (Squarefree n ∧ n.primeFactors.card = d)) : kernCoef d F T n = 0 := by
  unfold kernCoef
  rw [if_neg hn]

theorem kernCoef_ne_zero {d : ℕ} {F : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d F T n ≠ 0) :
    ∃ (_ : Squarefree n) (hc : n.primeFactors.card = d),
      F (fun i => un T (n.primeFactors.orderEmbOfFin hc i)) ≠ 0 := by
  by_cases hs : Squarefree n ∧ n.primeFactors.card = d
  · refine ⟨hs.1, hs.2, fun h0 => h ?_⟩
    rw [kernCoef_of F T hs.1 hs.2, h0, mul_zero]
  · exact absurd (kernCoef_of_not F T hs) h

theorem symm_enum {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnSymm F) {s : Finset ℕ} (h : s.card = d)
    (x : Fin d → ℕ) (hx : Function.Injective x) (hxs : ∀ i, x i ∈ s) (g : ℕ → ℝ) :
    F (fun i => g (s.orderEmbOfFin h i)) = F (fun i => g (x i)) := by
  have hbij : Function.Bijective (fun i : Fin d => (⟨x i, hxs i⟩ : s)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => hx (congrArg Subtype.val hab), ?_⟩
    simp [h]
  let τ : Equiv.Perm (Fin d) := (Equiv.ofBijective _ hbij).trans (s.orderIsoOfFin h).symm.toEquiv
  have hτ : ∀ i, s.orderEmbOfFin h (τ i) = x i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [τ]
  rw [← hF τ]
  congr 1
  funext i
  simp [hτ]

theorem squarefree_prod_tuple {d : ℕ} (x : Fin d → ℕ) (hx : Function.Injective x) (hxp : ∀ i, (x i).Prime) :
    Squarefree (∏ i, x i) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_) fun i _ => (hxp i).prime.squarefree
  simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hxp i) (hxp j)).mpr (hx.ne hij)

theorem kernCoef_tuple {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnSymm F) (T : ℝ) (x : Fin d → ℕ)
    (hx : Function.Injective x) (hxp : ∀ i, (x i).Prime) :
    kernCoef d F T (∏ i, x i) = (∏ i, un T (x i)) * F (fun i => un T (x i)) := by
  classical
  have hpf := WPB.WK.primeFactors_tuple x hx hxp
  have hc : (∏ i, x i).primeFactors.card = d := by
    rw [hpf, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  rw [kernCoef_of F T (squarefree_prod_tuple x hx hxp) hc,
    symm_enum hF hc x hx (fun i => by rw [hpf]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  congr 1
  rw [hpf, Finset.prod_image (fun a _ b _ hab => hx hab)]

theorem sum_orderEmb_un {s : Finset ℕ} {d : ℕ} (h : s.card = d) (T : ℝ) :
    ∑ i, un T (s.orderEmbOfFin h i) = ∑ p ∈ s, un T p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.sum_map]
  rfl

theorem prod_orderEmb {s : Finset ℕ} {d : ℕ} (h : s.card = d) (g : ℕ → ℝ) :
    ∏ i, g (s.orderEmbOfFin h i) = ∏ p ∈ s, g p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.prod_map]
  rfl

theorem prod_orderEmb_nat {s : Finset ℕ} {d : ℕ} (h : s.card = d) :
    ∏ i, s.orderEmbOfFin h i = ∏ p ∈ s, p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.prod_map]
  rfl

theorem sum_un_primeFactors {T : ℝ} {n : ℕ} (hn : Squarefree n) :
    ∑ p ∈ n.primeFactors, un T p = Real.log n / Real.log T := by
  unfold un
  rw [← Finset.sum_div, ← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  congr 2
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem kernCoef_supp {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d F T n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card = d := by
  obtain ⟨hsq, hc, hF0⟩ := kernCoef_ne_zero hn
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hsum := hFh _ hF0
  rw [sum_orderEmb_un hc, sum_un_primeFactors hsq, div_le_iff₀ (Real.log_pos hT)] at hsum
  refine ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_, hc⟩
  rw [Real.le_rpow_iff_log_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by linarith)]
  exact hsum

theorem kernCoef_mem_Icc {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d F T n ≠ 0) : n ∈ Finset.Icc 1 ⌊T ^ h⌋₊ := by
  obtain ⟨h1, h2, _⟩ := kernCoef_supp hFh hT hn
  exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩

theorem kernCoef_add {d : ℕ} {F F₁ F₂ : (Fin d → ℝ) → ℝ} (h : ∀ u, F u = F₁ u + F₂ u) (T : ℝ) (n : ℕ) :
    kernCoef d F T n = kernCoef d F₁ T n + kernCoef d F₂ T n := by
  unfold kernCoef
  split_ifs
  · rw [h]; ring
  · ring

theorem Xpoly_eq_sum {a : ℕ → ℝ} {S : Finset ℕ} (ha : ∀ n, a n ≠ 0 → n ∈ S) (s : ℂ) :
    Xpoly a s = ∑ n ∈ S, (a n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold Xpoly
  refine tsum_eq_sum fun n hn => ?_
  have : a n = 0 := by
    by_contra h
    exact hn (ha n h)
  rw [this]
  simp

def polyOf (d : ℕ) (F : (Fin d → ℝ) → ℝ) (h : ℝ) : DPoly := ⟨kernCoef d F, h⟩

theorem eval_eq_Xpoly {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) (s : ℂ) : (polyOf d F h).eval T s = Xpoly (kernCoef d F T) s := by
  rw [Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ h⌋₊) (fun n hn => kernCoef_mem_Icc hFh hT hn)]
  rfl

theorem Xpoly_add {d : ℕ} {F F₁ F₂ : (Fin d → ℝ) → ℝ} (h : ∀ u, F u = F₁ u + F₂ u) {ψ : ℝ}
    (hF₁ : ∀ u, F₁ u ≠ 0 → ∑ i, u i ≤ ψ) (hF₂ : ∀ u, F₂ u ≠ 0 → ∑ i, u i ≤ ψ) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Xpoly (kernCoef d F T) s = Xpoly (kernCoef d F₁ T) s + Xpoly (kernCoef d F₂ T) s := by
  have hF : ∀ u, F u ≠ 0 → ∑ i, u i ≤ ψ := by
    intro u hu
    rw [h] at hu
    by_cases h1 : F₁ u = 0
    · rw [h1, zero_add] at hu
      exact hF₂ u hu
    · exact hF₁ u h1
  rw [Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF hT hn),
    Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF₁ hT hn),
    Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF₂ hT hn),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [kernCoef_add h T n]
  push_cast
  ring

theorem hasKernel {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {h : ℝ}
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) : (polyOf d F h).HasKernel (Kern.single d F) d where
  deg r hr u := WPB.WK.single_f_ne F (by omega) u
  klen r u hu := by
    by_cases hr : r = d
    · subst hr
      rw [WPB.WK.single_f_self] at hu
      exact hFh u hu
    · exact absurd (WPB.WK.single_f_ne F hr u) hu
  k1 T n hn := by
    obtain ⟨_, hc, _⟩ := kernCoef_ne_zero hn
    exact hc.le
  k2 := by
    obtain ⟨C, hC⟩ := hF.bdd
    refine ⟨C, fun T hT n => ?_⟩
    have hP := prod_un_nonneg hT n
    show |kernCoef d F T n| ≤ _
    by_cases hs : Squarefree n ∧ n.primeFactors.card = d
    · rw [kernCoef_of F T hs.1 hs.2, abs_mul, abs_of_nonneg hP, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) hP
    · rw [kernCoef_of_not F T hs, abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hC 0)) hP
  k3 T _ r p hp hpp := by
    show kernCoef d F T (∏ i, p i) = _
    by_cases hr : r = d
    · subst hr
      rw [kernCoef_tuple hFs T p hp.injective hpp, WPB.WK.single_f_self]
    · rw [WPB.WK.single_f_ne F hr, mul_zero]
      by_contra hne
      obtain ⟨_, hc, _⟩ := kernCoef_ne_zero hne
      rw [WPB.WK.primeFactors_tuple p hp.injective hpp, Finset.card_image_of_injective _ hp.injective,
        Finset.card_univ, Fintype.card_fin] at hc
      exact hr hc

theorem condN_of {e : ℕ} {F : (Fin (e + 1) → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {h : ℝ} (hh : h < 1)
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {B L : ℝ} (hB : ∀ u, |F u| ≤ B) (hL : 0 ≤ L)
    (hlip : ∀ (v : Fin e → ℝ) (t s : ℝ), 0 ≤ t → 0 ≤ s → |F (Fin.cons t v) - F (Fin.cons s v)| ≤ L * |t - s|)
    {T : ℝ} (hT : 1 < T) : CondN h (e + 1) (B + L) T (kernCoef (e + 1) F T) where
  supp n hn := by
    obtain ⟨h1, h2, h3⟩ := kernCoef_supp hFh hT hn
    exact ⟨h1, h2, h3.le⟩
  bdd n := by
    have hP := prod_un_nonneg hT n
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    by_cases hs : Squarefree n ∧ n.primeFactors.card = e + 1
    · rw [kernCoef_of F T hs.1 hs.2, abs_mul, abs_of_nonneg hP, mul_comm (B + L)]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (by linarith)) hP
    · rw [kernCoef_of_not F T hs, abs_zero]
      exact mul_nonneg (by linarith) hP
  bv m hm := by
    classical
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    obtain ⟨R, hR⟩ := hF.supp

    have hfar : ∀ (v : Fin e → ℝ) (t : ℝ), 1 ≤ t → F (Fin.cons t v) = 0 := by
      intro v t ht
      by_contra hne
      have hs := hFh _ hne
      have hv : ∀ i, 0 ≤ v i := fun i => by
        have := (hR _ hne i.succ).1
        simpa using this
      rw [Fin.sum_cons] at hs
      have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
      linarith
    by_cases hs : Squarefree m ∧ m.primeFactors.card = e
    · obtain ⟨hsq, hc⟩ := hs
      set q : Fin e → ℕ := fun i => m.primeFactors.orderEmbOfFin hc i with hq
      set v : Fin e → ℝ := fun i => un T (q i) with hv
      set c : ℝ := ∏ i, un T (q i) with hcdef
      have hq_mem : ∀ i, q i ∈ m.primeFactors := fun i => Finset.orderEmbOfFin_mem _ _ _
      have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hq_mem i)
      have hq_inj : Function.Injective q := (m.primeFactors.orderEmbOfFin hc).injective
      have hq_prod : ∏ i, q i = m := by
        rw [hq, prod_orderEmb_nat hc]
        exact Nat.prod_primeFactors_of_squarefree hsq
      have hv0 : ∀ i, 0 ≤ v i := fun i => un_nonneg' hT _
      have hc0 : 0 ≤ c := Finset.prod_nonneg fun i _ => hv0 i

      have hval : ∀ p, p.Prime → ¬ p ∣ m →
          kernCoef (e + 1) F T (p * m) = un T p * (c * F (Fin.cons (un T p) v)) := by
        intro p hp hpm
        set x : Fin (e + 1) → ℕ := Fin.cons p q with hx
        have hx_inj : Function.Injective x := by
          refine Fin.cons_injective_iff.mpr ⟨?_, hq_inj⟩
          rintro ⟨i, hi⟩
          apply hpm
          rw [← hi]
          exact Nat.dvd_of_mem_primeFactors (hq_mem i)
        have hx_prime : ∀ i, (x i).Prime := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [x] using hp
          · simpa [x] using hq_prime j
        have hprod : ∏ i, x i = p * m := by
          rw [hx, Fin.prod_cons, hq_prod]
        have hux : (fun i => un T (x i)) = Fin.cons (un T p) v := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [x]
          · simp [x, v]
        rw [← hprod, kernCoef_tuple hFs T x hx_inj hx_prime, hux, Fin.prod_cons]
        ring

      have hwit : ∀ t s, 0 ≤ t → 0 ≤ s →
          |c * F (Fin.cons t v) - c * F (Fin.cons s v)| ≤ L * |t - s| ∧ |c * F (Fin.cons t v)| ≤ B := by
        intro t s ht hs
        by_cases hz : ∀ t, 0 ≤ t → F (Fin.cons t v) = 0
        · rw [hz t ht, hz s hs]
          simp only [mul_zero, sub_self, abs_zero]
          exact ⟨mul_nonneg hL (abs_nonneg _), hB0⟩
        · push Not at hz
          obtain ⟨t₀, ht₀, hF0⟩ := hz
          have hsv : ∑ i, v i ≤ h := by
            have := hFh _ hF0
            rw [Fin.sum_cons] at this
            linarith
          have hc1 : c ≤ 1 := by
            refine Finset.prod_le_one (fun i _ => hv0 i) fun i _ => ?_
            have : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
            show v i ≤ 1
            linarith
          constructor
          · rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
            calc c * |F (Fin.cons t v) - F (Fin.cons s v)| ≤ 1 * (L * |t - s|) :=
                  mul_le_mul hc1 (hlip v t s ht hs) (abs_nonneg _) zero_le_one
              _ = L * |t - s| := one_mul _
          · rw [abs_mul, abs_of_nonneg hc0]
            calc c * |F (Fin.cons t v)| ≤ 1 * B := mul_le_mul hc1 (hB _) (abs_nonneg _) zero_le_one
              _ = B := one_mul _
      refine ⟨fun t => c * F (Fin.cons t v), fun t ht => ((hwit t t ht ht).2).trans (by linarith), ?_, ?_⟩
      · refine (eVariationOn_Ici_le (L := L) (b := 1) hL zero_le_one (fun t s ht hs => (hwit t s ht hs).1)
          (fun t ht => by simp only [hfar v t ht, hfar v 1 le_rfl])).trans ?_
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · intro p hp hpm
        rw [hval p hp hpm]
    · refine ⟨fun _ => 0, fun t _ => by simp only [abs_zero]; linarith, ?_, fun p hp hpm => ?_⟩
      · refine (eVariationOn_Ici_le (L := 0) (b := 0) le_rfl le_rfl (fun t s _ _ => by simp)
          (fun t _ => rfl)).trans ?_
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [mul_zero]
        by_contra hne
        obtain ⟨hsq, hc, _⟩ := kernCoef_ne_zero hne
        apply hs
        have hm0 : m ≠ 0 := by omega
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.insert_eq]
        have hpn : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
        rw [hpf, Finset.card_insert_of_notMem hpn] at hc
        exact ⟨hsq.of_mul_right, by omega⟩

theorem pairT2_single {d : ℕ} (F : (Fin d → ℝ) → ℝ) (r : ℕ) (w : Fin (r + 1) → ℝ) :
    pairT2 (Kern.single d F) (Kern.single d F) r w = 0 := by
  unfold pairT2
  by_cases h1 : r + 1 = d
  · have h2 : r ≠ d := by omega
    rw [WPB.WK.single_f_ne F h2]
    ring
  · rw [WPB.WK.single_f_ne F h1]
    ring

theorem pairTerm_single_ne {d : ℕ} (F : (Fin d → ℝ) → ℝ) {r : ℕ} (hr : r ≠ d) :
    pairTerm (Kern.single d F) (Kern.single d F) r = 0 := by
  have h1 : ∀ u, pairT1 (Kern.single d F) (Kern.single d F) r u = 0 := fun u => by
    simp [pairT1, WPB.WK.single_f_ne F hr]
  simp [pairTerm, h1, pairT2_single]

theorem pairing_single {d : ℕ} (F : (Fin d → ℝ) → ℝ) :
    pairing (Kern.single d F) (Kern.single d F) =
      (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) := by
  unfold pairing
  rw [tsum_eq_single d fun r hr => pairTerm_single_ne F hr]
  simp [pairTerm, pairT1, pairT2_single, WPB.WK.single_f_self]

theorem pairing_single_le {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {B : ℝ}
    (hB : ∀ u, |F u| ≤ B) (hF1 : ∀ u, F u ≠ 0 → ∑ i, u i ≤ 1) :
    pairing (Kern.single d F) (Kern.single d F) ≤ B * ∫ u, |F u| := by
  obtain ⟨R, hR⟩ := hF.supp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hreg := Kern.regular_single d hF hFs
  have hint1 : IntegrableOn (fun u : Fin d → ℝ => (∏ i, u i) * (F u * F u)) (Set.Ici 0) := by
    have := integrableOn_pairT1 hreg hreg d
    refine this.congr_fun (fun u _ => ?_) measurableSet_Ici
    simp [pairT1, WPB.WK.single_f_self]
  have hFi : Integrable F := FnRegular.integrable hF
  have hpt : ∀ u, (∏ i, u i) * (F u * F u) ≤ B * |F u| := by
    intro u
    by_cases h0 : F u = 0
    · rw [h0]; simp
    · have hu0 : ∀ i, 0 ≤ u i := fun i => (hR u h0 i).1
      have hs := hF1 u h0
      have hu1 : ∀ i, u i ≤ 1 := fun i =>
        (Finset.single_le_sum (fun j _ => hu0 j) (Finset.mem_univ i)).trans hs
      have hp0 : 0 ≤ ∏ i, u i := Finset.prod_nonneg fun i _ => hu0 i
      have hp1 : ∏ i, u i ≤ 1 := Finset.prod_le_one (fun i _ => hu0 i) fun i _ => hu1 i
      have hsq : F u * F u ≤ B * |F u| := by
        rw [← abs_mul_abs_self]
        exact mul_le_mul_of_nonneg_right (hB u) (abs_nonneg _)
      have hsq0 : 0 ≤ F u * F u := mul_self_nonneg _
      calc (∏ i, u i) * (F u * F u) ≤ 1 * (F u * F u) := mul_le_mul_of_nonneg_right hp1 hsq0
        _ ≤ B * |F u| := by rw [one_mul]; exact hsq
  have hnn : 0 ≤ ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) := by
    refine setIntegral_nonneg measurableSet_Ici fun u hu => ?_
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hu i) (mul_self_nonneg _)
  have h1 : ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) ≤
      ∫ u in Set.Ici (0 : Fin d → ℝ), B * |F u| :=
    setIntegral_mono_on hint1 (hFi.abs.const_mul B).integrableOn measurableSet_Ici fun u _ => hpt u
  have h2 : ∫ u in Set.Ici (0 : Fin d → ℝ), B * |F u| ≤ ∫ u, B * |F u| :=
    setIntegral_le_integral (hFi.abs.const_mul B) (Eventually.of_forall fun u =>
      mul_nonneg hB0 (abs_nonneg _))
  rw [pairing_single]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hf1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hfi : (d.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf1
  calc (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u)
      ≤ 1 * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) :=
        mul_le_mul_of_nonneg_right hfi hnn
    _ ≤ ∫ u, B * |F u| := by rw [one_mul]; exact h1.trans h2
    _ = B * ∫ u, |F u| := integral_const_mul B _

end Distinct67.WPD.XuAux
end
end Src_Distinct67_WPD_Xu_Coef

section Src_Distinct67_WPD_Xu_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

namespace XuAux

theorem re_mul_star_self (x : ℂ) : (x * star x).re = ‖x‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem cw_nonneg (w : BHB.Weight) (T : ℝ) (z : Zeta23.zetaZeroConfig.carrier) : 0 ≤ TMA.cw w.h T z :=
  mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

theorem kap1_nonneg (w : BHB.Weight) : 0 ≤ w.kap1 := by
  show 0 ≤ ∫ x, w.h x
  exact integral_nonneg fun x => w.h_nonneg x

theorem momentLimit_of_condN (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) {c : ℝ}
    (hc : Tendsto (fun T => MM T (molCoef P θ T) (a T)) atTop (nhds c)) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (a T) z)).re) c := by
  intro ε hε
  have hk0 : 0 < |w.kap1| + 1 := by positivity
  have hball : ∀ᶠ T in atTop, |MM T (molCoef P θ T) (a T) - c| < ε / 2 / (|w.kap1| + 1) := by
    have := (Metric.tendsto_nhds.mp hc) (ε / 2 / (|w.kap1| + 1)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [mixed_general_c hRH w P hP hθ hθ' hh hh' R M a ha (ε / 2) (half_pos hε), hball,
    eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hMM hT
  refine ⟨v.re, ?_, ?_⟩
  · refine (Complex.hasSum_re hv).congr_fun fun z => ?_
    rw [Complex.re_ofReal_mul]
  · have hD := dsc_nonneg_of_one_le hT
    set m := MM T (molCoef P θ T) (a T)
    have h1 : |v.re - w.kap1 * m * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * m * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hb
    have h2 : |w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have e : w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T = w.kap1 * (m - c) * TMA.Dsc T := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg hD]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc |w.kap1| * |m - c| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hMM.le (abs_nonneg _) hk0.le
        _ = ε / 2 := by field_simp
    have e : v.re - w.kap1 * c * TMA.Dsc T =
        (v.re - w.kap1 * m * TMA.Dsc T) + (w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T) := by ring
    show |v.re - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith

theorem integrableOn_mul_Dd {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {MD : ℝ}
    (hMD : ∀ u ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => 1), |Dd P θ d u| ≤ MD)
    (hF1 : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    IntegrableOn (fun u => F u * Dd P θ d u) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  refine integrableOn_Ici_of_bdd (C := CF * MD) (R := 1)
    (hF.meas.aestronglyMeasurable.mul ((Dd_continuousOn hP hθ d).aestronglyMeasurable measurableSet_Ici))
    (fun x hx => ?_) (fun x hx => hF1 x (left_ne_zero_of_mul hx))
  rw [abs_mul]
  exact mul_le_mul (hCF x) (hMD x ⟨fun i => (hx i).1, fun i => (hx i).2⟩) (abs_nonneg _) hCF0

theorem supp_unit {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {h : ℝ} (hh : h ≤ 1)
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
  intro u hu i
  obtain ⟨R, hR⟩ := hF.supp
  have h0 : ∀ j, 0 ≤ u j := fun j => (hR u hu j).1
  refine ⟨h0 i, ?_⟩
  have := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  linarith [hFh u hu]

theorem le_of_min {x ε a : ℝ} (ha : 0 ≤ a) (hx : x ≤ ε / (a + 1)) (hε : 0 ≤ ε) : a * x ≤ ε := by
  have h1 : a * x ≤ a * (ε / (a + 1)) := mul_le_mul_of_nonneg_left hx ha
  have h2 : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end XuAux

theorem xu_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (d : ℕ) (hd : 1 ≤ d)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hK.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set ψ' : ℝ := (ψ + 1) / 2 with hψ'def
  have hψψ' : ψ < ψ' := by rw [hψ'def]; linarith
  have hψ'1 : ψ' < 1 := by rw [hψ'def]; linarith
  have hψ'0 : 0 < ψ' := by linarith
  set κ := w.kap1 with hκ
  have hκ0 : 0 ≤ κ := XuAux.kap1_nonneg w

  obtain ⟨MD, hMD⟩ : ∃ MD : ℝ, ∀ u ∈ Set.Icc (0 : Fin (e + 1) → ℝ) (fun _ => 1), |Dd P θ (e + 1) u| ≤ MD := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin (e + 1) → ℝ)) (b := fun _ => 1)).exists_bound_of_continuousOn
      ((Dd_continuousOn hP hθ (e + 1)).mono Set.Icc_subset_Ici_self)
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs] using hM u hu⟩
  have hMD0 : 0 ≤ MD := (abs_nonneg _).trans (hMD 0 ⟨le_rfl, fun _ => zero_le_one⟩)

  set G := Dgram P P θ
  set CA : ℝ := |κ * G| + 1 with hCA
  have hCA0 : 0 < CA := by positivity
  set η : ℝ := ε / (4 * CA) with hη
  have hη0 : 0 < η := by positivity
  have hηCA : η * CA = ε / 4 := by rw [hη]; field_simp
  set δ : ℝ := min (ε / 4 / (κ * MD + 1)) (ε * η / 2 / (κ * (2 * C) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : κ * MD * δ ≤ ε / 4 :=
    XuAux.le_of_min (mul_nonneg hκ0 hMD0) (min_le_left _ _) (by positivity)
  have hδ2 : κ * (2 * C) * δ ≤ ε * η / 2 :=
    XuAux.le_of_min (mul_nonneg hκ0 (by positivity)) (min_le_right _ _) (by positivity)

  obtain ⟨K₁, hK₁, hK₁s, hK₁C, hK₁ψ, ⟨L, hL, hlip⟩, hint⟩ := XuAux.exists_approx hψψ' K hK hKs hKψ hC hδ0
  set K₂ : (Fin (e + 1) → ℝ) → ℝ := fun u => K u - K₁ u with hK₂def
  have hK₂ : FnRegular K₂ := by
    have e2 : K₂ = fun u => K u + -1 * K₁ u := funext fun u => by simp only [hK₂def]; ring
    rw [e2]
    exact hK.add (hK₁.const_mul (-1))
  have hK₂s : FnSymm K₂ := fun σ u => by
    show K (u ∘ σ) - K₁ (u ∘ σ) = K u - K₁ u
    rw [hKs σ u, hK₁s σ u]
  have hK₂ψ : ∀ u, K₂ u ≠ 0 → ∑ i, u i ≤ ψ' := by
    intro u hu
    by_cases h1 : K u = 0
    · have h2 : K₁ u ≠ 0 := fun h2 => hu (by simp only [hK₂def, h1, h2, sub_zero])
      exact hK₁ψ u h2
    · exact (hKψ u h1).trans hψψ'.le
  have hK₂C : ∀ u, |K₂ u| ≤ 2 * C := fun u => by
    have := abs_sub (K u) (K₁ u)
    have h1 := hC u
    have h2 := hK₁C u
    show |K u - K₁ u| ≤ 2 * C
    linarith
  have hKψ' : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ' := fun u hu => (hKψ u hu).trans hψψ'.le
  have hsplit : ∀ u, K u = K₁ u + K₂ u := fun u => by simp only [hK₂def]; ring

  have hreg₂ := Kern.regular_single (e + 1) hK₂ hK₂s
  have hker₂ := XuAux.hasKernel hK₂ hK₂s hK₂ψ
  have hmv := mean_value_b hRH w.toHeightWeight (XuAux.polyOf (e + 1) K₂ ψ') (XuAux.polyOf (e + 1) K₂ ψ')
    _ _ _ _ hker₂ hker₂ hreg₂ hreg₂ hψ'1 hψ'1
  have hPk : pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂) ≤ 2 * C * δ :=
    (XuAux.pairing_single_le hK₂ hK₂s hK₂C (fun u hu => (hK₂ψ u hu).trans hψ'1.le)).trans
      (mul_le_mul_of_nonneg_left hint (by positivity))
  set Pk₂ := pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂)

  have hgram := detector_gram hRH w P P hP hP hθ hθ'

  have hcond : ∀ᶠ T : ℝ in atTop, CondN ψ' (e + 1) (C + L) T (kernCoef (e + 1) K₁ T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact XuAux.condN_of hK₁ hK₁s hψ'1 hK₁ψ hK₁C hL hlip hT
  have hpart1 := XuAux.momentLimit_of_condN hRH w P hP hθ hθ' hψ'0 hψ'1 (e + 1) (C + L)
    (fun T => kernCoef (e + 1) K₁ T) hcond (mm_mertens P hP hθ (e + 1) K₁ hK₁ hK₁s)

  set c := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd P θ (e + 1) u with hc
  set c₁ := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd P θ (e + 1) u
    with hc₁
  have hcc : |c - c₁| ≤ MD * δ := by
    have hI₁ := XuAux.integrableOn_mul_Dd hP hθ hK₁ hMD (XuAux.supp_unit hK₁ hψ'1.le hK₁ψ)
    have hI₂ := XuAux.integrableOn_mul_Dd hP hθ hK₂ hMD (XuAux.supp_unit hK₂ hψ'1.le hK₂ψ)
    have hsum : ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd P θ (e + 1) u =
        (∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd P θ (e + 1) u) +
          ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u := by
      rw [← integral_add hI₁ hI₂]
      congr 1
      funext u
      rw [hsplit u]
      ring
    have hdiff : c - c₁ = ((e + 1).factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u := by
      rw [hc, hc₁, hsum]
      ring
    have hK₂i : Integrable K₂ := XuAux.FnRegular.integrable hK₂
    have hpt : ∀ u, |K₂ u * Dd P θ (e + 1) u| ≤ MD * |K₂ u| := by
      intro u
      by_cases h0 : K₂ u = 0
      · rw [h0]; simp
      · have hu := XuAux.supp_unit hK₂ hψ'1.le hK₂ψ u h0
        rw [abs_mul, mul_comm MD]
        exact mul_le_mul_of_nonneg_left (hMD u ⟨fun i => (hu i).1, fun i => (hu i).2⟩) (abs_nonneg _)
    have hbound : |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u| ≤ MD * δ := by
      calc |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u|
          ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), |K₂ u * Dd P θ (e + 1) u| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ici (0 : Fin (e + 1) → ℝ)))
              (fun u => K₂ u * Dd P θ (e + 1) u)
            simpa only [Real.norm_eq_abs] using this
        _ ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), MD * |K₂ u| :=
            setIntegral_mono_on hI₂.abs (hK₂i.abs.const_mul MD).integrableOn measurableSet_Ici
              fun u _ => hpt u
        _ ≤ ∫ u, MD * |K₂ u| :=
            setIntegral_le_integral (hK₂i.abs.const_mul MD)
              (Eventually.of_forall fun u => mul_nonneg hMD0 (abs_nonneg _))
        _ = MD * ∫ u, |K₂ u| := integral_const_mul MD _
        _ ≤ MD * δ := mul_le_mul_of_nonneg_left hint hMD0
    have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
    have hf1 : ((e + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (e + 1))
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hf)]
    calc ((e + 1).factorial : ℝ)⁻¹ * |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u|
        ≤ 1 * (MD * δ) := mul_le_mul hf1 hbound (abs_nonneg _) zero_le_one
      _ = MD * δ := one_mul _

  filter_upwards [hpart1 (ε / 4) (by positivity), hgram 1 one_pos, hmv (ε * η / 2) (by positivity),
    eventually_gt_atTop (1 : ℝ)] with T ⟨v₁, hv₁, hb₁⟩ ⟨a, ha, hba⟩ ⟨b, hb, hbb⟩ hT
  have hD : 0 ≤ TMA.Dsc T := dsc_nonneg_of_one_le hT.le
  have ha' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖detector P θ T z‖ ^ 2) a :=
    ha.congr_fun fun z => by rw [XuAux.re_mul_star_self]
  have hb' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖Xpoly (kernCoef (e + 1) K₂ T) z‖ ^ 2) b :=
    hb.congr_fun fun z => by rw [XuAux.re_mul_star_self, XuAux.eval_eq_Xpoly hK₂ψ hT]
  obtain ⟨v₂, hv₂, hv₂b⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z) (f := fun z => detector P θ T z)
    (g := fun z => Xpoly (kernCoef (e + 1) K₂ T) z) (fun z => XuAux.cw_nonneg w T z) hη0 ha' hb'
  refine ⟨v₁ + v₂, ?_, ?_⟩
  · refine (hv₁.add hv₂).congr_fun fun z => ?_
    rw [XuAux.Xpoly_add hsplit hK₁ψ hK₂ψ hT]
    simp only [starRingEnd_apply, star_add, mul_add, Complex.add_re]
  ·
    have haU : a ≤ CA * TMA.Dsc T := by
      have h1 := (abs_le.mp hba).2
      have h2 : κ * G * TMA.Dsc T ≤ |κ * G| * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hD
      rw [hCA]
      linarith
    have hbU : b ≤ ε * η * TMA.Dsc T := by
      have h1 := (abs_le.mp hbb).2
      have h2 : κ * Pk₂ * TMA.Dsc T ≤ κ * (2 * C * δ) * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPk hκ0) hD
      have h3 : κ * (2 * C * δ) * TMA.Dsc T ≤ ε * η / 2 * TMA.Dsc T := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        have : κ * (2 * C * δ) = κ * (2 * C) * δ := by ring
        rw [this]
        exact hδ2
      linarith
    have hv₂U : |v₂| ≤ ε / 2 * TMA.Dsc T := by
      have h1 : η * a ≤ ε / 4 * TMA.Dsc T := by
        have := mul_le_mul_of_nonneg_left haU hη0.le
        rw [← mul_assoc, hηCA] at this
        exact this
      have h2 : b / (4 * η) ≤ ε / 4 * TMA.Dsc T := by
        rw [div_le_iff₀ (by positivity)]
        have : ε / 4 * TMA.Dsc T * (4 * η) = ε * η * TMA.Dsc T := by ring
        rw [this]
        exact hbU
      linarith
    have hcU : |κ * (c₁ - c) * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hD, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc κ * |c - c₁| ≤ κ * (MD * δ) := mul_le_mul_of_nonneg_left hcc hκ0
        _ = κ * MD * δ := by ring
        _ ≤ ε / 4 := hδ1
    have e1 : v₁ + v₂ - w.kap1 * c * TMA.Dsc T =
        (v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂ + κ * (c₁ - c) * TMA.Dsc T := by
      rw [hκ]; ring
    show |v₁ + v₂ - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e1]
    have := abs_add_le ((v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂) (κ * (c₁ - c) * TMA.Dsc T)
    have := abs_add_le (v₁ - w.kap1 * c₁ * TMA.Dsc T) v₂
    have hb₁' : |v₁ - w.kap1 * c₁ * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := hb₁
    linarith

end Distinct67.WPD
end
end Src_Distinct67_WPD_Xu_Main

section Src_Distinct67_WPD_Delta_Coef

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.DeltaAux

open Distinct67

theorem sort_getD (s : Finset ℕ) {k : ℕ} (h : s.card = k) (i : Fin k) :
    (s.sort (· ≤ ·)).getD i 0 = s.orderEmbOfFin h i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Finset.length_sort, h]; exact i.2),
    Option.getD_some, Finset.orderEmbOfFin_apply]
  rfl

theorem image_orderEmbOfFin (s : Finset ℕ) {k : ℕ} (h : s.card = k) :
    Finset.univ.image (s.orderEmbOfFin h) = s := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

theorem exists_tuple {n d : ℕ} (hsq : Squarefree n) (hc : n.primeFactors.card = d) :
    ∃ p : Fin d → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ ∏ i, p i = n := by
  refine ⟨n.primeFactors.orderEmbOfFin hc, (n.primeFactors.orderEmbOfFin hc).strictMono,
    fun i => Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ hc i), ?_⟩
  rw [WPB.MB.prod_eq_prod_image (n.primeFactors.orderEmbOfFin hc).injective, image_orderEmbOfFin,
    Nat.prod_primeFactors_of_squarefree hsq]

theorem kernCoef_tuple {r : ℕ} (K : (Fin r → ℝ) → ℝ) (T : ℝ) {p : Fin r → ℕ} (hp : StrictMono p)
    (hpr : ∀ i, (p i).Prime) :
    kernCoef r K T (∏ i, p i) = (∏ i, un T (p i)) * K (fun i => un T (p i)) := by
  have hsq := WPB.MB.squarefree_prod_tuple hp.injective hpr
  have hc := WPB.MB.card_primeFactors_prod_tuple hp.injective hpr
  have hpf := WPB.MB.primeFactors_prod_tuple hp.injective hpr
  have hfs : ∀ x, p x ∈ (∏ i, p i).primeFactors := fun x => by
    rw [hpf]; exact Finset.mem_image_of_mem p (Finset.mem_univ x)
  have hu := Finset.orderEmbOfFin_unique hc hfs hp
  have harg : (fun i : Fin r => un T (((∏ i, p i).primeFactors.sort (· ≤ ·)).getD i 0)) =
      fun i => un T (p i) := by
    funext i
    rw [sort_getD _ hc i, ← hu]
  have hprod : ∏ q ∈ (∏ i, p i).primeFactors, un T q = ∏ i, un T (p i) := by
    rw [hpf, Finset.prod_image (fun i _ j _ h => hp.injective h)]
  unfold kernCoef
  rw [if_pos ⟨hsq, hc⟩, harg, hprod]

theorem kernCoef_tuple_ne {d r : ℕ} (hdr : d ≠ r) (K : (Fin d → ℝ) → ℝ) (T : ℝ) {p : Fin r → ℕ}
    (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) : kernCoef d K T (∏ i, p i) = 0 := by
  unfold kernCoef
  rw [if_neg]
  rintro ⟨-, hc⟩
  rw [WPB.MB.card_primeFactors_prod_tuple hp.injective hpr] at hc
  exact hdr hc.symm

theorem card_of_kernCoef_ne_zero {d : ℕ} {K : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d K T n ≠ 0) :
    Squarefree n ∧ n.primeFactors.card = d := by
  unfold kernCoef at h
  split_ifs at h with hn
  · exact hn
  · exact absurd rfl h

theorem kernCoef_ne_zero {d : ℕ} {K : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d K T n ≠ 0) :
    ∃ p : Fin d → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ ∏ i, p i = n ∧ K (fun i => un T (p i)) ≠ 0 := by
  obtain ⟨hsq, hc⟩ := card_of_kernCoef_ne_zero h
  obtain ⟨p, hp, hpr, hprod⟩ := exists_tuple hsq hc
  refine ⟨p, hp, hpr, hprod, fun hK => h ?_⟩
  rw [← hprod, kernCoef_tuple K T hp hpr, hK, mul_zero]

theorem abs_kernCoef_le {d : ℕ} {K : (Fin d → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |K u| ≤ B) {T : ℝ}
    (hT : 1 < T) (n : ℕ) : |kernCoef d K T n| ≤ B * ∏ p ∈ n.primeFactors, un T p := by
  have hP : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p _ => WPB.WE.un_nonneg hT p
  unfold kernCoef
  split_ifs
  · rw [abs_mul, abs_of_nonneg hP, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) hP
  · simpa using mul_nonneg hB0 hP

theorem kernCoef_supp {d : ℕ} {K : (Fin d → ℝ) → ℝ} {h : ℝ} (hK : ∀ u, K u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d K T n ≠ 0) : 1 ≤ n ∧ n ≤ ⌊T ^ h⌋₊ := by
  obtain ⟨p, hp, hpr, rfl, hKp⟩ := kernCoef_ne_zero hn
  have hpos := WPB.MB.prod_tuple_pos hpr
  refine ⟨hpos, Nat.le_floor ?_⟩
  have hs := hK _ hKp
  rw [WPB.WK.sum_un T p hpr] at hs
  have hlogT := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hpos
  rw [div_le_iff₀ hlogT] at hs
  calc ((∏ i, p i : ℕ) : ℝ) = Real.exp (Real.log ((∏ i, p i : ℕ) : ℝ)) := (Real.exp_log hn0).symm
    _ ≤ Real.exp (h * Real.log T) := Real.exp_le_exp.mpr hs
    _ = T ^ h := by rw [Real.rpow_def_of_pos hT0, mul_comm]

def csharp (ψ : ℝ) (A : Word) (T : ℝ) (n : ℕ) : ℝ :=
  WPB.wordAF ψ T A n -
    ∑ r ∈ Finset.range (WPB.wordDeg A + 1), kernCoef r ((A.kern.dilate ψ).f r) T n

def sharpPoly (ψ : ℝ) (A : Word) : DPoly := ⟨csharp ψ A, ψ * A.len⟩

theorem sharp_hasKernel {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (A : Word) (hA : A.Regular) (hl : A.len ≤ 1) :
    (sharpPoly ψ A).HasKernel 0 (WPB.wordDeg A) where
  deg := fun _ _ _ => rfl
  klen := fun _ _ h => absurd rfl h
  k1 := by
    intro T n hn
    change csharp ψ A T n ≠ 0 at hn
    unfold csharp at hn
    by_cases hw : WPB.wordAF ψ T A n = 0
    · rw [hw, zero_sub, neg_ne_zero] at hn
      obtain ⟨r, hr, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [(card_of_kernCoef_ne_zero hk).2]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    · exact WPB.wordAF_primeFactors ψ T A n hw
  k2 := by
    obtain ⟨C, hC⟩ := WPB.wordAF_bound ψ hψ hψ1 A hA hl
    have hreg := WPB.word_kern_dilate_regular ψ hψ A hA
    choose B hB using fun r => (hreg.reg r).bdd
    refine ⟨C + ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |B r|, fun T hT n => ?_⟩
    change |csharp ψ A T n| ≤ _
    unfold csharp
    calc |WPB.wordAF ψ T A n - ∑ r ∈ Finset.range (WPB.wordDeg A + 1), kernCoef r ((A.kern.dilate ψ).f r) T n|
        ≤ |WPB.wordAF ψ T A n| +
            ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |kernCoef r ((A.kern.dilate ψ).f r) T n| :=
          (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ C * ∏ p ∈ n.primeFactors, un T p +
            ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |B r| * ∏ p ∈ n.primeFactors, un T p :=
          add_le_add (hC T hT n) (Finset.sum_le_sum fun r _ =>
            abs_kernCoef_le (abs_nonneg _) (fun u => (hB r u).trans (le_abs_self _)) hT n)
      _ = _ := by rw [← Finset.sum_mul, add_mul]
  k3 := by
    intro T hT r p hp hpr
    change csharp ψ A T (∏ i, p i) = (∏ i, un T (p i)) * (0 : Kern).f r _
    rw [Kern.zero_f, mul_zero]
    unfold csharp
    rw [WPB.wordAF_k3 ψ hψ A hA T hT r p hp hpr]
    by_cases hr : r ≤ WPB.wordDeg A
    · rw [Finset.sum_eq_single r]
      · rw [kernCoef_tuple _ T hp hpr, sub_self]
      · intro b _ hb
        exact kernCoef_tuple_ne hb _ T hp hpr
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · have h0 : (A.kern.dilate ψ).f r (fun i => un T (p i)) = 0 := WPB.word_kern_deg ψ A r (by omega) _
      rw [h0, mul_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun b hb =>
        kernCoef_tuple_ne (by have := Finset.mem_range.mp hb; omega) _ T hp hpr

theorem eval_decomp {ψ T : ℝ} (hT : 1 < T) (hψ : 0 < ψ) (A : Word) (hA : A.Regular) (z : ℂ) :
    A.eval ψ T z = ∑ r ∈ Finset.range (WPB.wordDeg A + 1), Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z +
      (sharpPoly ψ A).eval T z := by
  rw [WPB.word_eval_eq ψ T hT A z]
  have hX : ∀ r, Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * A.len)⌋₊,
        ((kernCoef r ((A.kern.dilate ψ).f r) T n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
    intro r
    unfold Xpoly
    refine tsum_eq_sum fun n hn => ?_
    by_cases h : kernCoef r ((A.kern.dilate ψ).f r) T n = 0
    · simp [h]
    · exact absurd (Finset.mem_Icc.mpr
        (kernCoef_supp (fun u hu => WPB.word_kern_lenLE ψ hψ A hA r u hu) hT h)) hn
  simp only [hX, DPoly.eval, sharpPoly, csharp]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul]
  push_cast
  ring

end Distinct67.WPD.DeltaAux
end
end Src_Distinct67_WPD_Delta_Coef

section Src_Distinct67_WPD_Delta_Moments

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD.DeltaAux

open Distinct67

theorem momentLimit_congr_ev {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {c : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, ∀ z, f T z = g T z) (hf : MomentLimit w f c) : MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε, h] with T ⟨v, hv, hb⟩ hT
  exact ⟨v, by simpa only [hT] using hv, hb⟩

theorem re_mul_star_self (x : ℂ) : (x * star x).re = ‖x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem cross_zero (w : TMA.HeightWeight) {f g : ℝ → ℂ → ℂ} {G : ℝ}
    (hf : MomentLimit w (fun T z => (f T z * star (f T z)).re) G)
    (hg : MomentLimit w (fun T z => (g T z * star (g T z)).re) 0) :
    MomentLimit w (fun T z => (f T z * star (g T z)).re) 0 := by
  intro ε hε
  set M := |w.kap1 * G| + 1 with hM
  have hM0 : 0 < M := by positivity
  set η := ε / (2 * M) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hf 1 one_pos, hg (2 * ε * η) (by positivity), eventually_ge_atTop (1 : ℝ)]
    with T ⟨A, hA, hAb⟩ ⟨B, hB, hBb⟩ hT
  have hA' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * ‖f T z‖ ^ 2) A := by
    simpa only [re_mul_star_self] using hA
  have hB' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * ‖g T z‖ ^ 2) B := by
    simpa only [re_mul_star_self] using hB
  have hwt : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  obtain ⟨v, hv, hvb⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z) (f := fun z => f T z)
    (g := fun z => g T z) hwt hη0 hA' hB'
  refine ⟨v, hv, ?_⟩
  have hD := dsc_nonneg_of_one_le hT
  rw [mul_zero, zero_mul, sub_zero]
  have hA2 : A ≤ M * TMA.Dsc T := by
    have h1 := (abs_le.mp hAb).2
    have h2 : w.kap1 * G * TMA.Dsc T ≤ |w.kap1 * G| * TMA.Dsc T :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hD
    rw [hM]
    linarith
  have hB2 : B ≤ 2 * ε * η * TMA.Dsc T := by
    have h1 := (abs_le.mp hBb).2
    simp only [mul_zero, zero_mul, sub_zero] at h1
    exact h1
  calc |v| ≤ η * A + B / (4 * η) := hvb
    _ ≤ η * (M * TMA.Dsc T) + 2 * ε * η * TMA.Dsc T / (4 * η) := by gcongr
    _ = ε * TMA.Dsc T := by
        rw [hη]
        field_simp
        ring

theorem limit_of_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) {L : ℝ}
    (hL : Tendsto (fun T => MM T (molCoef P θ T) (a T)) atTop (nhds L)) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (a T) z)).re) L := by
  intro ε hε
  have hk : 0 < |w.kap1| + 1 := by positivity
  filter_upwards [mixed_general_c hRH w P hP hθ hθ' hh hh' R M a ha (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hL (ε / 2 / (|w.kap1| + 1)) (by positivity), eventually_ge_atTop (1 : ℝ)]
    with T ⟨v, hv, hvb⟩ hT1 hT
  refine ⟨v.re, ?_, ?_⟩
  · simpa only [Complex.re_ofReal_mul] using Complex.hasSum_re hv
  · have hD := dsc_nonneg_of_one_le hT
    set X := MM T (molCoef P θ T) (a T) with hX
    have h1 : |v.re - w.kap1 * X * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * X * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hvb
    have hXL : |X - L| ≤ ε / 2 / (|w.kap1| + 1) := by
      rw [Real.dist_eq] at hT1
      exact hT1.le
    have h2 : |w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      rw [show w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T = w.kap1 * (X - L) * TMA.Dsc T by ring,
        abs_mul, abs_mul, abs_of_nonneg hD]
      apply mul_le_mul_of_nonneg_right _ hD
      calc |w.kap1| * |X - L| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hXL (abs_nonneg _) hk.le
        _ = ε / 2 := by field_simp
    calc |v.re - w.kap1 * L * TMA.Dsc T|
        = |(v.re - w.kap1 * X * TMA.Dsc T) + (w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T)| := by
          ring_nf
      _ ≤ |v.re - w.kap1 * X * TMA.Dsc T| + |w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T| :=
          abs_add_le _ _
      _ ≤ ε / 2 * TMA.Dsc T + ε / 2 * TMA.Dsc T := add_le_add h1 h2
      _ = ε * TMA.Dsc T := by ring

theorem kernCoef_zero_eq (K : (Fin 0 → ℝ) → ℝ) (T : ℝ) (n : ℕ) :
    kernCoef 0 K T n = if n = 1 then K 0 else 0 := by
  unfold kernCoef
  by_cases hn : n = 1
  · subst hn
    rw [if_pos ⟨squarefree_one, by simp⟩, if_pos rfl]
    simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
    congr 1
    funext i
    exact i.elim0
  · rw [if_neg hn, if_neg]
    rintro ⟨hsq, hc⟩
    rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h0 | h1
    · exact not_squarefree_zero (h0 ▸ hsq)
    · exact hn h1

theorem condN_const (K : (Fin 0 → ℝ) → ℝ) {h : ℝ} (hh : 0 < h) {T : ℝ} (hT : 1 < T) :
    CondN h 0 |K 0| T (kernCoef 0 K T) where
  supp := by
    intro n hn
    rw [kernCoef_zero_eq] at hn
    split_ifs at hn with h1
    · subst h1
      refine ⟨le_rfl, ?_, by simp⟩
      simpa using Real.one_le_rpow hT.le hh.le
    · exact absurd rfl hn
  bdd := by
    intro n
    have hP : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p _ => WPB.WE.un_nonneg hT p
    rw [kernCoef_zero_eq]
    split_ifs with h1
    · subst h1
      simp
    · simpa using mul_nonneg (abs_nonneg (K 0)) hP
  bv := by
    intro m hm
    refine ⟨fun _ => 0, fun t _ => by simp, ?_, fun p hp _ => ?_⟩
    · rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]
      exact zero_le
    · rw [kernCoef_zero_eq, if_neg, mul_zero]
      intro h1
      have := Nat.eq_one_of_mul_eq_one_right h1
      exact hp.one_lt.ne' this

theorem const_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (K : (Fin 0 → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef 0 K T) z)).re)
      (((0 : ℕ).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin 0 → ℝ), K u * Dd P θ 0 u) := by
  refine limit_of_mixed hRH w P hP hθ hθ' (h := 1 / 2) (by norm_num) (by norm_num) 0 |K 0|
    (fun T => kernCoef 0 K T) ?_ (mm_mertens P hP hθ 0 K hK hKs)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact condN_const K (by norm_num) hT

end Distinct67.WPD.DeltaAux
end
end Src_Distinct67_WPD_Delta_Moments

section Src_Distinct67_WPD_Delta_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

theorem delta_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern) := by
  set R := WPB.wordDeg A with hR
  have hreg := WPB.word_kern_dilate_regular ψ hψ A hA

  have hterm : ∀ r ∈ Finset.range (R + 1), MomentLimit w.toHeightWeight
      (fun T z => (detector P θ T z * star (Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z)).re)
      ((r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd P θ r u) := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact DeltaAux.const_limit hRH w P hP hθ hθ' _ (hreg.reg 0) (hreg.symm 0)
    · refine xu_mixed hRH w P hP hθ hθ' hψ hψ1 r hr _ (hreg.reg r) (hreg.symm r) fun u hu => ?_
      have h1 := WPB.word_kern_lenLE ψ hψ A hA r u hu
      have h2 : ψ * A.len ≤ ψ := by nlinarith
      linarith

  have hk := DeltaAux.sharp_hasKernel hψ hψ1.le A hA hlA
  have hlen : (DeltaAux.sharpPoly ψ A).len < 1 := by
    show ψ * A.len < 1
    nlinarith
  have hsq := mean_value_b hRH w.toHeightWeight (DeltaAux.sharpPoly ψ A) (DeltaAux.sharpPoly ψ A) 0 0 R R hk hk
    Kern.regular_zero Kern.regular_zero hlen hlen
  rw [pairing_zero_left] at hsq
  have hsharp := DeltaAux.cross_zero w.toHeightWeight (detector_gram hRH w P P hP hP hθ hθ') hsq
  have hsum := (MomentLimit.sum (Finset.range (R + 1)) hterm).add hsharp

  have hDelta : Delta P θ ψ A.kern = (∑ r ∈ Finset.range (R + 1),
      (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd P θ r u) + 0 := by
    rw [add_zero]
    unfold Delta
    refine tsum_eq_sum fun r hr => ?_
    have hr' : R < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [WPB.word_kern_deg ψ A r hr']
  rw [hDelta]
  refine DeltaAux.momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [DeltaAux.eval_decomp hT hψ A hA z, star_add, star_sum, mul_add, Finset.mul_sum, Complex.add_re,
    Complex.re_sum]

end Distinct67.WPD
end
end Src_Distinct67_WPD_Delta_Main

section Src_Distinct67_Mixed

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

def varpi (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * Real.log d

def ckn (T : ℝ) (k n : ℕ) : ℝ :=
  let k' := k / Nat.gcd k n
  let n' := n / Nat.gcd k n
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0

def MM (T : ℝ) (x a : ℕ → ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ 2 * ∑' k : ℕ, ∑' n : ℕ, x k * a n / n * ckn T k n

def Xpoly (a : ℕ → ℝ) (s : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)

structure CondN (h : ℝ) (R : ℕ) (M T : ℝ) (a : ℕ → ℝ) : Prop where

  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card ≤ R

  bdd : ∀ n, |a n| ≤ M * ∏ p ∈ n.primeFactors, un T p

  bv : ∀ m, 1 ≤ m → ∃ wm : ℝ → ℝ, (∀ t, 0 ≤ t → |wm t| ≤ M) ∧
    eVariationOn wm (Set.Ici 0) ≤ ENNReal.ofReal M ∧
    ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * wm (un T p)

def molCoef (P : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k)

def kernCoef (d : ℕ) (K : (Fin d → ℝ) → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ n.primeFactors.card = d then
    (∏ p ∈ n.primeFactors, un T p) * K (fun i => un T ((n.primeFactors.sort (· ≤ ·)).getD i 0))
  else 0

theorem mixed_general_c (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T :=
  WPD.mixed_general_c hRH w P hP hθ hθ' hh hh' R M a (ha.mono fun _ hT => ⟨hT.supp, hT.bdd, hT.bv⟩)

theorem mm_mertens (P : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (molCoef P θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u)) :=
  WPD.mm_mertens P hP hθ d K hK hKs

theorem xu_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (d : ℕ) (hd : 1 ≤ d)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u) :=
  WPD.xu_mixed hRH w P hP hθ hθ' hψ hψ1 d hd K hK hKs hKψ

theorem delta_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern) :=
  WPD.delta_limit hRH w P hP hθ hθ' hψ hψ1 A hA hlA

end Distinct67
end
end Src_Distinct67_Mixed

section Src_Distinct67_Inputs

open MeasureTheory Filter
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

structure Inputs : Prop where

  mass : ∀ w : TMA.HeightWeight, MomentLimit w (fun _ _ => 1) 1

  word_mean : ∀ (w : TMA.HeightWeight) {ψ : ℝ}, 0 < ψ → ψ < 1 → ∀ A C : Word, A.Regular → C.Regular →
    A.len ≤ 1 → C.len ≤ 1 →
    MomentLimit w (fun T z => (A.eval ψ T z * star (C.eval ψ T z)).re)
      (pairing (A.kern.dilate ψ) (C.kern.dilate ψ))

  detector_gram : ∀ (w : BHB.Weight) (P R : Polynomial ℝ), P.eval 0 = 0 → R.eval 0 = 0 →
    ∀ {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re) (Dgram P R θ)

  mixed : ∀ (w : BHB.Weight) (P : Polynomial ℝ), P.eval 0 = 0 →
    ∀ {θ ψ : ℝ}, 0 < θ → θ < 1 / 2 → 0 < ψ → ψ < 1 → ∀ A : Word, A.Regular → A.len ≤ 1 →
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern)

  loc : ∀ (w : TMA.HeightWeight) {ν : ℕ} (W : Fin ν → Window) {ψ : ℝ}, 0 < ψ → ψ < 1 →
    ∀ {nL : ℕ} (L : Fin nL → Letter), (∀ i, (L i).Regular) →
    ∀ (ι : Type) [Fintype ι] (x : ι → Loc nL), (∀ i, lpLenLE L (x i).p 1) →
    ∀ (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ), H.PosSemidef →
    ∀ (μ : ℕ) (χ : ℕ → ℝ), (∀ m, 0 ≤ χ m ∧ χ m ≤ 1) → (∀ m, m < μ → χ m = 0) →
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)

  weight : ∀ ε > 0, ∃ w : BHB.Weight, w.kap1 ≤ 1 + ε

theorem inputs_of_RH (hRH : RiemannHypothesis) : Inputs where
  mass w := by
    intro ε hε
    filter_upwards [Distinct855.mass hRH w ε hε] with T ⟨v, hv, hb⟩
    exact ⟨v, by simpa using hv, hb⟩
  word_mean w _ hψ hψ1 A C hA hC hlA hlC := word_mean hRH w hψ hψ1 A C hA hC hlA hlC
  detector_gram w P R hP hR _ hθ hθ' := detector_gram hRH w P R hP hR hθ hθ'
  mixed w P hP _ _ hθ hθ' hψ hψ1 A hA hlA := delta_limit hRH w P hP hθ hθ' hψ hψ1 A hA hlA
  loc w _ W _ hψ hψ1 _ L hL ι _ x hx H hH μ χ hχ hχμ :=
    loc_smooth hRH w W hψ hψ1 L hL ι x hx H hH μ χ hχ hχμ
  weight ε hε := by
    obtain ⟨w, hw, -⟩ := (BHB.inputs_of_RH hRH).weight ε hε
    exact ⟨w, hw⟩

end Distinct67
end
end Src_Distinct67_Inputs

section Src_Distinct67_Algebra

open MeasureTheory Filter
open scoped BigOperators Real ComplexOrder Matrix

noncomputable section

namespace Distinct67

section Finite

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

theorem cert_pointwise {m : ℕ} (hm : 1 ≤ m) (q F : ℝ) (S R e : Fin 3 → ℝ)
    (hS : ∀ c, classInd c m = 1 → -e c ≤ S c)
    (hid : q + S 0 = 1 + F + R 0 ∧ S 1 = 1 / 2 + F + R 1 ∧ S 2 = F + R 2) :
    classInd 0 m * q - F - (∑ c, classInd c m * R c) - (∑ c, classInd c m * e c) ≤ 1 / (m : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := hid
  simp only [Fin.sum_univ_three]
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m
    · have := hS 0 (by simp [classInd])
      simp [classInd]
      linarith
    · have := hS 1 (by simp [classInd])
      simp [classInd]
      linarith
  · have := hS 2 (by simp [classInd, h])
    have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    simp [classInd, h, show m ≠ 1 by omega, show m ≠ 2 by omega]
    linarith

end Finite

end Distinct67
end
end Src_Distinct67_Algebra

section Src_Distinct67_Unweight

open Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

theorem dsc_pos {T : ℝ} (hT : 1 < T) : 0 < TMA.Dsc T := by
  unfold TMA.Dsc
  have := Real.log_pos hT
  have : (0 : ℝ) < T := by linarith
  positivity

theorem DistinctBound.mono {κ κ' : ℝ} (h : DistinctBound κ) (hκ : κ' ≤ κ) : DistinctBound κ' := by
  intro η hη
  obtain ⟨w, hw⟩ := h η hη
  refine ⟨w, ?_⟩
  filter_upwards [hw, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hle⟩ hT
  refine ⟨v, hv, hle.trans ?_⟩
  have hD : 0 ≤ TMA.Dsc T := (dsc_pos hT).le
  nlinarith

theorem DistinctBound.of_lt {κ : ℝ} (h : ∀ κ' < κ, DistinctBound κ') : DistinctBound κ := by
  intro η hη
  obtain ⟨w, hw⟩ := h (κ - η / 2) (by linarith) (η / 2) (by linarith)
  refine ⟨w, ?_⟩
  filter_upwards [hw, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hle⟩ hT
  refine ⟨v, hv, hle.trans ?_⟩
  have hD : 0 ≤ TMA.Dsc T := (dsc_pos hT).le
  nlinarith

theorem sharp_eq (T : ℝ) :
    FejerBands.sharp T (fun z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) =
      (Zeta23.Ncount T (2 * T) : ℝ) - (Zeta23.Ndist T (2 * T) : ℝ) := by
  unfold FejerBands.sharp
  rw [ThirdMoment.Ncount_eq, ThirdMoment.Ndist_eq, Finset.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hm := ThirdMoment.one_le_mult_of_mem hz
  have hm' : (Zeta23.zeroMult z : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast hm
    linarith
  field_simp
  push_cast
  ring

theorem one_sub_inv_nonneg (z : ℂ) : 0 ≤ 1 - 1 / (Zeta23.zeroMult z : ℝ) := by
  rcases Nat.eq_zero_or_pos (Zeta23.zeroMult z) with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast h
    have : 1 / (Zeta23.zeroMult z : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith

theorem eventually_of_bound {κ : ℝ} (h : DistinctBound κ) {κ' : ℝ} (hκ' : κ' < κ) :
    ∀ᶠ T : ℝ in atTop, κ' * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.Ndist T (2 * T) : ℝ) := by
  set η : ℝ := min 1 ((κ - κ') / (3 + |κ|)) with hηdef
  have hA : 0 < 3 + |κ| := by positivity
  have hη : 0 < η := lt_min one_pos (div_pos (by linarith) hA)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (3 + |κ|) ≤ κ - κ' := by
    have := min_le_right 1 ((κ - κ') / (3 + |κ|))
    rw [← hηdef] at this
    calc η * (3 + |κ|) ≤ (κ - κ') / (3 + |κ|) * (3 + |κ|) := mul_le_mul_of_nonneg_right this hA.le
      _ = κ - κ' := div_mul_cancel₀ _ hA.ne'
  obtain ⟨w, hw⟩ := h η hη
  obtain ⟨T₀, hT₀⟩ := BHB.Final.Dsc_le_Ncount hη
  filter_upwards [hw, eventually_ge_atTop T₀, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hle⟩ hT0 hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hs := PrimeVariance.sharp_majorized w hTpos (fun z => 1 - 1 / (Zeta23.zeroMult z : ℝ))
    (fun z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) one_sub_inv_nonneg (fun _ => le_rfl) hv
  rw [sharp_eq] at hs
  have hN := hT₀ T hT0
  have hD : 0 < TMA.Dsc T := dsc_pos hT
  have hsharp0 : 0 ≤ (Zeta23.Ncount T (2 * T) : ℝ) - (Zeta23.Ndist T (2 * T) : ℝ) := by
    rw [← sharp_eq]
    unfold FejerBands.sharp
    exact Finset.sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (one_sub_inv_nonneg z)
  set N : ℝ := (Zeta23.Ncount T (2 * T) : ℝ)
  set Nd : ℝ := (Zeta23.Ndist T (2 * T) : ℝ)
  set D : ℝ := TMA.Dsc T
  have hc : 0 ≤ 1 - κ + η := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have : (1 - κ + η) * D < 0 := mul_neg_of_neg_of_pos hneg hD
    linarith
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : N - Nd ≤ (1 - κ + η) * ((1 + η) * N) :=
    hs.trans (hle.trans (mul_le_mul_of_nonneg_left hN hc))
  have h2 : (1 - κ + η) * (1 + η) ≤ 1 - κ' := by
    have hk : -κ ≤ |κ| := neg_le_abs κ
    nlinarith
  have h3 : (1 - κ + η) * ((1 + η) * N) ≤ (1 - κ') * N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hN0
  linarith

theorem record_of_bound (hRH : RiemannHypothesis) {κ : ℝ} (h : DistinctBound κ) :
    ShortProbe.Dyadic κ ∧ ShortProbe.Cumulative κ := by
  have key : ∀ κ' < κ, ∀ᶠ T : ℝ in atTop, κ' * MultiplicityProbe.count T ≤ (Zeta23.N0star T (2 * T) : ℝ) := by
    intro κ' hκ'
    filter_upwards [eventually_of_bound h hκ'] with T hT
    rw [(Zeta23.RH_implies_all_on_line hRH T (2 * T)).2]
    exact hT
  constructor
  · intro ε hε
    exact eventually_atTop.mp (key (κ - ε) (by linarith))
  · intro ε hε
    have hc := (ShortProbe.intervals (key (κ - ε / 2) (by linarith))).2 (ε / 2) (half_pos hε)
    obtain ⟨T₀, hT₀⟩ := hc
    refine ⟨T₀, fun T hT => ?_⟩
    have := hT₀ T hT
    have he : κ - ε / 2 - ε / 2 = κ - ε := by ring
    rw [he] at this
    exact this

end Distinct67
end
end Src_Distinct67_Unweight

section Src_Distinct67_WPE_Avg

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67

abbrev Zc := Zeta23.zetaZeroConfig.carrier

theorem one_le_zeroMult (z : Zc) : 1 ≤ Zeta23.zeroMult z := Zeta23.zetaZeroConfig.one_le_mult z z.2

theorem cw_nonneg (w : TMA.HeightWeight) (T : ℝ) (z : ℂ) : 0 ≤ TMA.cw w.h T z :=
  mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

theorem kap1_ge_one (w : TMA.HeightWeight) : 1 ≤ w.kap1 := by
  unfold TMA.HeightWeight.kap1
  have h1 : ∫ x in Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ ∫ x in Set.Icc (1 : ℝ) 2, w.h x :=
    setIntegral_mono_on (integrableOn_const (by simp)) w.h_int.integrableOn measurableSet_Icc
      (fun x hx => w.h_ge_one x hx.1 hx.2)
  have h2 : ∫ x in Set.Icc (1 : ℝ) 2, w.h x ≤ ∫ x, w.h x :=
    setIntegral_le_integral w.h_int (Eventually.of_forall w.h_nonneg)
  have h3 : ∫ x in Set.Icc (1 : ℝ) 2, (1 : ℝ) = 1 := by
    simp [Real.volume_Icc]
    norm_num
  linarith

theorem kap1_pos (w : TMA.HeightWeight) : 0 < w.kap1 := lt_of_lt_of_le one_pos (kap1_ge_one w)

def avg (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) (T : ℝ) : ℝ :=
  (∑' z : Zc, TMA.cw w.h T z * f T z) / TMA.Dsc T

theorem avg_mul_dsc {w : TMA.HeightWeight} {f : ℝ → ℂ → ℝ} {T : ℝ} (hT : 1 < T) :
    avg w f T * TMA.Dsc T = ∑' z : Zc, TMA.cw w.h T z * f T z := by
  have := (dsc_pos hT).ne'
  unfold avg; field_simp

namespace MomentLimit

variable {w : TMA.HeightWeight} {f : ℝ → ℂ → ℝ} {c : ℝ}

theorem eventually_summable (h : MomentLimit w f c) :
    ∀ᶠ T : ℝ in atTop, Summable (fun z : Zc => TMA.cw w.h T z * f T z) := by
  filter_upwards [h 1 one_pos] with T ⟨v, hv, _⟩ using hv.summable

theorem tendsto (h : MomentLimit w f c) : Tendsto (avg w f) atTop (𝓝 (w.kap1 * c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  have hD := dsc_pos hT
  rw [Real.dist_eq]
  unfold avg
  rw [hv.tsum_eq]
  have : v / TMA.Dsc T - w.kap1 * c = (v - w.kap1 * c * TMA.Dsc T) / TMA.Dsc T := by
    field_simp
  rw [this, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
  nlinarith

end MomentLimit

namespace MomentNonneg

variable {w : TMA.HeightWeight} {f : ℝ → ℂ → ℝ}

theorem eventually_summable (h : MomentNonneg w f) :
    ∀ᶠ T : ℝ in atTop, Summable (fun z : Zc => TMA.cw w.h T z * f T z) := by
  filter_upwards [h 1 one_pos] with T ⟨v, hv, _⟩ using hv.summable

theorem eventually_ge (h : MomentNonneg w f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, -ε ≤ avg w f T := by
  filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  have hD := dsc_pos hT
  unfold avg
  rw [hv.tsum_eq, le_div_iff₀ hD]
  linarith

end MomentNonneg

theorem le_sqrt_mul_of_forall {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ≤ Real.sqrt (A * B) := by
  rcases hA.lt_or_eq with hA' | hA'
  · rcases hB.lt_or_eq with hB' | hB'
    · have hsA := Real.sqrt_pos.mpr hA'
      have hsB := Real.sqrt_pos.mpr hB'
      have hh := h (Real.sqrt B / Real.sqrt A) (div_pos hsB hsA)
      have e1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
        field_simp
        rw [Real.sq_sqrt hA]
      have e2 : B / (Real.sqrt B / Real.sqrt A) = Real.sqrt A * Real.sqrt B := by
        field_simp
        rw [Real.sq_sqrt hB]
      rw [e1, e2] at hh
      rw [Real.sqrt_mul hA]
      linarith
    · subst hB'
      simp only [mul_zero, Real.sqrt_zero]
      by_contra hX
      push_neg at hX
      have := h (X / A) (div_pos hX hA')
      have e : X / A * A = X := by field_simp
      rw [e] at this
      simp at this
      linarith
  · subst hA'
    simp only [zero_mul, Real.sqrt_zero]
    by_contra hX
    push_neg at hX
    rcases hB.lt_or_eq with hB' | hB'
    · have := h (B / X) (div_pos hB' hX)
      have e : B / (B / X) = X := by field_simp
      rw [e] at this
      simp at this
      linarith
    · subst hB'
      have := h 1 one_pos
      simp at this
      linarith

theorem tsum_weighted_cs {ι : Type*} {p x y : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hx : Summable fun i => p i * x i ^ 2) (hy : Summable fun i => p i * y i ^ 2) :
    Summable (fun i => p i * |x i * y i|) ∧
      ∑' i, p i * |x i * y i| ≤ Real.sqrt ((∑' i, p i * x i ^ 2) * ∑' i, p i * y i ^ 2) := by
  have hamgm : ∀ t : ℝ, 0 < t → ∀ i, p i * |x i * y i| ≤ (t * (p i * x i ^ 2) + p i * y i ^ 2 / t) / 2 := by
    intro t ht i
    have h1 : 2 * |x i * y i| ≤ t * x i ^ 2 + y i ^ 2 / t := by
      have e : t * (t * x i ^ 2 + y i ^ 2 / t) = (t * |x i|) ^ 2 + |y i| ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
        field_simp
      have key : t * (2 * |x i * y i|) ≤ t * (t * x i ^ 2 + y i ^ 2 / t) := by
        rw [e, abs_mul]
        nlinarith [sq_nonneg (t * |x i| - |y i|)]
      exact le_of_mul_le_mul_left key ht
    have := mul_le_mul_of_nonneg_left h1 (hp i)
    have e : (t * (p i * x i ^ 2) + p i * y i ^ 2 / t) / 2 = p i * (t * x i ^ 2 + y i ^ 2 / t) / 2 := by ring
    rw [e]
    linarith
  have hs : Summable (fun i => p i * |x i * y i|) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (abs_nonneg _)) (hamgm 1 one_pos) ?_
    exact ((hx.mul_left 1).add (hy.div_const 1)).div_const 2
  refine ⟨hs, ?_⟩
  refine le_sqrt_mul_of_forall (tsum_nonneg fun i => mul_nonneg (hp i) (sq_nonneg _))
    (tsum_nonneg fun i => mul_nonneg (hp i) (sq_nonneg _)) fun t ht => ?_
  have hg : Summable (fun i => (t * (p i * x i ^ 2) + p i * y i ^ 2 / t) / 2) :=
    ((hx.mul_left t).add (hy.div_const t)).div_const 2
  calc ∑' i, p i * |x i * y i| ≤ ∑' i, (t * (p i * x i ^ 2) + p i * y i ^ 2 / t) / 2 :=
        hs.tsum_le_tsum (hamgm t ht) hg
    _ = (t * ∑' i, p i * x i ^ 2 + (∑' i, p i * y i ^ 2) / t) / 2 := by
        rw [tsum_div_const, (hx.mul_left t).tsum_add (hy.div_const t), tsum_mul_left, tsum_div_const]

def Smb (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) (T : ℝ) : Prop :=
  Summable fun z : Zc => TMA.cw w.h T z * f T z

namespace Smb

variable {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {T : ℝ}

theorem add (hf : Smb w f T) (hg : Smb w g T) : Smb w (fun T z => f T z + g T z) T := by
  unfold Smb at *; simpa only [mul_add] using hf.add hg

theorem sub (hf : Smb w f T) (hg : Smb w g T) : Smb w (fun T z => f T z - g T z) T := by
  unfold Smb at *; simpa only [mul_sub] using hf.sub hg

theorem const_mul (c : ℝ) (hf : Smb w f T) : Smb w (fun T z => c * f T z) T := by
  unfold Smb at *; simpa only [mul_left_comm] using hf.mul_left c

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ → ℝ} (hf : ∀ i ∈ s, Smb w (f i) T) :
    Smb w (fun T z => ∑ i ∈ s, f i T z) T := by
  unfold Smb at *; simpa only [Finset.mul_sum] using summable_sum hf

end Smb

section AvgLin

variable {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {T : ℝ}

theorem avg_add (hf : Smb w f T) (hg : Smb w g T) :
    avg w (fun T z => f T z + g T z) T = avg w f T + avg w g T := by
  unfold avg; simp only [mul_add]; rw [hf.tsum_add hg, add_div]

theorem avg_sub (hf : Smb w f T) (hg : Smb w g T) :
    avg w (fun T z => f T z - g T z) T = avg w f T - avg w g T := by
  unfold avg; simp only [mul_sub]; rw [hf.tsum_sub hg, sub_div]

theorem avg_const_mul (c : ℝ) : avg w (fun T z => c * f T z) T = c * avg w f T := by
  unfold avg; simp only [mul_left_comm _ c]; rw [tsum_mul_left, mul_div_assoc]

theorem avg_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ → ℝ} (hf : ∀ i ∈ s, Smb w (f i) T) :
    avg w (fun T z => ∑ i ∈ s, f i T z) T = ∑ i ∈ s, avg w (f i) T := by
  unfold avg; simp only [Finset.mul_sum]; rw [Summable.tsum_finsetSum hf, Finset.sum_div]

theorem avg_mono (hT : 1 < T) (hf : Smb w f T) (hg : Smb w g T) (h : ∀ z : Zc, f T z ≤ g T z) :
    avg w f T ≤ avg w g T := by
  unfold avg
  exact div_le_div_of_nonneg_right
    (hf.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (h z) (cw_nonneg w T z)) hg) (dsc_pos hT).le

end AvgLin

theorem MomentLimit.sub {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {a b : ℝ} (hf : MomentLimit w f a)
    (hg : MomentLimit w g b) : MomentLimit w (fun T z => f T z - g T z) (a - b) := by
  have e : a - b = a + -1 * b := by ring
  rw [e]
  exact (hf.add (hg.const_mul (-1))).congr fun T z => by ring

end Distinct67
end
end Src_Distinct67_WPE_Avg

section Src_Distinct67_WPE_Poly

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67

namespace Word

theorem eval_add (ψ T : ℝ) (s : ℂ) (A B : Word) : (A + B).eval ψ T s = A.eval ψ T s * B.eval ψ T s := by
  simp [Word.eval, Multiset.map_add, Multiset.prod_add]

theorem eval_zero (ψ T : ℝ) (s : ℂ) : (0 : Word).eval ψ T s = 1 := by simp [Word.eval]

theorem kern_add (A B : Word) : (A + B).kern = A.kern * B.kern := by
  simp [Word.kern, Multiset.map_add, Multiset.prod_add]

theorem kern_zero : (0 : Word).kern = 1 := by simp [Word.kern]

end Word

section Mono

variable {nL : ℕ} (L : Fin nL → Letter)

theorem monoWord_add (m m' : Fin nL →₀ ℕ) : monoWord L (m + m') = monoWord L m + monoWord L m' := by
  simp [monoWord, Finsupp.toMultiset_add, Multiset.map_add]

theorem monoWord_zero : monoWord L 0 = 0 := by simp [monoWord]

theorem multiset_map_prod_toMultiset {M : Type*} [CommMonoid M] (g : Fin nL → M) (m : Fin nL →₀ ℕ) :
    (m.toMultiset.map g).prod = m.prod fun i k => g i ^ k := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    have hdisj : Disjoint (Finsupp.single i k).support f.support := by
      rw [Finsupp.support_single_ne_zero _ hk]
      simpa [Finset.disjoint_singleton_left] using hi
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.prod_add_index_of_disjoint hdisj]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]
    simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem monoWord_eval (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) :
    (monoWord L m).eval ψ T s = m.prod fun i k => (L i).eval ψ T s ^ k := by
  unfold Word.eval monoWord
  rw [Multiset.map_map]
  exact multiset_map_prod_toMultiset (fun i => (L i).eval ψ T s) m

theorem monoWord_kern (m : Fin nL →₀ ℕ) : (monoWord L m).kern = m.prod fun i k => (L i).kern ^ k := by
  unfold Word.kern monoWord
  rw [Multiset.map_map]
  exact multiset_map_prod_toMultiset (fun i => (L i).kern) m

theorem monoWord_len (m : Fin nL →₀ ℕ) : (monoWord L m).len = monoLen L m := by
  unfold Word.len monoWord monoLen
  rw [Multiset.map_map]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih]
    simp only [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem monoWord_regular (hL : ∀ i, (L i).Regular) (m : Fin nL →₀ ℕ) : (monoWord L m).Regular := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
  exact hL i

theorem lpEval_monomial (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) (c : ℝ) :
    lpEval L ψ T s (MvPolynomial.monomial m c) = (c : ℂ) * (monoWord L m).eval ψ T s := by
  rw [lpEval, MvPolynomial.aeval_monomial, monoWord_eval]
  rfl

theorem lpKern_monomial (m : Fin nL →₀ ℕ) (c : ℝ) :
    lpKern L (MvPolynomial.monomial m c) = c • (monoWord L m).kern := by
  rw [lpKern, MvPolynomial.aeval_monomial, monoWord_kern, Algebra.smul_def]

theorem lpEval_eq_sum (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) * (monoWord L m).eval ψ T s := by
  conv_lhs => rw [p.as_sum]
  rw [lpEval, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact lpEval_monomial L ψ T s m _

theorem lpKern_eq_sum (p : MvPolynomial (Fin nL) ℝ) :
    lpKern L p = ∑ m ∈ p.support, p.coeff m • (monoWord L m).kern := by
  conv_lhs => rw [p.as_sum]
  rw [lpKern, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact lpKern_monomial L m _

theorem lpEval_mul (ψ T : ℝ) (s : ℂ) (p q : MvPolynomial (Fin nL) ℝ) :
    lpEval L ψ T s (p * q) = lpEval L ψ T s p * lpEval L ψ T s q := by
  simp [lpEval, map_mul]

theorem lpKern_mul (p q : MvPolynomial (Fin nL) ℝ) : lpKern L (p * q) = lpKern L p * lpKern L q := by
  simp [lpKern, map_mul]

theorem monoLen_add (m m' : Fin nL →₀ ℕ) : monoLen L (m + m') = monoLen L m + monoLen L m' := by
  simp [monoLen, add_mul, Finset.sum_add_distrib]

theorem monoLen_zero : monoLen L 0 = 0 := by simp [monoLen]

theorem lpLenLE.mono {p : MvPolynomial (Fin nL) ℝ} {a b : ℝ} (h : lpLenLE L p a) (hab : a ≤ b) :
    lpLenLE L p b := fun m hm => (h m hm).trans hab

theorem lpLenLE.mul {p q : MvPolynomial (Fin nL) ℝ} {a b : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q b) :
    lpLenLE L (p * q) (a + b) := by
  classical
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [monoLen_add]
  exact add_le_add (hp m₁ hm₁) (hq m₂ hm₂)

end Mono

namespace Kern

theorem dilate_one (K : Kern) : K.dilate 1 = K := by
  ext r u
  simp [dilate]

theorem dilate_sum (ψ : ℝ) {ι : Type*} (s : Finset ι) (K : ι → Kern) :
    (∑ i ∈ s, K i).dilate ψ = ∑ i ∈ s, (K i).dilate ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dilate_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dilate_add, ih]

theorem Regular.dilate {K : Kern} (hK : K.Regular) {ψ : ℝ} (hψ : 0 < ψ) : (K.dilate ψ).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    exact ⟨R, fun r hr u => by simp [Kern.dilate, hR r hr]⟩
  reg r := by
    have hreg := hK.reg r
    have hdiv : (fun u : Fin r → ℝ => fun i => u i / ψ) = fun u => ψ⁻¹ • u := by
      funext u i; simp [div_eq_inv_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact measurable_const.mul (hreg.meas.comp (Measurable.of_eval fun i => by fun_prop))
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨|ψ⁻¹ ^ r| * C, fun u => by
        simp only [Kern.dilate, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)⟩
    · obtain ⟨R, hR⟩ := hreg.supp
      refine ⟨ψ * R, fun u hu i => ?_⟩
      have h1 : K.f r (fun i => u i / ψ) ≠ 0 := fun h => hu (by simp [Kern.dilate, h])
      obtain ⟨h2, h3⟩ := hR _ h1 i
      have e : u i = ψ * (u i / ψ) := by field_simp
      rw [e]
      exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩
    · have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin r → ℝ))
        (inv_ne_zero hψ.ne')).ae hreg.ae_cont
      filter_upwards [hq] with u hu
      have hc : ContinuousAt (fun u : Fin r → ℝ => ψ⁻¹ • u) u := (continuous_const_smul _).continuousAt
      have : (fun u : Fin r → ℝ => (K.dilate ψ).f r u) = fun u => ψ⁻¹ ^ r * K.f r (ψ⁻¹ • u) := by
        funext u
        have e := congrFun hdiv u
        simp only [Kern.dilate]
        rw [e]
      show ContinuousAt (fun u => (K.dilate ψ).f r u) u
      rw [this]
      exact continuousAt_const.mul (hu.comp hc)
  symm r σ u := by
    simp only [Kern.dilate]
    congr 1
    exact hK.symm r σ (fun i => u i / ψ)

end Kern

section Means

variable {nL : ℕ} (L : Fin nL → Letter)

theorem re_lpEval_mul_star (ψ T : ℝ) (s : ℂ) (p q : MvPolynomial (Fin nL) ℝ) :
    (lpEval L ψ T s p * star (lpEval L ψ T s q)).re =
      ∑ m ∈ p.support, ∑ m' ∈ q.support, p.coeff m * q.coeff m' *
        ((monoWord L m).eval ψ T s * star ((monoWord L m').eval ψ T s)).re := by
  rw [lpEval_eq_sum, lpEval_eq_sum, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have : ((p.coeff m : ℝ) : ℂ) * (monoWord L m).eval ψ T s *
      (((q.coeff m' : ℝ) : ℂ) * star ((monoWord L m').eval ψ T s)) =
      ((p.coeff m * q.coeff m' : ℝ) : ℂ) *
        ((monoWord L m).eval ψ T s * star ((monoWord L m').eval ψ T s)) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

theorem pairing_lpKern_dilate (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (p q : MvPolynomial (Fin nL) ℝ) :
    pairing ((lpKern L p).dilate ψ) ((lpKern L q).dilate ψ) =
      ∑ m ∈ p.support, ∑ m' ∈ q.support, p.coeff m * q.coeff m' *
        pairing ((monoWord L m).kern.dilate ψ) ((monoWord L m').kern.dilate ψ) := by
  have hreg : ∀ m, ((monoWord L m).kern.dilate ψ).Regular := fun m =>
    (Word.kern_regular (monoWord_regular L hL m)).dilate hψ
  have hregs : ∀ (r : MvPolynomial (Fin nL) ℝ) (m : Fin nL →₀ ℕ),
      (r.coeff m • (monoWord L m).kern.dilate ψ).Regular := fun r m => (hreg m).smul _
  rw [lpKern_eq_sum, lpKern_eq_sum, Kern.dilate_sum, Kern.dilate_sum]
  simp only [Kern.dilate_smul]
  rw [pairing_sum_left _ _ (fun m _ => hregs p m) (Kern.Regular.sum _ _ fun m _ => hregs q m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pairing_sum_right _ _ (hregs p m) (fun m' _ => hregs q m')]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [pairing_smul_left, pairing_smul_right]
  ring

theorem poly_mean (I : Inputs) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hL : ∀ i, (L i).Regular) (p q : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) (hq : lpLenLE L q 1) :
    MomentLimit w (fun T z => (lpEval L ψ T z p * star (lpEval L ψ T z q)).re)
      (pairing ((lpKern L p).dilate ψ) ((lpKern L q).dilate ψ)) := by
  rw [pairing_lpKern_dilate L hL hψ]
  refine MomentLimit.congr (fun T z => (re_lpEval_mul_star L ψ T z p q).symm) ?_
  refine MomentLimit.sum _ fun m hm => MomentLimit.sum _ fun m' hm' => ?_
  refine MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular L hL m) (monoWord_regular L hL m') ?_ ?_
  · rw [monoWord_len]; exact hp m hm
  · rw [monoWord_len]; exact hq m' hm'

theorem re_detector_mul_star_lpEval (P : Polynomial ℝ) (θ ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    (detector P θ T s * star (lpEval L ψ T s p)).re =
      ∑ m ∈ p.support, p.coeff m * (detector P θ T s * star ((monoWord L m).eval ψ T s)).re := by
  rw [lpEval_eq_sum, star_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have : detector P θ T s * (((p.coeff m : ℝ) : ℂ) * star ((monoWord L m).eval ψ T s)) =
      ((p.coeff m : ℝ) : ℂ) * (detector P θ T s * star ((monoWord L m).eval ψ T s)) := by ring
  rw [this, Complex.re_ofReal_mul]

theorem poly_mixed (I : Inputs) (w : BHB.Weight) (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) {θ ψ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (hL : ∀ i, (L i).Regular)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (lpEval L ψ T z p)).re)
      (Delta P θ ψ (lpKern L p)) := by
  have hreg : ∀ m, ((monoWord L m).kern).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  rw [lpKern_eq_sum, Delta_sum hP0 hθ hψ _ _ (fun m _ => (hreg m).smul _)]
  simp only [Delta_smul]
  refine MomentLimit.congr (fun T z => (re_detector_mul_star_lpEval L P θ ψ T z p).symm) ?_
  refine MomentLimit.sum _ fun m hm => MomentLimit.const_mul _ ?_
  refine I.mixed w P hP0 hθ hθ' hψ hψ1 _ (monoWord_regular L hL m) ?_
  rw [monoWord_len]; exact hp m hm

end Means

theorem affine_le_at_one {f g : ℝ → ℝ} {a b : ℝ} (hf : ∀ ψ, 0 < ψ → f ψ = a + b * ψ)
    (hg : ContinuousWithinAt g (Set.Ioo 0 1) 1) (h : ∀ ψ, 0 < ψ → ψ < 1 → f ψ ≤ g ψ) : f 1 ≤ g 1 := by
  have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hf1 : Tendsto f (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (f 1)) := by
    have hc : Tendsto (fun ψ : ℝ => a + b * ψ) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (a + b * 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [hf 1 one_pos]
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ψ hψ
    exact (hf ψ hψ.1).symm
  refine le_of_tendsto_of_tendsto hf1 hg ?_
  filter_upwards [self_mem_nhdsWithin] with ψ hψ
  exact h ψ hψ.1 hψ.2

theorem Inputs.exists_weight (I : Inputs) : ∃ w : BHB.Weight, True := by
  obtain ⟨w, -⟩ := I.weight 1 one_pos
  exact ⟨w, trivial⟩

theorem avg_nonneg_of_nonneg {w : TMA.HeightWeight} {f : ℝ → ℂ → ℝ} (hf : ∀ T z, 0 ≤ f T z) {T : ℝ}
    (hT : 1 < T) : 0 ≤ avg w f T :=
  div_nonneg (tsum_nonneg fun z => mul_nonneg (cw_nonneg w T z) (hf T z)) (dsc_pos hT).le

theorem re_mul_star_self_nonneg (x : ℂ) : 0 ≤ (x * star x).re := by
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

section Positivity

variable {nL : ℕ} (L : Fin nL → Letter)

theorem pairing_dilate_self_nonneg (I : Inputs) (hL : ∀ i, (L i).Regular) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) :
    0 ≤ pairing ((lpKern L p).dilate ψ) ((lpKern L p).dilate ψ) := by
  obtain ⟨w, -⟩ := I.exists_weight
  have ht := (poly_mean L I w.toHeightWeight hψ hψ1 hL p p hp hp).tendsto
  have h0 : 0 ≤ w.toHeightWeight.kap1 * pairing ((lpKern L p).dilate ψ) ((lpKern L p).dilate ψ) := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact avg_nonneg_of_nonneg (fun T z => re_mul_star_self_nonneg _) hT
  exact (mul_nonneg_iff_of_pos_left (kap1_pos _)).mp h0

theorem pairing_self_nonneg (I : Inputs) (hL : ∀ i, (L i).Regular) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) : 0 ≤ pairing (lpKern L p) (lpKern L p) := by
  have hreg := lpKern_regular L hL p
  obtain ⟨a, b, hab⟩ := pairing_dilate_affine _ _ hreg hreg
  have := affine_le_at_one (f := fun _ => (0 : ℝ)) (g := fun ψ => pairing ((lpKern L p).dilate ψ)
    ((lpKern L p).dilate ψ)) (a := 0) (b := 0) (fun _ _ => by ring) ?_
    (fun ψ hψ hψ1 => pairing_dilate_self_nonneg L I hL p hp hψ hψ1)
  · simpa [Kern.dilate_one] using this
  · have hc : ContinuousAt (fun ψ : ℝ => a + b * ψ) 1 := by fun_prop
    refine (hc.continuousWithinAt (s := Set.Ioo 0 1)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ψ hψ
      exact hab ψ hψ.1
    · exact hab 1 one_pos

end Positivity

theorem re_mul_star_self (x : ℂ) : (x * star x).re = ‖x‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem pairing_dilate_continuousWithinAt_one {A C : Kern} (hA : A.Regular) (hC : C.Regular) :
    ContinuousWithinAt (fun ψ => pairing (A.dilate ψ) (C.dilate ψ)) (Set.Ioo 0 1) 1 := by
  obtain ⟨a, b, hab⟩ := pairing_dilate_affine A C hA hC
  have hc : ContinuousAt (fun ψ : ℝ => a + b * ψ) 1 := by fun_prop
  refine (hc.continuousWithinAt (s := Set.Ioo 0 1)).congr_of_eventuallyEq ?_ (hab 1 one_pos)
  filter_upwards [self_mem_nhdsWithin] with ψ hψ
  exact hab ψ hψ.1

section Fourth

variable {nL : ℕ} (L : Fin nL → Letter)

theorem fourth_moment_dilate (I : Inputs) (hL : ∀ i, (L i).Regular)
    (p q : MvPolynomial (Fin nL) ℝ) (hpq : lpLenLE L (p * q) 1) (hpp : lpLenLE L (p * p) 1)
    (hqq : lpLenLE L (q * q) 1) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) :
    pairing ((lpKern L (p * q)).dilate ψ) ((lpKern L (p * q)).dilate ψ) ≤
      Real.sqrt (pairing ((lpKern L (p * p)).dilate ψ) ((lpKern L (p * p)).dilate ψ) *
        pairing ((lpKern L (q * q)).dilate ψ) ((lpKern L (q * q)).dilate ψ)) := by
  obtain ⟨w, -⟩ := I.exists_weight
  set W := w.toHeightWeight
  have h1 := poly_mean L I W hψ hψ1 hL _ _ hpq hpq
  have h2 := poly_mean L I W hψ hψ1 hL _ _ hpp hpp
  have h3 := poly_mean L I W hψ hψ1 hL _ _ hqq hqq
  set X := pairing ((lpKern L (p * q)).dilate ψ) ((lpKern L (p * q)).dilate ψ)
  set Y := pairing ((lpKern L (p * p)).dilate ψ) ((lpKern L (p * p)).dilate ψ)
  set Z := pairing ((lpKern L (q * q)).dilate ψ) ((lpKern L (q * q)).dilate ψ)
  set f1 : ℝ → ℂ → ℝ := fun T z => (lpEval L ψ T z (p * q) * star (lpEval L ψ T z (p * q))).re
  set f2 : ℝ → ℂ → ℝ := fun T z => (lpEval L ψ T z (p * p) * star (lpEval L ψ T z (p * p))).re
  set f3 : ℝ → ℂ → ℝ := fun T z => (lpEval L ψ T z (q * q) * star (lpEval L ψ T z (q * q))).re
  have e1 : ∀ T z, f1 T z = ‖lpEval L ψ T z p‖ ^ 2 * ‖lpEval L ψ T z q‖ ^ 2 := by
    intro T z
    simp only [f1, re_mul_star_self, lpEval_mul, norm_mul, mul_pow]
  have e2 : ∀ T z, f2 T z = (‖lpEval L ψ T z p‖ ^ 2) ^ 2 := by
    intro T z
    simp only [f2, re_mul_star_self, lpEval_mul, norm_mul]
    ring
  have e3 : ∀ T z, f3 T z = (‖lpEval L ψ T z q‖ ^ 2) ^ 2 := by
    intro T z
    simp only [f3, re_mul_star_self, lpEval_mul, norm_mul]
    ring
  have hev : ∀ᶠ T : ℝ in atTop, avg W f1 T ≤ Real.sqrt (avg W f2 T * avg W f3 T) := by
    filter_upwards [h2.eventually_summable, h3.eventually_summable, eventually_gt_atTop (1 : ℝ)]
      with T hs2 hs3 hT
    have hD := dsc_pos hT
    have hs2' : Summable fun z : Zc => TMA.cw W.h T z * (‖lpEval L ψ T z p‖ ^ 2) ^ 2 := by
      simpa only [e2] using hs2
    have hs3' : Summable fun z : Zc => TMA.cw W.h T z * (‖lpEval L ψ T z q‖ ^ 2) ^ 2 := by
      simpa only [e3] using hs3
    have hcs := (tsum_weighted_cs (fun z : Zc => cw_nonneg W T z) hs2' hs3').2
    have hl : ∑' z : Zc, TMA.cw W.h T z * f1 T z =
        ∑' z : Zc, TMA.cw W.h T z * |‖lpEval L ψ T z p‖ ^ 2 * ‖lpEval L ψ T z q‖ ^ 2| := by
      congr 1; funext z; rw [e1, abs_of_nonneg (by positivity)]
    unfold avg
    rw [hl]
    simp only [e2, e3]
    rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hD.le]
    exact div_le_div_of_nonneg_right hcs hD.le
  have hl := le_of_tendsto_of_tendsto h1.tendsto ((h2.tendsto.mul h3.tendsto).sqrt) hev
  have hk := kap1_pos W
  have e : Real.sqrt (W.kap1 * Y * (W.kap1 * Z)) = W.kap1 * Real.sqrt (Y * Z) := by
    rw [show W.kap1 * Y * (W.kap1 * Z) = W.kap1 ^ 2 * (Y * Z) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
  rw [e] at hl
  exact le_of_mul_le_mul_left hl hk

theorem fourth_moment' (I : Inputs) (hL : ∀ i, (L i).Regular)
    (p q : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p (1 / 2)) (hq : lpLenLE L q (1 / 2)) :
    pairing (lpKern L (p * q)) (lpKern L (p * q)) ≤
      Real.sqrt (pairing (lpKern L (p * p)) (lpKern L (p * p)) *
        pairing (lpKern L (q * q)) (lpKern L (q * q))) := by
  have hpq : lpLenLE L (p * q) 1 := (hp.mul L hq).mono L (by norm_num)
  have hpp : lpLenLE L (p * p) 1 := (hp.mul L hp).mono L (by norm_num)
  have hqq : lpLenLE L (q * q) 1 := (hq.mul L hq).mono L (by norm_num)
  have hr := fun r => lpKern_regular L hL r
  obtain ⟨a, b, hab⟩ := pairing_dilate_affine _ _ (hr (p * q)) (hr (p * q))
  have hg : ContinuousWithinAt (fun ψ => Real.sqrt (pairing ((lpKern L (p * p)).dilate ψ)
      ((lpKern L (p * p)).dilate ψ) * pairing ((lpKern L (q * q)).dilate ψ) ((lpKern L (q * q)).dilate ψ)))
      (Set.Ioo 0 1) 1 :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      ((pairing_dilate_continuousWithinAt_one (hr _) (hr _)).mul
        (pairing_dilate_continuousWithinAt_one (hr _) (hr _)))
  have := affine_le_at_one (f := fun ψ => pairing ((lpKern L (p * q)).dilate ψ) ((lpKern L (p * q)).dilate ψ))
    hab hg (fun ψ hψ hψ1 => fourth_moment_dilate L I hL p q hpq hpp hqq hψ hψ1)
  simpa only [Kern.dilate_one] using this

end Fourth

end Distinct67
end
end Src_Distinct67_WPE_Poly

section Src_Distinct67_WPE_Cont

open MeasureTheory Filter Topology
open scoped BigOperators Pointwise

noncomputable section

namespace Distinct67

namespace BCont

theorem Ptilde_integral_Ioi (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Ioi t, Ptilde P θ s = θ * ∫ x in (0 : ℝ)..(1 - min t θ / θ), P.eval x := by
  by_cases htθ : t ≤ θ
  · have h1 : ∫ s in Set.Ioi t, Ptilde P θ s = ∫ s in Set.Ioc t θ, Ptilde P θ s := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
        fun s hs => ?_
      have h2 : ¬ s ≤ θ := fun h => hs.2 ⟨hs.1, h⟩
      simp only [Ptilde, if_neg (fun h : 0 ≤ s ∧ s ≤ θ => h2 h.2)]
    rw [h1, ← intervalIntegral.integral_of_le htθ]
    have h3 : ∫ s in t..θ, Ptilde P θ s = ∫ s in t..θ, P.eval (1 - s / θ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le htθ] at hs
      simp only [Ptilde, if_pos (show 0 ≤ s ∧ s ≤ θ from ⟨ht.trans hs.1, hs.2⟩)]
    rw [h3, intervalIntegral.integral_comp_sub_div (fun x => P.eval x) hθ.ne', min_eq_left htθ,
      div_self hθ.ne', sub_self, smul_eq_mul]
  · have hlt : θ < t := lt_of_not_ge htθ
    rw [min_eq_right hlt.le, div_self hθ.ne', sub_self, intervalIntegral.integral_same, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have : ¬ s ≤ θ := fun h => absurd (hlt.trans (Set.mem_Ioi.mp hs)) (not_lt.mpr h)
    simp only [Ptilde, if_neg (fun h : 0 ≤ s ∧ s ≤ θ => this h.2)]

def PtC (P : Polynomial ℝ) (θ t : ℝ) : ℝ := P.eval (1 - min t θ / θ)

def PtInt (P : Polynomial ℝ) (θ t : ℝ) : ℝ := θ * ∫ x in (0 : ℝ)..(1 - min t θ / θ), P.eval x

def DdC (P : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (PtC P θ (∑ i ∈ S, u i) *
        (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
      (1 - ∑ i ∈ Sᶜ, u i) * PtInt P θ (∑ i ∈ S, u i))

theorem Dd_eq_DdC {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) : Dd P θ d u = DdC P θ d u := by
  unfold Dd DdC
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Ptilde_eqOn hP0 hθ (Set.mem_Ici.mpr hs), Ptilde_integral_Ioi P hθ hs]
  rfl

theorem continuous_primitive_poly (P : Polynomial ℝ) :
    Continuous fun b : ℝ => ∫ x in (0 : ℝ)..b, P.eval x :=
  intervalIntegral.continuous_primitive (fun a b => (Polynomial.continuous P).intervalIntegrable a b) 0

theorem PtC_continuousAt (P : Polynomial ℝ) {θ₀ t₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => PtC P p.1 p.2) (θ₀, t₀) := by
  unfold PtC
  exact (Polynomial.continuous P).continuousAt.comp
    (continuousAt_const.sub ((continuous_snd.min continuous_fst).continuousAt.div continuous_fst.continuousAt hθ₀))

theorem PtInt_continuousAt (P : Polynomial ℝ) {θ₀ t₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => PtInt P p.1 p.2) (θ₀, t₀) := by
  unfold PtInt
  exact continuous_fst.continuousAt.mul ((continuous_primitive_poly P).continuousAt.comp
    (continuousAt_const.sub ((continuous_snd.min continuous_fst).continuousAt.div continuous_fst.continuousAt hθ₀)))

theorem PtC_continuous (P : Polynomial ℝ) (θ : ℝ) : Continuous (PtC P θ) := by
  unfold PtC
  exact (Polynomial.continuous P).comp (continuous_const.sub ((continuous_id.min continuous_const).div_const θ))

theorem PtInt_continuous (P : Polynomial ℝ) (θ : ℝ) : Continuous (PtInt P θ) := by
  unfold PtInt
  exact continuous_const.mul ((continuous_primitive_poly P).comp
    (continuous_const.sub ((continuous_id.min continuous_const).div_const θ)))

theorem DdC_continuous (P : Polynomial ℝ) (θ : ℝ) (d : ℕ) : Continuous (DdC P θ d) := by
  unfold DdC
  refine continuous_finsetSum _ fun S _ => ?_
  have hs : Continuous fun u : Fin d → ℝ => ∑ i ∈ S, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc2 : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  exact continuous_const.mul ((((PtC_continuous P θ).comp hs).mul
    (((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2)).add
    ((continuous_const.sub hc).mul ((PtInt_continuous P θ).comp hs)))

theorem DdC_continuousAt (P : Polynomial ℝ) (d : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (u₀ : Fin d → ℝ) :
    ContinuousAt (fun p : ℝ × (Fin d → ℝ) => DdC P p.1 d p.2) (θ₀, u₀) := by
  unfold DdC
  refine tendsto_finsetSum _ fun S _ => ?_
  have hs : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ S, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc2 : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
  have h1 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => PtC P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => PtC P p.1 p.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (PtC_continuousAt P hθ₀) (continuous_fst.prodMk hs).continuousAt
  have h2 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => PtInt P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => PtInt P p.1 p.2)
      (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (PtInt_continuousAt P hθ₀) (continuous_fst.prodMk hs).continuousAt
  exact continuousAt_const.mul ((h1.mul
    (((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2).continuousAt).add
    ((continuous_const.sub hc).continuousAt.mul h2))

theorem smul_Ici_zero {r : ℕ} {ψ : ℝ} (hψ : 0 < ψ) : ψ • Set.Ici (0 : Fin r → ℝ) = Set.Ici 0 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hψ.ne', Set.mem_Ici, Set.mem_Ici]
  constructor
  · intro h i
    have := h i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hψ)).mp this
  · intro h i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hψ.le) (h i)

theorem integral_dilate_Ici (K : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) (G : (Fin r → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * G u =
      ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * G (ψ • w) := by
  have h := MeasureTheory.Measure.setIntegral_comp_smul_of_pos volume
    (fun u => (K.dilate ψ).f r u * G u) (Set.Ici (0 : Fin r → ℝ)) hψ
  rw [smul_Ici_zero hψ, Module.finrank_fin_fun] at h
  have h2 : ∀ x : Fin r → ℝ, (K.dilate ψ).f r (ψ • x) * G (ψ • x) = ψ⁻¹ ^ r * (K.f r x * G (ψ • x)) := by
    intro x
    have hx : (fun i => (ψ • x) i / ψ) = x := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [Kern.dilate, hx]
    ring
  simp only [h2, integral_const_mul, smul_eq_mul] at h
  have hne : ψ⁻¹ ^ r ≠ 0 := pow_ne_zero _ (inv_ne_zero hψ.ne')
  rw [inv_pow] at h hne
  exact (mul_left_cancel₀ hne h).symm

theorem integral_DdC_continuousAt (P : Polynomial ℝ) {K : Kern} (hK : K.Regular) (r : ℕ) {θ₀ ψ₀ : ℝ}
    (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * DdC P q.1 r (q.2 • w))
      (θ₀, ψ₀) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set B : Set (Fin r → ℝ) := Set.Icc 0 (fun _ => R')
  have hcomp : IsCompact (Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R')) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun p : ℝ × (Fin r → ℝ) => DdC P p.1 r p.2)
    (fun p hp => by
      have hp1 : p.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith) hp.1.1)
      have := DdC_continuousAt P r hp1 p.2
      exact this.continuousWithinAt)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM0 : 0 ≤ M := by
    have hmem : ((θ₀, 0) : ℝ × (Fin r → ℝ)) ∈
        Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R') :=
      ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, fun _ => by positivity⟩⟩
    exact (norm_nonneg _).trans (hM _ hmem)
  have hnhds : Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (ψ₀ / 2) (2 * ψ₀) ∈ 𝓝 (θ₀, ψ₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  refine continuousAt_of_dominated (bound := B.indicator fun _ => C * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q =>
      ((hK.reg r).meas.mul ((DdC_continuous P q.1 r).comp (continuous_const_smul q.2)).measurable).aestronglyMeasurable
  · filter_upwards [hnhds] with q hq
    refine Eventually.of_forall fun w => ?_
    by_cases hw : K.f r w = 0
    · rw [hw, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hC0 hM0) w
    · have hwR := hR w hw
      have hwB : w ∈ B := ⟨fun i => (hwR i).1, fun i => (hwR i).2.trans (le_max_left _ _)⟩
      rw [Set.indicator_of_mem hwB, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul (hC w) (hM (q.1, q.2 • w) ⟨hq.1, ⟨fun i => ?_, fun i => ?_⟩⟩) (norm_nonneg _) hC0
      · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by linarith [hq.2.1]) (hwR i).1
      · simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : w i ≤ R' := (hwR i).2.trans (le_max_left _ _)
        have h2 : q.2 ≤ 2 * ψ₀ := hq.2.2
        have h3 : 0 ≤ q.2 := by linarith [hq.2.1]
        calc q.2 * w i ≤ (2 * ψ₀) * R' := mul_le_mul h2 h1 (hwR i).1 (by linarith)
          _ = 2 * ψ₀ * R' := rfl
  · exact ((integrableOn_const (μ := volume) (s := B) (C := C * M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc).restrict
  · refine Eventually.of_forall fun w => continuousAt_const.mul ?_
    exact ContinuousAt.comp (g := fun p : ℝ × (Fin r → ℝ) => DdC P p.1 r p.2)
      (f := fun q : ℝ × ℝ => (q.1, q.2 • w)) (DdC_continuousAt P r hθ₀.ne' (ψ₀ • w))
      (continuous_fst.prodMk (continuous_snd.smul continuous_const)).continuousAt

theorem mP_continuous (P : Polynomial ℝ) : Continuous (mP P) := by
  unfold mP
  exact continuous_const.add (continuous_id.mul continuous_const)

end BCont

open BCont

theorem Delta_continuousAt {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {K : Kern} (hK : K.Regular)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => Delta P q.1 q.2 K) (θ₀, ψ₀) := by
  obtain ⟨N, hN⟩ := hK.deg
  have hopen : {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∈ 𝓝 (θ₀, ψ₀) :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds
      ⟨hθ₀, hψ₀⟩
  have heq : (fun q : ℝ × ℝ => ∑ r ∈ Finset.range (N + 1), (r.factorial : ℝ)⁻¹ *
        ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * DdC P q.1 r (q.2 • w)) =ᶠ[𝓝 (θ₀, ψ₀)]
      fun q : ℝ × ℝ => Delta P q.1 q.2 K := by
    filter_upwards [hopen] with q hq
    unfold Delta
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_dilate_Ici K hq.2 r]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun w hw => ?_
      have hw' : ∀ i, 0 ≤ (q.2 • w) i := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hq.2.le (hw i)
      rw [Dd_eq_DdC hP0 hq.1 hw']
    · intro r hr
      have hr' : N < r := by simp at hr; omega
      have : ∀ u, (K.dilate q.2).f r u = 0 := fun u => by simp [Kern.dilate, hN r hr']
      simp [this]
  refine ContinuousAt.congr ?_ heq
  exact tendsto_finsetSum _ fun r _ => continuousAt_const.mul (integral_DdC_continuousAt P hK r hθ₀ hψ₀)

theorem Dgram_continuousAt (P R : Polynomial ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ContinuousAt (fun θ => Dgram P R θ) θ₀ := by
  unfold Dgram
  exact ((mP_continuous P).mul (mP_continuous R)).continuousAt.add
    ((continuousAt_const.add ((continuousAt_inv₀ hθ₀).mul continuousAt_const)).div_const 12)

theorem pairing_dilate_continuousAt {A C : Kern} (hA : A.Regular) (hC : C.Regular) {ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun ψ => pairing (A.dilate ψ) (C.dilate ψ)) ψ₀ := by
  obtain ⟨a, b, hab⟩ := pairing_dilate_affine A C hA hC
  refine ContinuousAt.congr (f := fun ψ => a + b * ψ)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt ?_
  filter_upwards [Ioi_mem_nhds hψ₀] with ψ hψ
  exact (hab ψ hψ).symm

theorem continuousAt_matrix_inv_of_isUnit {n X : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace X]
    {f : X → Matrix n n ℝ} {x₀ : X} (hf : ContinuousAt f x₀) (hdet : IsUnit (f x₀).det) :
    ContinuousAt (fun x => (f x)⁻¹) x₀ := by
  have h : ContinuousAt Ring.inverse (f x₀).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  exact (continuousAt_matrix_inv (f x₀) h).comp hf

end Distinct67
end
end Src_Distinct67_WPE_Cont
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
