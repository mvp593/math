/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k
section Src_Distinct67_WPD_LongDev_Main
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace NData
variable (D : NData)
theorem dev_long (hRH : RiemannHypothesis) (w : BHB.Weight) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN D.h R M T (a T))
    (hv : ∀ᶠ T : ℝ in atTop, ∀ n, D.v T n = if T ^ cutθ D.L.θ D.h < (n : ℝ) then a T n else 0) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.LinV w T - D.MainV w T‖ ≤ C * T * Real.log T := by
  have _ := hRH
  set θ := D.L.θ with hθdef
  set h := D.h with hhdef
  set θ' := thetaP θ h with hθ'def
  set θ₁ := cutθ θ h with hθ₁def
  have hθ0 : 0 < θ := D.L.hθ
  have hθ12 : θ < 1 / 2 := D.L.hθ'
  have hh1 : h < 1 := D.hh₁
  have hθθ' : θ ≤ θ' := le_thetaP θ h
  have hθ'0 : 0 < θ' := hθ0.trans_le hθθ'
  have hθ'1 : θ' < 1 / 2 := thetaP_lt hθ12 hh1
  have hh' : h - 1 / 2 ≤ θ' := le_max_right _ _
  have hθ₁ : θ₁ = (1 + 2 * θ') / 4 := rfl
  have hcut : θ' + 5 * eps θ' ≤ θ₁ := by rw [hθ₁]; unfold eps; linarith
  have hhA : h ≤ 1 - 3 * eps θ' := by unfold eps; linarith
  have hθ'θ₁ : θ' < θ₁ := by rw [hθ₁]; linarith
  have hθ₁12 : θ₁ < 1 / 2 := by rw [hθ₁]; linarith
  have ha1 : ∀ᶠ T : ℝ in atTop, LongDev.a1 D T =
      dconv (fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0) BHB.MT.kap2 := by
    filter_upwards [hv] with T hT
    unfold LongDev.a1
    congr 1
    funext n
    exact hT n
  have dev_bound : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, DevSum w.h θ' T (LongDev.a1 D T) s ≤ C * T := by
    intro s hs
    have hH := adm_hside w hs
    obtain ⟨M0, T₀, j, hM0, hdev⟩ := DevSum_le_of_SCU_LCU w hθ'0 hθ'1 hs
    obtain ⟨V, c, hV, hlarge⟩ := LongDev.lcu_gen hθ'0 hθ'1 hH hcut hhA
    let n := j + c + 1
    let A := 2 * n
    let B := 2 * A + j
    obtain ⟨U, hU, hsmall⟩ := LongDev.scu_gen hθ'0 hθ'θ₁ hθ₁12 hh1 hH R M a ha A B
    have hε : 0 < eps θ' := by unfold eps; linarith
    obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
    have hM := D.hM.1
    refine ⟨M0 * (U + 2 * (V * D.M)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₀,
      eventually_ge_atTop T₁, eventually_ge_atTop 2, hlarge, hsmall, ha1, hv] with
      T he ht hT₁ hT2 hl hs' ha1T hvT
    let L := Real.log T
    have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
    have hL : 1 ≤ L := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    have hL₀ : 0 < L := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hv0 : D.v T 0 = 0 := LongDev.v_zero D hT2
    have hvb : ∀ m, |D.v T m| ≤ D.M := D.hM.2 T hT2
    have hlow : SuppGt (T ^ θ₁) (D.v T) := by
      intro m hm
      rw [hvT m, if_neg (not_lt.mpr hm)]
    have hup : SuppLe (T ^ h) (D.v T) := by
      intro m hm
      by_contra hne
      have hmem : m ∈ D.S T := by
        by_contra hS
        exact hne (D.hv T m hS)
      have := BHB.Red.le_of_mem_Krange hT0.le (D.hS T hT2 hmem)
      linarith
    have hlT := hl (D.v T) D.M hM hv0 hvb hlow hup
    have hsT : SCU θ' (hside w.h s) T A (LongDev.a1 D T) (U / L ^ B) := by
      rw [ha1T]; exact hs'
    have hdb : DB (2 + 2) (D.M * 1) (LongDev.a1 D T) :=
      (LongDev.DB_v D hT2).dconv D9.LongDevAux.DB_kap2 hM (by norm_num)
    have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have he' := hdev T ht _ _ _ A (U / L ^ B) (V * D.M * L ^ c) hdb hA (by positivity)
      (by positivity) hsT hlT
    apply he'.trans
    have hxp : L ^ (2 * (A : ℝ)) = L ^ (2 * A) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hxn : L ^ (-((A : ℝ) / 2)) = (L ^ n)⁻¹ := by
      rw [Real.rpow_neg hL₀.le, show (A : ℝ) / 2 = n by dsimp [A]; push_cast; ring, Real.rpow_natCast]
    have he₁ : L ^ j * (U / L ^ B * L ^ (2 * A)) = U := by
      dsimp only [B]; rw [pow_add]; field_simp
    have he₂ : L ^ j * (V * D.M * L ^ c * (L ^ n)⁻¹) = V * D.M / L := by
      dsimp only [n]; rw [pow_succ, pow_add]; field_simp
    have he₃ : L ^ j * (V * D.M * L ^ c * (T ^ (-eps θ') * L)) = V * D.M * (T ^ (-eps θ') * L ^ n) := by
      dsimp only [n]; rw [pow_succ, pow_add]; ring
    change M0 * T * L ^ j * (U / L ^ B * L ^ (2 * (A : ℝ)) +
      V * D.M * L ^ c * (L ^ (-((A : ℝ) / 2)) + T ^ (-eps θ') * L)) ≤ _
    rw [hxp, hxn]
    have hVM : 0 ≤ V * D.M := by positivity
    calc
      _ = M0 * T * (L ^ j * (U / L ^ B * L ^ (2 * A)) + L ^ j * (V * D.M * L ^ c * (L ^ n)⁻¹) +
            L ^ j * (V * D.M * L ^ c * (T ^ (-eps θ') * L))) := by ring
      _ = M0 * T * (U + V * D.M / L + V * D.M * (T ^ (-eps θ') * L ^ n)) := by rw [he₁, he₂, he₃]
      _ ≤ M0 * T * (U + V * D.M + V * D.M) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_refl U) (div_le_self hVM hL))
          (mul_le_of_le_one_right hVM (hpow T hT₁))) (by positivity)
      _ = _ := by ring
  obtain ⟨C₁, hC₁, h₁⟩ := dev_bound 1 (Or.inl rfl)
  obtain ⟨C₂, hC₂, h₂⟩ := dev_bound (-1) (Or.inr rfl)
  obtain ⟨C₃, hC₃, h₃⟩ := LongDev.log_part D w
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 2] with T h1 h2 h3 he hT2
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := by linarith
  rw [LongDev.LinV_sub_MainV_eq D w hT2]
  have hA : ‖∑ k ∈ Krange θ T, ((D.L.b T k / k : ℝ) : ℂ) *
      (Dev w.h T (LongDev.a1 D T) k 1 + Dev w.h T (LongDev.a1 D T) k (-1))‖ ≤
      DevSum w.h θ' T (LongDev.a1 D T) 1 + DevSum w.h θ' T (LongDev.a1 D T) (-1) := by
    unfold DevSum
    rw [← Finset.sum_add_distrib]
    have hsub : Krange θ T ⊆ Krange θ' T := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_Icc.mpr ⟨hk1, hk2.trans (Nat.floor_mono ?_)⟩
      exact Real.rpow_le_rpow_of_exponent_le hT1.le hθθ'
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (BHB.Arith.Asm.mem_Krange hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    have hb : |D.L.b T k / k| ≤ 1 / k := by
      rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (LongDev.abs_bcoef_le D hT1 hk) hk0.le
    exact mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hCT : (C₁ + C₂ + C₃) * T ≤ (C₁ + C₂ + C₃) * T * Real.log T :=
    le_mul_of_one_le_right (by positivity) hL
  linarith [hA]
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_Main
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
