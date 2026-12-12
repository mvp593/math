/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k6
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 4000000 in
theorem scu_gen {θ' θ₁ h : ℝ} (hθ0 : 0 < θ') (hθ'₁ : θ' < θ₁) (hθ₁ : θ₁ < 1 / 2) (hh : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      SCU θ' H T A (dconv (fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0) BHB.MT.kap2)
        (C / Real.log T ^ B) := by
  classical
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hRR : R ≤ R' := le_max_left _ _
  have hR'0 : (0 : ℝ) < R' := by exact_mod_cast hR'1
  set c := (θ₁ - θ') / (2 * R') with hcdef
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  obtain ⟨K, hK, hwin⟩ := SCU.window_gen A (B + 1) hH hc
  obtain ⟨C₀, hC₀⟩ := hH.decay 6
  obtain ⟨Kd, hKd, hkd⟩ := DB.tsum_decay_le 2
  set Mb := |M| + 1 with hMb
  have hMb0 : 0 < Mb := by positivity
  set Cb := Mb * |C₀| * Kd * (3240 * π) + 3 with hCb
  obtain ⟨T₁, hT₁3, hpow⟩ := eventually_rpow_neg_mul_log_pow_le (half_pos hc) (B + 11)
  refine ⟨2 * (2 * K * Mb + 1), by positivity, ?_⟩
  have h1h : 0 < 1 - h := by linarith
  filter_upwards [hwin, ha, eventually_ge_atTop T₁, eventually_ge_atTop (Real.exp Cb),
    (tendsto_rpow_atTop h1h).eventually_ge_atTop (2 * π), (tendsto_rpow_atTop hc).eventually_ge_atTop 2]
    with T hW hcT hTT₁ hTe hTh hTc
  intro g r q ψ hg hr hq hqA hcap hψ
  rw [Real.rpow_natCast] at hqA
  have hT3 : 3 ≤ T := hT₁3.trans hTT₁
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hLdef
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  set N := ⌊T⌋₊ with hNdef
  set Z := ⌈T ^ c⌉₊ with hZdef
  set v : ℕ → ℝ := fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0 with hvdef
  set Wt : ℕ → ℝ → ℝ := fun m => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0 with hWtdef
  have hC₀0 : 0 ≤ C₀ := by
    have h1 := hC₀ 0 le_rfl
    have h2 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans h1
    simpa using h2
  have hθT : T ^ θ' ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hpow' : ∀ T ≥ T₁, (T ^ (c / 2))⁻¹ * Real.log T ^ (B + 11) ≤ 1 := by
    intro T' hT'
    have h := hpow T' hT'
    rwa [Real.rpow_neg (by linarith : (0:ℝ) ≤ T')] at h
  obtain ⟨hL0, hL3, hLC, hMb0, hχ, hgθ, hgT, hrgT, hqr, hqr2, hS, hS₁, hS₂, hTS, hThS, hThT, hN, hNT, hZc, hZ1, hZ2, hsqZ, hTc2, hM0, hvb, hv0, hWt⟩ :=
    scu_setup_aux hθ0 hθ'₁ hθ₁ hh hH R M a A B hR' hMb hCb hC₀0 hKd hT₁3 hcT hTT₁ hTe hTh hTc g r q ψ hg hr hq hqA hcap hψ
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv v BHB.MT.kap2 hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (Bd : ℝ),
      DB s Bd (dconv (rd v d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) := by
    intro d hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    exact BHB.Arith.SC9.exists_DB_dconv ⟨2, Mb, D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d _⟩
      ⟨2, _, HighPrime.reduced_kap2_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E := (2 * K * Mb + 1) * S / L ^ (B + 2) with hE
  have hper : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd v d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤ E := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    have hdT : (d:ℝ) ≤ T ^ θ' := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
    have hdT' : (d:ℝ) ≤ T := hdT.trans hθT
    have hDm1 : 1 ≤ r * (g / d) := Nat.mul_pos hr hgd
    have hDmT : ((r * (g / d) : ℕ):ℝ) ≤ T := by
      have hle : r * (g / d) ≤ r * g := Nat.mul_le_mul_left r (Nat.div_le_self g d)
      exact (show ((r * (g / d) : ℕ):ℝ) ≤ ((r*g:ℕ):ℝ) by exact_mod_cast hle).trans hrgT
    have hgdT : ((g / d : ℕ) : ℝ) ≤ T :=
      (show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT
    have hu : DB 2 Mb (rd v d (r * (g / d))) := D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d _
    have hκ : DB 2 ((1 + Real.log (g / d : ℕ)) ^ 2) (rd BHB.MT.kap2 (g / d) r) := HighPrime.reduced_kap2_DB hgd r
    have hFapp : ∀ m ∉ Finset.Icc 1 N, rd v d (r * (g / d)) m = 0 := scu_hF_aux (θ' := θ') (θ₁ := θ₁) (c := c) (R' := R') (H := H) (ψ := ψ) (q := q) (r := r) (Wt := Wt) (Z := Z) hT0 hT1 hL0 hS hS₂ hNdef hNT hThT hgT hcT hvdef d (r * (g / d)) hd1
    have hwmapp : ∀ m₀ ∈ Finset.Icc 1 N, Summable (SCU.blk H ψ (g / d) r (d * m₀ * (r * (g / d))) (Wt (d * m₀)) L (S / m₀) (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧ ‖∑' j, SCU.blk H ψ (g / d) r (d * m₀ * (r * (g / d))) (Wt (d * m₀)) L (S / m₀) (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1) := scu_hwm0_aux (θ' := θ') (θ₁ := θ₁) (r := r) hT0 hS hS₂ hNT hThT hThS hM0 hZc hW hWt hLdef d (r * (g / d)) hd1 hDm1 hdT' hDmT hgd hgdT (by omega) hqA hχ
    have hsplitapp : ∀ j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) * ∑ m ∈ Finset.Icc 1 N, (rd v d (r * (g / d)) m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) = ∑ m₀ ∈ Finset.Icc 1 N, ((if Nat.Coprime m₀ (r * (g / d)) then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) * SCU.blk H ψ (g / d) r (d * m₀ * (r * (g / d))) (Wt (d * m₀)) L (S / m₀) (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j + (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) * ∑ m ∈ (Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅), (rd v d (r * (g / d)) m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := scu_hsplit_aux (θ' := θ') (θ₁ := θ₁) (c := c) (R' := R') (Z := Z) (g := g) (r := r) (q := q) (ψ := ψ) hH hLdef hT1 hS hL0 hN hcT hvdef hWt d (r * (g / d)) hd1
    exact scu_per_aux (θ' := θ') (θ₁ := θ₁) (c := c) (R' := R') (T := T) (L := L) (S := S) (K := K) (Mb := Mb) (C₀ := C₀) (Kd := Kd) (Bk := (1 + Real.log (g / d : ℕ)) ^ 2) (Cb := Cb) (A := A) (N := N) (Z := Z) (v := v) (Wt := Wt) (g := g) (r := r) (q := q) (ψ := ψ) (B := B) (h := h) hH hT0 hT1 hL0 hL3 hS hS₂ hNT hTS hLdef hLC hMb hCb hC₀0 hKd hMb0 hM0 hK.le hC₀ hkd hcT hN hThT hZc hZ1 hZ2 hsqZ hTc2 hc hv0 hvb hvdef hR'1 hRR hpow' hTT₁ d (r * (g / d)) rfl hd1 hDm1 hθ'₁.le hdT hdT' hDmT hgd hgdT hκ (sq_nonneg _) rfl hW (by omega) hqA hχ hu hFapp hwmapp hsplitapp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hLB : L ^ B ≤ L ^ (B + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  exact scu_final_aux hL0 hLB hS₁ hK.le hMb0.le hS hg hE hT0 (by omega) hr
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
