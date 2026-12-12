/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k4
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 1200000 in
theorem scu_per_aux {θ' θ₁ h c : ℝ} {R' R : ℕ} {H : ℝ → ℝ} (hH : Adm H) {M : ℝ} {a : ℝ → ℕ → ℝ}
    {T L S K Mb C₀ Kd Bk Cb : ℝ} {A : ℕ} {N Z : ℕ} {v : ℕ → ℝ} {Wt : ℕ → ℝ → ℝ} {g r q : ℕ} {ψ : DirichletCharacter ℂ q} {B : ℕ}
    (hT0 : 0 < T) (hT1 : 1 < T) (hL0 : 0 < L) (hL3 : 3 ≤ L) (hS : 0 < S) (hS₂ : S ≤ T ^ 2)
    (hNT : (N : ℝ) ≤ T) (hTS : T / π ≤ S) (hLdef : L = Real.log T) (hLC : Cb ≤ L)
    (hMbdef : Mb = |M| + 1) (hCbdef : Cb = Mb * |C₀| * Kd * (3240 * π) + 3) (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hMb0 : 0 < Mb) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hC₀ : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₀ / (1 + x) ^ 6)
    (hkd : ∀ (B_ : ℝ) (a_1 : ℕ → ℝ), 0 ≤ B_ → DB 2 B_ a_1 → ∀ X : ℝ, 1 ≤ X →
      ∑' n : ℕ, |a_1 n| / (1 + n / X) ^ (2 * 2 + 2) ≤ Kd * B_ * X * (1 + Real.log X) ^ (2 * 2))
    (hcT : CondN h R M T (a T)) (hN : T ^ h ≤ (N : ℝ)) (hThT : T ^ h ≤ T)
    (hZc : T ^ c ≤ (Z : ℝ)) (hZ1 : 1 ≤ Z) (hZ2 : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R'))
    (hsqZ : T ^ (c / 2) ≤ Real.sqrt Z) (hTc2 : 1 ≤ T ^ (c / 2)) (hc : 0 < c)
    (hv0 : v 0 = 0) (hvb : ∀ n, |v n| ≤ Mb) (hvdef : v = fun n : ℕ => if T ^ θ₁ < (n : ℝ) then a T n else 0) (hR'1 : 1 ≤ R') (hRR : R ≤ R')
    {T₁ : ℝ} (hpow : ∀ T ≥ T₁, (T ^ (c / 2))⁻¹ * Real.log T ^ (B + 11) ≤ 1) (hTT₁ : T₁ ≤ T)
    (d Dm : ℕ) (hDmdef : Dm = r * (g / d)) (hd1 : 1 ≤ d) (hDm1 : 1 ≤ Dm) (hθ'le : θ' ≤ θ₁) (hdT : (d:ℝ) ≤ T ^ θ') (hdT' : (d:ℝ) ≤ T) (hDmT : (Dm:ℝ) ≤ T)
    (hgd : 1 ≤ g / d) (hgdT : ((g / d : ℕ) : ℝ) ≤ T)
    (hκ : DB 2 Bk (rd BHB.MT.kap2 (g / d) r)) (hBk0 : 0 ≤ Bk) (hBkdef : Bk = (1 + Real.log (g / d : ℕ)) ^ 2)
    (hW : ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (SCU.blk H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, SCU.blk H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ ((B+1)+1)) (hq : 0 < q)
    (hqA : (q:ℝ) ≤ Real.log T ^ A) (hχ : ψ ≠ 1)
    (hu : DB 2 Mb (rd v d Dm))
    (hF : ∀ m ∉ Finset.Icc 1 N, rd v d Dm m = 0)
    (hwm₀ : ∀ m₀ ∈ Finset.Icc 1 N, Summable (SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧
        ‖∑' j, SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1))
    (hsplit : ∀ j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ Finset.Icc 1 N, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ Finset.Icc 1 N, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j +
        (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅), (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) :
    ‖TW0 H (dconv (rd v d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤
      (2 * K * Mb + 1) * S / L ^ (B + 2) := by
  classical
  subst hBkdef
  rw [← hDmdef, D9.L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (Finset.Icc 1 N) hF]
  have hψmul : ∀ x y : ℕ, ψ ((x * y : ℕ) : ZMod q) = ψ (x : ZMod q) * ψ (y : ZMod q) := by
    intro x y; rw [Nat.cast_mul, map_mul]
  have hbad := SCU.bad_part hC₀ hkd hBk0 hκ hS ψ ((Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅)) (rd v d Dm)
    (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
    (fun m hm => by
      have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
      have h2 : T ≤ π * S := by
        have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith
      linarith)
  have hsumA : ∀ m₀ ∈ Finset.Icc 1 N, Summable (fun j => ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
      (1 / L : ℂ)) * SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
        (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j) :=
    fun m₀ hm₀ => (hwm₀ m₀ hm₀).1.mul_left _
  rw [tsum_congr hsplit, Summable.tsum_add (summable_sum hsumA) hbad.1,
    Summable.tsum_finsetSum hsumA]
  refine (norm_add_le _ _).trans ?_
  have hgood : ‖∑ m₀ ∈ Finset.Icc 1 N, ∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
      SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
        (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ 2 * K * Mb * S / L ^ (B + 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m₀ ∈ Finset.Icc 1 N, ‖∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
        SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * S / L ^ (B + 3) * (1 / m₀) := by
      intro m₀ hm₀
      have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast (Finset.mem_Icc.mp hm₀).1
      rw [tsum_mul_left, norm_mul]
      have hc' : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)‖ ≤ 1 / L := by
        rw [norm_mul]
        have h1 : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0)‖ ≤ 1 := by
          split_ifs
          · exact ψ.norm_le_one _
          · simp
        have h2 : ‖(1 / L : ℂ)‖ = 1 / L := by
          rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
        rw [h2]
        calc _ ≤ 1 * (1 / L) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 / L := one_mul _
      calc _ ≤ (1 / L) * (K * M * (S / m₀) / L ^ (B + 1 + 1)) :=
            mul_le_mul hc' (hwm₀ m₀ hm₀).2 (norm_nonneg _) (by positivity)
        _ = K * M * S / L ^ (B + 3) * (1 / m₀) := by
            rw [show B + 3 = (B + 1 + 1) + 1 by ring, pow_succ]; field_simp; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hH : ∑ m₀ ∈ Finset.Icc 1 N, (1 : ℝ) / m₀ ≤ 2 * L := by
      refine (BHB.Arith.sum_Icc_one_div_le_one_add_log N).trans ?_
      have : Real.log N ≤ L := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
        · rw [hLdef]; exact Real.log_le_log (by exact_mod_cast h0) hNT
      linarith
    have hMM : M ≤ Mb := by rw [hMbdef]; linarith [le_abs_self M]
    calc K * M * S / L ^ (B + 3) * ∑ m₀ ∈ Finset.Icc 1 N, (1 : ℝ) / m₀ ≤ K * M * S / L ^ (B + 3) * (2 * L) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 2 * K * M * S / L ^ (B + 2) := by rw [show B + 3 = B + 2 + 1 by ring, pow_succ]; field_simp
      _ ≤ 2 * K * Mb * S / L ^ (B + 2) := by gcongr
  have hbadb : ‖∑' j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅), (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤ S / L ^ (B + 2) := by
    refine hbad.2.trans ?_
    have hC₀0 : 0 ≤ C₀ := by
      have h1 := hC₀ 0 le_rfl
      have h2 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans h1
      simpa using h2
    have hBk : (1 + Real.log (g / d : ℕ)) ^ 2 ≤ (1 + L) ^ 2 := by
      have h0 := Real.log_natCast_nonneg (g / d)
      have h1 : Real.log (g / d : ℕ) ≤ L := by rw [hLdef]; exact Real.log_le_log (by exact_mod_cast hgd) hgdT
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hω : (d.primeFactors.card : ℝ) ≤ 2 * L :=
      (show (d.primeFactors.card : ℝ) ≤ Nat.log 2 d by
        exact_mod_cast D9.L3.card_primeFactors_le_log d).trans (by rw [hLdef]; exact D9.L3.natLog_le hT1.le hdT')
    have hpowT : (T ^ (c / 2))⁻¹ * L ^ (B + 11) ≤ 1 := by
      have := hpow T hTT₁
      rwa [← hLdef] at this
    have hτZ : T ^ (c / 2) ≤ (Z : ℝ) := by
      refine le_trans ?_ hZc
      exact Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
    exact bad_final (rd v d Dm) ((Finset.Icc 1 N).filter (fun m => SCU.Qset d Z m = ∅)) hT1 hLdef hL3 (by rw [← hCbdef]; exact hLC) hC₀0 hKd hMb0.le (sq_nonneg _) hBk hS hS₂ hNT
      (Finset.filter_subset _ _)
      (fun m hm => by
        have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
        have h2 : T ≤ π * S := by
          have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith
        linarith)
      (fun m _ => by
        unfold rd; split_ifs
        · exact hvb _
        · simp; linarith)
      (fun m hm hum => SCU.bad_structure hcT hT1 hRR hR'1 hd1 hdT hZ2 hθ'le
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 (by rw [hvdef] at hum; exact hum) (Finset.mem_filter.mp hm).2)
      hZ1 hTc2 hτZ hsqZ hω hpowT
  calc _ ≤ 2 * K * Mb * S / L ^ (B + 2) + S / L ^ (B + 2) := add_le_add hgood hbadb
    _ = (2 * K * Mb + 1) * S / L ^ (B + 2) := by ring
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
