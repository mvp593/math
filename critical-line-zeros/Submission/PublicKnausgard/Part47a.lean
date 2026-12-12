/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part46
section Src_Distinct67_WPA_Pointwise
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem isHermitian_ccStar (W : Fin ν → Window) : (ccStar W).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian
theorem Mfull_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Mfull W ψ T ρ).IsHermitian := by
  have h := (matrix_ineq_i_aux W hψ hT ρ).2.isHermitian
  have h2 := (isHermitian_ccStar W).smul (k := ((Zeta23.zeroMult ρ : ℕ) : ℂ)) (by simp [IsSelfAdjoint])
  have := h.add h2
  simpa using this
def Emat (W : Fin ν → Window) (ψ T : ℝ) (lam : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => Mfull W ψ T ρ j k - ((lam : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ - star (Jwin W ψ T k j ρ))
theorem Emat_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (lam : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Emat W ψ T lam ρ).IsHermitian := by
  have hM := Mfull_isHermitian W hψ hT ρ
  have hG := (Gmat_posSemidef W hψ).isHermitian
  ext j k
  simp only [Emat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have h1 : (starRingEnd ℂ) (Mfull W ψ T ρ k j) = Mfull W ψ T ρ j k := by
    have := congrFun (congrFun hM j) k
    rwa [Matrix.conjTranspose_apply] at this
  have h2 : (starRingEnd ℂ) (Gmat W ψ k j) = Gmat W ψ j k := by
    have := congrFun (congrFun hG j) k
    rwa [Matrix.conjTranspose_apply] at this
  rw [h1, h2]
  ring
theorem Mo_psd_of (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) {μ : ℕ} (hμ : μ ≤ Zeta23.zeroMult ρ) (lam δ : ℝ)
    (hδ : max (lam - 1) 0 * (∑ j, ∑ k, ‖Gmat W ψ j k‖) + ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖ ≤ δ) :
    (Mo W ψ T ρ - (μ : ℂ) • ccStar W + (δ : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef := by
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set cE := ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖
  have h1 := (matrix_ineq_i_aux W hψ hT ρ).2
  have h2 : (((Zeta23.zeroMult ρ - μ : ℕ) : ℂ) • ccStar W).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (cvec W)).smul (by positivity)
  have h3 := posSemidef_smul_add (Gmat W ψ) (Gmat_posSemidef W hψ) (1 - lam)
  have h4 := posSemidef_add_sumNorm (-Emat W ψ T lam ρ) (Emat_isHermitian W hψ hT lam ρ).neg
  have h5 : (((δ - max (lam - 1) 0 * cG - cE : ℝ) : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by
      have : 0 ≤ δ - max (lam - 1) 0 * cG - cE := by linarith
      exact_mod_cast this)
  have hcE : ∑ j, ∑ k, ‖(-Emat W ψ T lam ρ) j k‖ = cE := by simp [cE]
  rw [hcE] at h4
  have hmax : max (-(1 - lam)) 0 = max (lam - 1) 0 := by ring_nf
  rw [hmax] at h3
  change ((((1 - lam : ℝ) : ℂ) • Gmat W ψ + ((max (lam - 1) 0 * cG : ℝ) : ℂ) •
    (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef) at h3
  have hsum := (((h1.add h2).add h3).add h4).add h5
  convert hsum using 1
  ext j k
  simp only [Mo, Emat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.neg_apply]
  rw [Nat.cast_sub hμ]
  push_cast
  ring
end WPA
end Distinct67
end
end Src_Distinct67_WPA_Pointwise
section Src_Distinct67_WPA_ZeroSums
open MeasureTheory Filter
open scoped BigOperators Real
noncomputable section
namespace Distinct67
namespace WPA
theorem localCount : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (t : ℝ) (s : Finset Zeta23.zetaZeroConfig.carrier),
    (∀ z ∈ s, t < (z : ℂ).im ∧ (z : ℂ).im ≤ t + 1) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have h := Zeta23.Tail.LocalCount.ofWindowCount Zeta23.zetaZeroConfig hA₀ hloc
  refine ⟨A₀, hA₀, fun t s hs => ?_⟩
  have := h.window t s hs
  simpa [Zeta23.zetaZeroConfig_mult] using this
theorem count_le : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
    (∀ z ∈ s, |(z : ℂ).im| ≤ Y) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := localCount
  refine ⟨A₀, hA₀, fun Y hY s hs => ?_⟩
  set N : ℕ := ⌈Y⌉₊ + 1
  have hNY : (N : ℝ) ≤ Y + 2 := by
    simp only [N]; push_cast; linarith [Nat.ceil_lt_add_one hY]
  set key : Zeta23.zetaZeroConfig.carrier → ℤ := fun z => ⌈(z : ℂ).im⌉ - 1
  have hkey : ∀ z ∈ s, key z ∈ Finset.Icc (-(N : ℤ)) N := by
    intro z hz
    have h1 := abs_le.mp (hs z hz)
    simp only [key, Finset.mem_Icc]
    constructor
    · have : (-(N : ℤ) : ℝ) ≤ (⌈(z : ℂ).im⌉ : ℝ) - 1 := by
        have := Int.le_ceil (z : ℂ).im
        push_cast; simp only [N]; push_cast
        linarith [Nat.le_ceil Y]
      exact_mod_cast this
    · have h2 : ⌈(z : ℂ).im⌉ ≤ ⌈Y⌉ := Int.ceil_le_ceil h1.2
      have h3 : ⌈Y⌉ ≤ (⌈Y⌉₊ : ℤ) := by
        rw [Int.ceil_le]; push_cast; exact Nat.le_ceil Y
      simp only [N]; push_cast; omega
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∑ z ∈ s with key z = k, (Zeta23.zeroMult (z : ℂ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, A₀ * Real.log (Y + 5) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (hloc k _ fun z hz => ?_).trans ?_
        · simp only [Finset.mem_filter] at hz
          rw [← hz.2]
          simp only [key]
          push_cast
          constructor
          · linarith [Int.ceil_lt_add_one (z : ℂ).im]
          · linarith [Int.le_ceil (z : ℂ).im]
        · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
          have hk' := Finset.mem_Icc.mp hk
          have : |(k : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;> [exact_mod_cast hk'.1; exact_mod_cast hk'.2]
          linarith
    _ = ((2 * N + 1 : ℕ) : ℝ) * (A₀ * Real.log (Y + 5)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
    _ ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
        have hl : 0 ≤ Real.log (Y + 5) := Real.log_nonneg (by linarith)
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A₀) hl]
theorem sum_cw_le (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ z ∈ s, TMA.cw w.h T z ≤ C * T * Real.log T := by
  refine ⟨(|w.kap1| + 1) / (2 * π), by positivity, ?_⟩
  filter_upwards [Distinct855.mass hRH w 1 one_pos, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT s
  have hcw : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  refine (sum_le_hasSum s (fun z _ => hcw z) hv).trans ?_
  have hD := dsc_nonneg_of_one_le hT
  have : v ≤ (w.kap1 + 1) * TMA.Dsc T := by
    have := (abs_le.mp hb).2; nlinarith
  refine this.trans ?_
  unfold TMA.Dsc
  have hL := Real.log_nonneg hT
  have : (w.kap1 + 1) * (T * Real.log T / (2 * π)) ≤ (|w.kap1| + 1) * (T * Real.log T / (2 * π)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self w.kap1]) (by positivity)
  refine this.trans (le_of_eq ?_)
  ring
theorem h_small' (w : TMA.HeightWeight) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2 := by
  obtain ⟨B, hB⟩ := w.h_small
  refine ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
theorem h_large (w : TMA.HeightWeight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≠ 0 → w.h x ≤ C / x ^ 2 := by
  refine ⟨∫ u, ‖deriv (deriv w.k) u‖, integral_nonneg fun _ => norm_nonneg _, fun x hx => ?_⟩
  have h := Zeta23.norm_paperFT_mul_sq_le w.k_contDiff w.k_supp (x : ℂ)
  rw [w.h_eq x, Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w.h_nonneg x), Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [le_div_iff₀ (by positivity)]
  exact h
theorem summable_sq_geom : Summable fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun j => ?_
  simp only [pow_one, pow_zero, one_mul]
  ring
theorem dyadic_tail (w : TMA.HeightWeight) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hh : ∀ x : ℝ, x ≠ 0 → w.h x ≤ Ch / x ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T CQ : ℝ}, 3 ≤ T → 0 ≤ CQ → ∀ Q : Zeta23.zetaZeroConfig.carrier → ℝ,
      (∀ z, 0 ≤ Q z) →
      (∀ U ≥ T, ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z ≤ CQ * U * Real.log U) →
      ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, 2 * π * T < |(z : ℂ).im|) →
        ∑ z ∈ s, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / Real.log T - 1)) ≤
          K * Ch * CQ * T := by
  classical
  set S₂ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
  refine ⟨S₂, hS₂, fun {T CQ} hT hCQ Q hQ hmean s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    linarith
  set L := Real.log T
  have h2π : 0 < 2 * π := by positivity
  set y : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => |(z : ℂ).im| / (2 * π * T)
  set jz : Zeta23.zetaZeroConfig.carrier → ℕ := fun z => Nat.log 2 ⌊y z⌋₊
  have hy1 : ∀ z ∈ s, 1 < y z := fun z hz => by
    simp only [y]; rw [lt_div_iff₀ (by positivity), one_mul]; exact hs z hz
  have hfl : ∀ z ∈ s, ⌊y z⌋₊ ≠ 0 := fun z hz => by
    have := hy1 z hz
    exact Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr this.le)
  have hlow : ∀ z ∈ s, (2 : ℝ) ^ jz z ≤ y z := fun z hz => by
    have h1 := Nat.pow_log_le_self 2 (hfl z hz)
    have h2 : (2 : ℝ) ^ jz z ≤ (⌊y z⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith [hy1 z hz]))
  have hup : ∀ z ∈ s, y z < 2 ^ (jz z + 1) := fun z hz => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y z⌋₊
    have h2 : (⌊y z⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (jz z + 1) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (y z)]
  set U : ℕ → ℝ := fun j => 2 ^ j * (2 * π * T)
  have hU0 : ∀ j, 0 < U j := fun j => by positivity
  have hUT : ∀ j, T ≤ U j := fun j => by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : T ≤ 2 * π * T := by nlinarith [Real.pi_gt_three]
    exact h2.trans (le_mul_of_one_le_left (by positivity) h1)
  have hblock : ∀ j ∈ s.image jz, ∑ z ∈ s with jz z = j,
      TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
    intro j _
    set F := s.filter (fun z => jz z = j)
    have hFs : ∀ z ∈ F, U j ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U j := by
      intro z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hz, rfl⟩ := hz
      have h1 := hlow z hz
      have h2 := hup z hz
      simp only [y] at h1 h2
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      simp only [U]
      constructor
      · linarith
      · rw [pow_succ] at h2; linarith
    have hm := hmean (U j) (hUT j) F hFs
    have hpt : ∀ z ∈ F, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L)) := by
      intro z hz
      have ⟨h1, h2⟩ := hFs z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hzs, hj⟩ := hz
      have hγ0 : 0 < |(z : ℂ).im| := lt_of_lt_of_le (hU0 j) h1
      have hlam : Real.log (|(z : ℂ).im| / (2 * π)) / L - 1 = Real.log (y z) / L := by
        simp only [y]
        rw [div_sub_one (by linarith), Real.log_div hγ0.ne' (by positivity),
          Real.log_div hγ0.ne' (by positivity), Real.log_mul (by positivity) hT0.ne']
        ring
      have hlog : Real.log (y z) ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have := Real.log_le_log (by linarith [hy1 z hzs]) (le_of_lt (hup z hzs))
        rw [Real.log_pow, hj] at this
        push_cast at this
        linarith
      have hlam0 : 0 ≤ Real.log (y z) / L := div_nonneg (Real.log_nonneg (hy1 z hzs).le) (by linarith)
      have hcw : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) := by
        unfold TMA.cw
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hx : (z : ℂ).im / T ≠ 0 := div_ne_zero (fun h => by rw [h, abs_zero] at hγ0; linarith) hT0.ne'
        refine (hh _ hx).trans ?_
        rw [div_pow, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : U j ^ 2 ≤ ((z : ℂ).im) ^ 2 := by
          rw [← sq_abs (z : ℂ).im]; exact pow_le_pow_left₀ (hU0 j).le h1 2
        exact this
      rw [hlam]
      have hQz := hQ z
      have hcw0 : 0 ≤ TMA.cw w.h T z := mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
      calc TMA.cw w.h T z * (Q z * (Real.log (y z) / L))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) * (Q z * (((j : ℝ) + 1) * Real.log 2 / L)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    have hlogU : Real.log (U j) ≤ ((j : ℝ) + 1) * (L + 2) := by
      simp only [U]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hT0.ne']
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hl2π : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have hl2 : Real.log 2 * 3 ≤ 2 * π := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); nlinarith [Real.pi_gt_three]
    have hUj : U j = 2 ^ j * (2 * π * T) := rfl
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hhalf : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
    rw [hhalf]
    have hpos : 0 < U j := hU0 j
    have hlU0 : 0 ≤ Real.log (U j) := Real.log_nonneg (by linarith [hUT j])
    calc CQ * U j * Real.log (U j) * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L))
        = Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * Real.log (U j) / (U j * L) := by
          field_simp
      _ ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) / (U j * L) := by
          gcongr
      _ ≤ Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) := by
          have hL2 : L + 2 ≤ 3 * L := by linarith
          have hA : 0 ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
          have : Real.log 2 * (L + 2) ≤ 2 * π * L := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
          have e : Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) * (U j * L) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (2 * π * L) := by rw [hUj]; field_simp
          have e' : Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (Real.log 2 * (L + 2)) := by ring
          rw [div_le_iff₀ (by positivity), e, e']
          exact mul_le_mul_of_nonneg_left this hA
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem jz hz)]
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum]
  calc Ch * CQ * T * ∑ j ∈ s.image jz, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j ≤ Ch * CQ * T * S₂ :=
        mul_le_mul_of_nonneg_left (summable_sq_geom.sum_le_tsum _ fun j _ => by positivity) (by positivity)
    _ = S₂ * Ch * CQ * T := by ring
end WPA
end Distinct67
end
end Src_Distinct67_WPA_ZeroSums
section Src_Distinct67_WPB_FlatEuler
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB.FL
def fw (c : ℕ → ℝ) (n : ℕ) : ℝ := (∏ p ∈ n.primeFactors, c p) / n
theorem fw_one (c : ℕ → ℝ) : fw c 1 = 1 := by simp [fw]
theorem fw_mul (c : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) : fw c (m * n) = fw c m * fw c n := by
  unfold fw
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors, Nat.cast_mul, mul_div_mul_comm]
theorem fw_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (n : ℕ) : 0 ≤ fw c n :=
  div_nonneg (Finset.prod_nonneg fun p _ => hc p) (Nat.cast_nonneg n)
theorem fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fw c (p ^ e) = if e = 0 then 1 else c p * ((p:ℝ)⁻¹) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [fw]
  · rw [if_neg he.ne', fw, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton, Nat.cast_pow,
      inv_pow, div_eq_mul_inv]
theorem hasSum_fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e => fw c (p ^ e)) (1 + c p / ((p:ℝ) - 1)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hr1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have key : (fun e => fw c (p ^ e)) =
      fun e => c p * ((p:ℝ)⁻¹) ^ e + (if e = 0 then 1 - c p else 0) := by
    funext e; rw [fw_prime_pow c hp]; split_ifs with he <;> simp [he]
  rw [key]
  have := (hg.mul_left (c p)).add (hasSum_ite_eq 0 (1 - c p))
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h1r : (1 - (p:ℝ)⁻¹) = ((p:ℝ) - 1) / p := by field_simp
  have hv : 1 + c p / ((p:ℝ) - 1) = c p * (1 - (p:ℝ)⁻¹)⁻¹ + (1 - c p) := by
    rw [h1r, inv_div]
    field_simp
    ring
  rw [hv]
  exact this
theorem summable_norm_fw_prime_pow {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖fw c (p ^ e)‖) :=
  (hasSum_fw_prime_pow c hp).summable.congr fun _ => (Real.norm_of_nonneg (fw_nonneg hc _)).symm
theorem sum_fw_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (X : ℕ) (s : Finset ℕ)
    (hs : ∀ p, p.Prime → p ≤ X → p ∈ s) :
    ∑ n ∈ Finset.Icc 1 X, fw c n ≤ ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) := by
  classical
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fw c) (fw_one c) (fun h => fw_mul c h) (fun hp => summable_norm_fw_prime_pow hc hp) s
  have hprod : ∏ p ∈ s with p.Prime, ∑' e : ℕ, fw c (p ^ e) =
      ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) :=
    Finset.prod_congr rfl fun p hp => (hasSum_fw_prime_pow c (Finset.mem_filter.mp hp).2).tsum_eq
  rw [hprod] at hS
  have hmem : ∀ n ∈ Finset.Icc 1 X, n ∈ Nat.factoredNumbers s := by
    intro n hn
    obtain ⟨h1, hX⟩ := Finset.mem_Icc.mp hn
    refine Nat.mem_factoredNumbers.mpr ⟨by omega, fun p hp => ?_⟩
    exact hs p (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)).trans hX)
  rw [← Finset.sum_subtype_of_mem (fw c) hmem]
  exact sum_le_hasSum _ (fun i _ => fw_nonneg hc _) hS
def cupd (c : ℕ → ℝ) (p : ℕ) (q : ℕ) : ℝ := if q = p then 1 else c q
theorem cupd_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (p q : ℕ) : 0 ≤ cupd c p q := by
  unfold cupd; split_ifs
  · exact zero_le_one
  · exact hc q
theorem fw_sq_mul (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    fw c (p * p * k) = c p / ((p:ℝ) * p) * fw (cupd c p) k := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpf : (p * p * k).primeFactors = insert p k.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp0 hp0) hk, Nat.primeFactors_mul hp0 hp0, hp.primeFactors,
      Finset.union_idempotent, Finset.insert_eq]
  have h1 : ∏ q ∈ (p * p * k).primeFactors, c q = c p * ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [hpf, ← Finset.mul_prod_erase (insert p k.primeFactors) c (Finset.mem_insert_self p _),
      Finset.erase_insert_eq_erase]
  have h2 : ∏ q ∈ k.primeFactors, cupd c p q = ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [← Finset.prod_erase k.primeFactors (f := cupd c p) (a := p) (by simp [cupd])]
    exact Finset.prod_congr rfl fun q hq => by simp [cupd, Finset.ne_of_mem_erase hq]
  unfold fw
  rw [h1, h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
theorem prod_cupd_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1)) := by
  classical
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr1 : 1 ≤ (p:ℝ) / ((p:ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfac : ∀ q ∈ s.filter Nat.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := by
    intro q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    by_cases hqp : q = p
    · subst hqp
      simp only [cupd, if_true]
      have hcq : 0 ≤ c q / ((q:ℝ) - 1) := div_nonneg (hc q) (by linarith)
      have e1 : 1 + 1 / ((q:ℝ) - 1) = (q:ℝ) / ((q:ℝ) - 1) := by
        field_simp [show (q:ℝ) - 1 ≠ 0 by linarith]; ring
      rw [e1]
      nlinarith
    · simp [cupd, hqp]
  calc ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1))
      ≤ ∏ q ∈ s with q.Prime, ((1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1)) := by
        refine Finset.prod_le_prod (fun q hq => ?_) hfac
        have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have := div_nonneg (cupd_nonneg hc p q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
        linarith
    _ = (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) *
          ∏ q ∈ s with q.Prime, (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := Finset.prod_mul_distrib
    _ ≤ (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) * ((p:ℝ) / ((p:ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left
        · rw [Finset.prod_ite_eq']; split_ifs
          · exact le_rfl
          · exact hr1
        · refine Finset.prod_nonneg fun q hq => ?_
          have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          have := div_nonneg (hc q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
          linarith
    _ = _ := mul_comm _ _
end Distinct67.WPB.FL
end
end Src_Distinct67_WPB_FlatEuler
section Src_Distinct67_WPB_Flat
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB
namespace FL
open LowBand.MertensAux
def K0 : ℝ := 1 + (KM + 2 * KU) / Real.log 2
theorem un_nonneg {T : ℝ} (hT : 2 ≤ T) (n : ℕ) : 0 ≤ un T n :=
  div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos (by linarith)).le
theorem prime_PU {T : ℝ} {q : ℕ} (hq : q ∈ PU T) : q.Prime := (Finset.mem_filter.mp hq).2
theorem prod_un_le {T : ℝ} (hT : 2 ≤ T) :
    ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1)) ≤ Real.exp K0 := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hterm : ∀ p ∈ PU T, 0 ≤ un T p / ((p:ℝ) - 1) := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (prime_PU hp).two_le
    exact div_nonneg (un_nonneg hT p) (by linarith)
  calc ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1))
      ≤ ∏ p ∈ PU T with p.Prime, Real.exp (un T p / ((p:ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
        · linarith [hterm p (Finset.mem_filter.mp hp).1]
        · linarith [Real.add_one_le_exp (un T p / ((p:ℝ) - 1))]
    _ = Real.exp (∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp K0 := by
        apply Real.exp_le_exp.mpr
        have hKM := KM_pos
        have hKU := KU_nonneg
        have hsub : ∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1) ≤ ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => hterm p hp)
        have heq : ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) =
            (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => by unfold un; ring
        have hM := sum_w_le (z := T) (by linarith)
        have h1 : (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T ≤
            (Real.log T + KM + 2 * KU) / Real.log T := div_le_div_of_nonneg_right hM hlogT.le
        have h2 : (Real.log T + KM + 2 * KU) / Real.log T = 1 + (KM + 2 * KU) / Real.log T := by
          field_simp; ring
        have h3 : (KM + 2 * KU) / Real.log T ≤ (KM + 2 * KU) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hlog2 hle
        unfold K0
        linarith
theorem mem_PU_of_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) :
    ∀ p, p.Prime → p ≤ X → p ∈ PU T := fun p hp hpX =>
  (mem_PU (by linarith)).mpr ⟨hp, le_trans (by exact_mod_cast hpX) hX⟩
theorem sum_dvd_sq_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) ≤
      Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
  classical
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hc := un_nonneg hT
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 X).filter (fun n => p * p ∣ n) ⊆ (Finset.Icc 1 X).image (fun k => p * p * k) := by
    intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_image.mpr ⟨n / (p * p), Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hd⟩
    · rcases Nat.eq_zero_or_pos (n / (p * p)) with h | h
      · have := Nat.mul_div_cancel' hd; rw [h, mul_zero] at this; omega
      · exact h
    · exact (Nat.div_le_self n _).trans hnX
  have hinj : Set.InjOn (fun k => p * p * k) (Finset.Icc 1 X : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp h
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p * p ∣ n), fw (un T) n
      ≤ ∑ n ∈ (Finset.Icc 1 X).image (fun k => p * p * k), fw (un T) n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => fw_nonneg hc n)
    _ = ∑ k ∈ Finset.Icc 1 X, fw (un T) (p * p * k) := Finset.sum_image hinj
    _ = ∑ k ∈ Finset.Icc 1 X, un T p / ((p:ℝ) * p) * fw (cupd (un T) p) k :=
        Finset.sum_congr rfl fun k hk =>
          fw_sq_mul (un T) hp (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = un T p / ((p:ℝ) * p) * ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k := by rw [Finset.mul_sum]
    _ ≤ un T p / ((p:ℝ) * p) * ((p:ℝ) / ((p:ℝ) - 1) * Real.exp K0) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hc p) (by positivity))
        calc ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k
            ≤ ∏ q ∈ PU T with q.Prime, (1 + cupd (un T) p q / ((q:ℝ) - 1)) :=
              sum_fw_le (cupd_nonneg hc p) X (PU T) (mem_PU_of_le hT hX)
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ PU T with q.Prime, (1 + un T q / ((q:ℝ) - 1)) :=
              prod_cupd_le hc (PU T) hp
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * Real.exp K0 :=
              mul_le_mul_of_nonneg_left (prod_un_le hT) (div_nonneg (by linarith) (by linarith))
    _ = Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
        unfold un
        have hp0 : (p:ℝ) ≠ 0 := by positivity
        have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
        field_simp
end FL
open FL LowBand.MertensAux
theorem flat_sum : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ Finset.Icc 1 X, (∏ p ∈ n.primeFactors, un T p) / n ≤ B := by
  refine ⟨Real.exp K0, fun T hT X hX => ?_⟩
  exact (sum_fw_le (un_nonneg hT) X (PU T) (mem_PU_of_le hT hX)).trans (prod_un_le hT)
theorem flat_sum_nonsq : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n ≤
      B / Real.log T := by
  classical
  refine ⟨2 * KU * Real.exp K0, fun T hT X hX => ?_⟩
  have hc := un_nonneg hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hP : ∀ q ∈ PU T, q.Prime := fun q hq => prime_PU hq
  have hpt : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
      fw (un T) n ≤ ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
    intro n hn
    obtain ⟨hn, hsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hd⟩ := hsq
    have hpn : p ≤ n := (Nat.le_mul_of_pos_right p hp.pos).trans (Nat.le_of_dvd (by omega) hd)
    have hmem : p ∈ PU T := mem_PU_of_le hT hX p hp (hpn.trans hnX)
    have := Finset.single_le_sum (f := fun p => if p * p ∣ n then fw (un T) n else 0)
      (fun q _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl) hmem
    simpa [hd] using this
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), fw (un T) n := rfl
    _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
          ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl
    _ = ∑ p ∈ PU T, ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) :=
        Finset.sum_le_sum fun p hp => sum_dvd_sq_le hT hX (hP p hp)
    _ = (∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) * (Real.exp K0 / Real.log T) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * KU * (Real.exp K0 / Real.log T) :=
        mul_le_mul_of_nonneg_right (sum_prime_aux_le (PU T) hP) (div_nonneg (Real.exp_pos _).le hlogT.le)
    _ = 2 * KU * Real.exp K0 / Real.log T := by ring
end Distinct67.WPB
end
end Src_Distinct67_WPB_Flat
section Src_Distinct67_WPB_WordAF
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB
def letterCoef (ψ T : ℝ) : Letter → ℕ → ℝ
  | Letter.J σ h, n => if n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ then
      ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T else 0
  | Letter.A d K h, n => ∑ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
      (∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))
theorem letterCoef_zero (ψ T : ℝ) (L : Letter) : letterCoef ψ T L 0 = 0 := by
  cases L with
  | J σ h => simp [letterCoef]
  | A d K h =>
    simp only [letterCoef]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hmem := (Finset.mem_filter.mp hp1).1
    rw [Fintype.mem_piFinset] at hmem
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp2
    have := (Finset.mem_filter.mp (hmem i)).1
    simp [hi] at this
def letterAF (ψ T : ℝ) (L : Letter) : ArithmeticFunction ℝ := ⟨letterCoef ψ T L, letterCoef_zero ψ T L⟩
@[simp] theorem letterAF_apply (ψ T : ℝ) (L : Letter) (n : ℕ) : letterAF ψ T L n = letterCoef ψ T L n := rfl
def wordAF (ψ T : ℝ) (W : Word) : ArithmeticFunction ℝ := (W.map (letterAF ψ T)).prod
@[simp] theorem wordAF_zero (ψ T : ℝ) : wordAF ψ T 0 = 1 := by
  simp only [wordAF, Multiset.map_zero, Multiset.prod_zero]
theorem wordAF_cons (ψ T : ℝ) (L : Letter) (W : Word) :
    wordAF ψ T (L ::ₘ W) = letterAF ψ T L * wordAF ψ T W := by
  simp [wordAF, Multiset.map_cons, Multiset.prod_cons]
def letterDeg : Letter → ℕ
  | Letter.J _ _ => 1
  | Letter.A d _ _ => d
def wordDeg (W : Word) : ℕ := (W.map letterDeg).sum
@[simp] theorem wordDeg_zero : wordDeg 0 = 0 := by simp [wordDeg]
theorem wordDeg_cons (L : Letter) (W : Word) : wordDeg (L ::ₘ W) = letterDeg L + wordDeg W := by
  simp [wordDeg]
end Distinct67.WPB
end
end Src_Distinct67_WPB_WordAF
section Src_Distinct67_WPB_WordEval
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB.WE
open Distinct67 Distinct67.WPB
def dsum (f : ArithmeticFunction ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
theorem dsum_mul (a b : ArithmeticFunction ℝ) (N₁ N₂ N : ℕ) (s : ℂ)
    (ha : ∀ n, a n ≠ 0 → n ≤ N₁) (hb : ∀ n, b n ≠ 0 → n ≤ N₂) (hN : N₁ * N₂ ≤ N) :
    dsum a N₁ s * dsum b N₂ s = dsum (a * b) N s := by
  classical
  unfold dsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂, (fun x : ℕ × ℕ => x.1 * x.2) x ∈ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    exact (Nat.mul_le_mul hx.1.2 hx.2.2).trans hN
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  calc ∑ x ∈ (Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂).filter (fun x : ℕ × ℕ => x.1 * x.2 = k),
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s))
        = ∑ x ∈ k.divisorsAntidiagonal,
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s)) := by
          apply Finset.sum_subset
          · intro x hx
            simp only [Finset.mem_filter] at hx
            rw [Nat.mem_divisorsAntidiagonal]
            exact ⟨hx.2, hk0⟩
          · intro x hx hx'
            have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
            have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
            rw [Nat.mem_divisorsAntidiagonal] at hx
            by_cases h1 : a x.1 = 0
            · simp [h1]
            by_cases h2 : b x.2 = 0
            · simp [h2]
            exfalso
            apply hx'
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨by omega, ha _ h1⟩, ⟨by omega, hb _ h2⟩⟩, hx.1⟩
      _ = ∑ x ∈ k.divisorsAntidiagonal, ((a x.1 * b x.2 : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Nat.mem_divisorsAntidiagonal] at hx
          rw [← hx.1, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
          push_cast
          ring
theorem mem_primeTuples {d : ℕ} {X : ℝ} {p : Fin d → ℕ} (hp : p ∈ primeTuples d X) :
    (∀ i, (p i).Prime) ∧ StrictMono p ∧ ((∏ i, p i : ℕ) : ℝ) ≤ X := by
  unfold primeTuples at hp
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
  exact ⟨fun i => (Finset.mem_filter.mp (hp.1 i)).2, hp.2.1, hp.2.2⟩
theorem prod_primes_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => (hp i).pos
theorem letter_eval_eq (ψ T : ℝ) (L : Letter) (s : ℂ) :
    L.eval ψ T s = dsum (letterAF ψ T L) ⌊T ^ (ψ * L.len)⌋₊ s := by
  cases L with
  | J σ h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos hn]
  | A d K h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    have hmaps : ∀ p ∈ primeTuples d (T ^ (ψ * h)), (fun p : Fin d → ℕ => ∏ i, p i) p ∈
        Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ := by
      intro p hp
      obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp
      exact Finset.mem_Icc.mpr ⟨prod_primes_pos hpr, Nat.le_floor hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
theorem letterAF_support (ψ T : ℝ) (hT : 1 < T) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * L.len) := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      refine ⟨h1, ?_⟩
      have h0 : 0 ≤ T ^ (ψ * h) := Real.rpow_nonneg (by linarith) _
      exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp1
    rw [← hp2]
    exact ⟨prod_primes_pos hpr, hle⟩
theorem word_len_cons (L : Letter) (W : Word) : Word.len (L ::ₘ W) = L.len + W.len := by
  simp [Word.len]
theorem word_eval_cons (ψ T : ℝ) (s : ℂ) (L : Letter) (W : Word) :
    Word.eval ψ T s (L ::ₘ W) = L.eval ψ T s * W.eval ψ T s := by
  simp [Word.eval]
theorem wordAF_support' (ψ T : ℝ) (hT : 1 < T) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp [Word.len]
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_support ψ T hT L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, word_len_cons]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [Nat.cast_mul, mul_add, Real.rpow_add (by linarith)]
    exact mul_le_mul h1.2 h2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
theorem floor_mul_floor_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋₊ * ⌊y⌋₊ ≤ ⌊x * y⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact mul_le_mul (Nat.floor_le hx) (Nat.floor_le hy) (Nat.cast_nonneg _) hx
theorem word_eval_eq' (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = dsum (wordAF ψ T W) ⌊T ^ (ψ * W.len)⌋₊ s := by
  induction W using Multiset.induction_on with
  | empty =>
    simp [Word.eval, Word.len, dsum, ArithmeticFunction.one_apply]
  | cons L W ih =>
    rw [word_eval_cons, ih, letter_eval_eq, wordAF_cons]
    apply dsum_mul
    · intro n hn
      exact Nat.le_floor (letterAF_support ψ T hT L n hn).2
    · intro n hn
      exact Nat.le_floor (wordAF_support' ψ T hT W n hn).2
    · rw [word_len_cons, mul_add, Real.rpow_add (by linarith)]
      exact floor_mul_floor_le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
theorem range_eq_primeFactors {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) :
    Set.range p = ↑(∏ i, p i).primeFactors := by
  have hn : (∏ i, p i) ≠ 0 := (prod_primes_pos hp).ne'
  ext q
  simp only [Set.mem_range, Finset.mem_coe, Nat.mem_primeFactors_of_ne_zero hn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨hp i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  · rintro ⟨hq, hdvd⟩
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hi).symm⟩
theorem letterAF_primeFactors (ψ T : ℝ) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    n.primeFactors.card ≤ letterDeg L := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · rw [if_pos hmem] at hn
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0; apply hn; rw [h0]; simp
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
      rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, -⟩ := mem_primeTuples hp1
    rw [← hp2]
    have h := range_eq_primeFactors hpr
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
    rw [← Finset.coe_inj.mp h]
    exact Finset.card_image_le.trans (by simp)
theorem wordAF_primeFactors' (ψ T : ℝ) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → n.primeFactors.card ≤ wordDeg W := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_primeFactors ψ T L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, Nat.primeFactors_mul hx1 hx2, wordDeg_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
theorem un_nonneg {T : ℝ} (hT : 1 < T) (p : ℕ) : 0 ≤ un T p :=
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hT).le
def B (T : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, un T p, by simp⟩
theorem B_apply {T : ℝ} {n : ℕ} (hn : n ≠ 0) : B T n = ∏ p ∈ n.primeFactors, un T p := by
  show (if n = 0 then 0 else _) = _
  rw [if_neg hn]
theorem B_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ B T n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [B_apply hn]
    exact Finset.prod_nonneg fun p _ => un_nonneg hT p
theorem B_one (T : ℝ) : B T 1 = 1 := by
  rw [B_apply one_ne_zero]
  simp
theorem B_mult (T : ℝ) : (B T).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨B_one T, fun {m n} hm hn hmn => ?_⟩
  rw [B_apply (Nat.mul_ne_zero hm hn), B_apply hm, B_apply hn, Nat.Coprime.primeFactors_mul hmn,
    Finset.prod_union hmn.disjoint_primeFactors]
theorem B_prime_pow (T : ℝ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ≠ 0) : B T (p ^ j) = un T p := by
  rw [B_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hj hp, Finset.prod_singleton]
theorem BB_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ (B T * B T) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (B_nonneg hT _) (B_nonneg hT _)
theorem BB_prime_pow_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0)
    (hle : ((p ^ k : ℕ) : ℝ) ≤ T) : (B T * B T) (p ^ k) ≤ 3 * un T p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hu := un_nonneg hT p
  have hmu : ((m : ℝ) + 1) * un T p ≤ 1 := by
    unfold un
    rw [← mul_div_assoc, div_le_one (Real.log_pos hT)]
    have : ((m : ℝ) + 1) * Real.log p = Real.log ((p ^ (m + 1) : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [this]
    exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) hle
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => B T i * B T j),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ j ∈ Finset.range m,
      B T (p ^ (j + 1)) * B T (p ^ (m + 1) / p ^ (j + 1)) = un T p * un T p := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.pow_div (by omega) hp.pos, B_prime_pow T hp (by omega), B_prime_pow T hp (by omega)]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_zero, Nat.div_one,
    Nat.div_self (pow_pos hp.pos _), B_one, B_prime_pow T hp (by omega)]
  nlinarith
theorem BB_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ≠ 0) (hle : (n : ℝ) ≤ T) :
    (B T * B T) n ≤ 3 ^ n.primeFactors.card * B T n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ ((B_mult T).mul (B_mult T)) hn,
    B_apply hn, Finsupp.prod, Nat.support_factorization, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    exact BB_nonneg hT _
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    apply BB_prime_pow_le hT hp'
    · exact (hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).ne'
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))).trans hle
theorem letter_bound (ψ : ℝ) (hψ : 0 < ψ) (L : Letter) (hL : L.Regular) :
    ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |letterAF ψ T L n| ≤ C * B T n := by
  cases L with
  | J σ h =>
    obtain ⟨-, -, hreg, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM' : ∀ x, |σ x| ≤ M := fun x => hM (fun _ => x)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
    refine ⟨ψ⁻¹ * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    split_ifs with hmem
    · by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · rw [hΛ]
        simp only [zero_mul, zero_div, abs_zero]
        positivity
      · obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
        rw [B_prime_pow T hp hk.ne', ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hlogT := Real.log_pos hT
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hlogp, abs_of_pos hlogT, abs_of_pos (inv_pos.mpr hψ)]
        have hσ := hM' (un T (p ^ k) / ψ)
        have hu : 0 ≤ Real.log p / Real.log T := div_nonneg hlogp hlogT.le
        calc Real.log p * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) / Real.log T
            = (Real.log p / Real.log T) * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) := by ring
          _ ≤ (Real.log p / Real.log T) * (ψ⁻¹ * M) := by gcongr
          _ = ψ⁻¹ * M * un T p := by unfold un; ring
    · simp only [abs_zero]
      positivity
  | A d K h =>
    obtain ⟨-, -, -, hreg, -, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine ⟨ψ⁻¹ ^ d * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    have hcard : ((primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      obtain ⟨hqr, hqm, -⟩ := mem_primeTuples hq1
      rw [← hpm.range_inj hqm, range_eq_primeFactors hpr, range_eq_primeFactors hqr, hp2, hq2]
    have hterm : ∀ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
        |(∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))| ≤ ψ⁻¹ ^ d * M * B T n := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      have hn0 : n ≠ 0 := hp2 ▸ (prod_primes_pos hpr).ne'
      have hprod : ∏ i, un T (p i) = B T n := by
        rw [B_apply hn0, ← hp2]
        have h := range_eq_primeFactors hpr
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
        rw [← Finset.coe_inj.mp h, Finset.prod_image (fun i _ j _ hij => hpm.injective hij)]
      rw [hprod, abs_mul, abs_of_nonneg hB, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ψ⁻¹ ^ d)]
      have hK := hM (fun i => un T (p i) / ψ)
      calc B T n * (ψ⁻¹ ^ d * |K (fun i => un T (p i) / ψ)|) ≤ B T n * (ψ⁻¹ ^ d * M) := by gcongr
        _ = ψ⁻¹ ^ d * M * B T n := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
theorem letter_len_pos {L : Letter} (hL : L.Regular) : 0 < L.len := by
  cases L with
  | J σ h => exact hL.1
  | A d K h => exact hL.2.1
theorem word_len_nonneg {W : Word} (hW : W.Regular) : 0 ≤ W.len := by
  unfold Word.len
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨L, hL, rfl⟩ := Multiset.mem_map.mp hx
  exact (letter_len_pos (hW L hL)).le
theorem word_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) :
    W.Regular → W.len ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |wordAF ψ T W n| ≤ C * B T n := by
  induction W using Multiset.induction_on with
  | empty =>
    intro _ _
    refine ⟨1, zero_le_one, fun T hT n => ?_⟩
    simp only [wordAF_zero, ArithmeticFunction.one_apply]
    split_ifs with h
    · subst h
      rw [B_one]
      simp
    · rw [abs_zero, one_mul]
      exact B_nonneg hT n
  | cons L W ih =>
    intro hW hl
    have hL : L.Regular := hW L (Multiset.mem_cons_self L W)
    have hWs : Word.Regular W := fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL')
    have hLpos : 0 < L.len := letter_len_pos hL
    have hWnn : 0 ≤ Word.len W := word_len_nonneg hWs
    have hl' := hl
    rw [word_len_cons] at hl'
    obtain ⟨CW, hCW, hWb⟩ := ih hWs (by linarith)
    obtain ⟨CL, hCL, hLb⟩ := letter_bound ψ hψ L hL
    refine ⟨CL * CW * 3 ^ wordDeg (L ::ₘ W), by positivity, fun T hT n => ?_⟩
    by_cases hn : wordAF ψ T (L ::ₘ W) n = 0
    · rw [hn, abs_zero]
      exact mul_nonneg (by positivity) (B_nonneg hT n)
    have hsupp := wordAF_support' ψ T hT (L ::ₘ W) n hn
    have hK1 := wordAF_primeFactors' ψ T (L ::ₘ W) n hn
    have hn0 : n ≠ 0 := by have := hsupp.1; omega
    have hnT : (n : ℝ) ≤ T := by
      refine hsupp.2.trans ?_
      have hexp : ψ * Word.len (L ::ₘ W) ≤ 1 := by
        rw [word_len_cons]
        calc ψ * (L.len + Word.len W) ≤ 1 * (L.len + Word.len W) := by gcongr
          _ ≤ 1 := by linarith
      calc T ^ (ψ * Word.len (L ::ₘ W)) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT.le hexp
        _ = T := Real.rpow_one T
    rw [wordAF_cons, ArithmeticFunction.mul_apply]
    calc |∑ x ∈ n.divisorsAntidiagonal, letterAF ψ T L x.1 * wordAF ψ T W x.2|
        ≤ ∑ x ∈ n.divisorsAntidiagonal, |letterAF ψ T L x.1 * wordAF ψ T W x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (CL * B T x.1) * (CW * B T x.2) := by
          gcongr with x hx
          rw [abs_mul]
          exact mul_le_mul (hLb T hT x.1) (hWb T hT x.2) (abs_nonneg _) (mul_nonneg hCL (B_nonneg hT _))
      _ = CL * CW * (B T * B T) n := by
          rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ CL * CW * (3 ^ n.primeFactors.card * B T n) := by
          gcongr
          exact BB_le hT hn0 hnT
      _ ≤ CL * CW * 3 ^ wordDeg (L ::ₘ W) * B T n := by
          rw [← mul_assoc]
          have := B_nonneg hT n
          gcongr
          norm_num
end Distinct67.WPB.WE
namespace Distinct67.WPB
theorem wordAF_support (ψ T : ℝ) (hT : 1 < T) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) :=
  WE.wordAF_support' ψ T hT W n hn
theorem word_eval_eq (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * W.len)⌋₊, ((wordAF ψ T W n : ℝ) : ℂ) * (n : ℂ) ^ (-s) :=
  WE.word_eval_eq' ψ T hT W s
theorem wordAF_primeFactors (ψ T : ℝ) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    n.primeFactors.card ≤ wordDeg W :=
  WE.wordAF_primeFactors' ψ T W n hn
theorem wordAF_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ, |wordAF ψ T W n| ≤ C * ∏ p ∈ n.primeFactors, un T p := by
  obtain ⟨C, hC, hb⟩ := WE.word_bound ψ hψ hψ1 W hW hl
  refine ⟨C, fun T hT n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hC
  · rw [← WE.B_apply hn]
    exact hb T hT n
end Distinct67.WPB
end
end Src_Distinct67_WPB_WordEval
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
