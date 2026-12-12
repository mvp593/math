/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49
section Src_Distinct67_WPD_LongRed_Explicit
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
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
theorem trace_identityG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) (D : NData) :
    zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) := by
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  let K := Krange D.L.θ T
  let P := D.S T
  let Dm := Mrange (Xtr T)
  let S := K ×ˢ (P ×ˢ Dm)
  let a := bcoefP D.L.P D.L.θ T
  let b := D.v T
  let c := dco (Xtr T)
  let coef (i : ℕ × ℕ × ℕ) := ((a i.1*b i.2.1*c i.2.2 : ℝ):ℂ)
  let atom (i : ℕ × ℕ × ℕ) (s : ℂ) := ((i.2.2*i.1:ℕ):ℂ)^(-s)*(starRingEnd ℂ) ((i.2.1:ℂ)^(-s))
  have hfun : (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      fun s => ∑ i ∈ S, coef i*atom i s := by
    funext s
    unfold Dtr BmolP NData.V D9.dirPoly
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
    ← bcoefP_eq_mollifier D.L hT₁ (Finset.mem_Icc.mp hk).1]
  dsimp only [coef,a,b,c]
  push_cast; ring
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Explicit
section Src_Distinct67_WPD_LongRed_Reduction
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace L1
theorem norm5 (a b c d e : ℂ) : ‖a + b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a + b + c - d) e
  have h2 := norm_sub_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith
theorem zv_add_zd (hRH : RiemannHypothesis) (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.ZV w T +
      zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))‖ ≤ C * T := by
  obtain ⟨C,hC,hc⟩ := ReflectedDerivative.perturbation hRH w
  obtain ⟨Bz,hBz⟩ := norm_deriv_zeta_le
  refine ⟨C * (4 * D.M), ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  have hM := D.hM.1
  have hMT : 0 ≤ 4 * D.M * T := mul_nonneg (mul_nonneg (by norm_num) hM) hT₀.le
  let V : ℂ → ℂ := fun s => BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
  have hv : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ 4 * D.M * T := by
    intro ρ
    have hb := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le zero_le_one (subset_refl (Krange D.L.θ T))
      (bcoefP D.L.P D.L.θ T) (fun k hk => abs_bcoef_le D hT₁ hk) (ρ:ℂ).im
    have hvv := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hM (D.hS T hT)
      (D.v T) (fun n _ => D.hM.2 T hT n) (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at hb hvv
    change ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly (D.S T) (D.v T) ρ)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    unfold BmolP D9.dirPoly
    apply (mul_le_mul hb hvv (norm_nonneg _) (by positivity)).trans
    have hex : T ^ (D.L.θ/2) * T ^ (D.h/2) ≤ T := by
      rw [← Real.rpow_add hT₀]
      have h₁ := D.hh₁
      have h₂ := D.L.hθ'
      exact (Real.rpow_le_rpow_of_exponent_le hT₁.le (show D.L.θ/2 + D.h/2 ≤ 1 by linarith)).trans_eq
        (Real.rpow_one T)
    calc 2 * 1 * T ^ (D.L.θ/2) * (2 * D.M * T ^ (D.h/2)) = 4 * D.M * (T ^ (D.L.θ/2) * T ^ (D.h/2)) := by ring
      _ ≤ 4 * D.M * T := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hM)
  have hs : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (deriv riemannZeta ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => deriv riemannZeta s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := Bz * (4 * D.M * T)) 1
    intro ρ
    have h := hBz (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at h
    rw [mul_assoc, norm_mul, pow_one]
    exact (mul_le_mul h (hv ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hd : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (4 * D.M * T)) 0
    intro ρ
    rw [mul_assoc, norm_mul, pow_zero, mul_one]
    exact mul_le_mul (S1Aux.norm_Dtr_le _ (S1Aux.zero_re hRH ρ)) (hv ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  have heq : D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      zsum w.h T (fun s => (deriv riemannZeta s + Dtr (Xtr T) s) * V s) := by
    unfold NData.ZV Zcross zsum
    rw [← hs.tsum_add hd]
    exact tsum_congr fun ρ => by simp only [V]; ring
  rw [heq]
  exact (hc hT hMT V hv).trans_eq (by ring)
theorem gap_eventually (w : BHB.Weight) (D : NData) :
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
theorem zero_mode_boundG (w : BHB.Weight) (D : NData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)‖ ≤ C * T := by
  obtain ⟨C,T₀,hC,hZ⟩ := ReflectedPackets.zero_mode w
  refine ⟨98*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr D.L.hθ')).bound zero_lt_one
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
  have hs : L^3 ≤ T^(1/2-D.L.θ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,
      Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),L] using hslow
  have hpow : T^D.L.θ*T^(1/2:ℝ)*T^(1/2-D.L.θ)=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show D.L.θ+1/2+(1/2-D.L.θ)=1 by ring,Real.rpow_one]
  have hq := pow_le_pow_left₀ hlog₀ hlog 2
  apply he.trans
  dsimp only [B]; rw [hxl]
  have hθp : 0 < T ^ D.L.θ := Real.rpow_pos_of_pos hT₀ _
  have hhp : 0 < T ^ (1/2:ℝ) := Real.rpow_pos_of_pos hT₀ _
  calc T ^ D.L.θ * D.M * (C * T ^ (1/2:ℝ) * (1 + Real.log (4 * Xtr T)) ^ 2) * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ D.L.θ * D.M * (C * T ^ (1/2:ℝ) * (7 * L) ^ 2) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
          (mul_nonneg hθp.le hM)) hMlog (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (98*C*D.M*(T^D.L.θ*T^(1/2:ℝ)))*L^3 := by ring
    _ ≤ (98*C*D.M*(T^D.L.θ*T^(1/2:ℝ)))*T^(1/2-D.L.θ) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = 98*C*D.M*T := by rw [mul_assoc (98*C*D.M), hpow]
theorem linear_boundG (w : BHB.Weight) (D : NData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
        sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T)‖ ≤ C * T := by
  let ε := (1/2-D.L.θ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [D.L.hθ']
  have hε' : ε ≤ 1/2 := by dsimp [ε]; linarith [D.L.hθ]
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
  have hpow : T^D.L.θ*T^(1/2+ε)*T^ε=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show D.L.θ+(1/2+ε)+ε=1 by dsimp [ε]; ring,Real.rpow_one]
  have hθp : 0 < T ^ D.L.θ := Real.rpow_pos_of_pos hT₀ _
  apply (mul_le_mul_of_nonneg_left hMlog (mul_nonneg (mul_nonneg hθp.le hM) hB)).trans
  calc
    _ = (4*C*D.M*(T^D.L.θ*T^(1/2+ε)))*L^3 := by dsimp [B]; ring
    _ ≤ (4*C*D.M*(T^D.L.θ*T^(1/2+ε)))*T^ε :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = _ := by rw [mul_assoc (4*C*D.M),hpow]
theorem pole_boundG (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dc, T₀, hD⟩ := norm_Hc_le w
  refine ⟨36 * D.M * |Dc|, ?_⟩
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr D.L.hθ')).bound zero_lt_one
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, h₁, h₂, eventually_ge_atTop T₀,
    eventually_ge_atTop (2:ℝ)] with T hsc h₁ h₂ ht hT2
  obtain ⟨hL, _, _, hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT1 : 1 ≤ T := by linarith
  have hM := D.hM.1
  have hp (a : ℝ) := Real.rpow_pos_of_pos hT₀ a
  have hL₁ : L ≤ T ^ (1/2 - D.L.θ) := by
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
  have hrow : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖ReflectedExplicit.poleRow w T k n‖ ≤ B / n := by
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
  have hθp : 0 < T ^ D.L.θ := hp D.L.θ
  have hpow : T ^ D.L.θ * T ^ (1/2:ℝ) * T ^ (1/2 - D.L.θ) = T := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, show D.L.θ + 1/2 + (1/2 - D.L.θ) = 1 by ring, Real.rpow_one]
  calc T ^ D.L.θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ D.L.θ * D.M * (18 * |Dc| * L * T ^ (1/2:ℝ)) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB' (mul_nonneg hθp.le hM)) hMlog
          (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (36 * D.M * |Dc| * L * (T ^ D.L.θ * T ^ (1/2:ℝ))) * L := by ring
    _ ≤ (36 * D.M * |Dc| * L * (T ^ D.L.θ * T ^ (1/2:ℝ))) * T ^ (1/2 - D.L.θ) :=
        mul_le_mul_of_nonneg_left hL₁ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
          (abs_nonneg _)) hL₀.le) (by positivity))
    _ = 36 * D.M * |Dc| * T * L := by rw [mul_assoc (36 * D.M * |Dc| * L), hpow]; ring
theorem offSum_eq (w : BHB.Weight) (θ T : ℝ) (q : Finset ℕ) (a : ℕ → ℕ → ℕ → ℝ) :
    ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ q a = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      ∑ p ∈ q, if m*k=p then (0:ℂ) else (a k m p/Real.sqrt (((m*k:ℕ):ℝ)*p)) • Gam w T (((m*k:ℕ):ℝ)/p) :=
  rfl
theorem gamma_split (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 1 < T) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) = D.Gdiag w T +
      ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
        (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) := by
  have hlhs : sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) =
      ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
        ((if m * k = n then Gam w T 1 *
            ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ) else 0) +
         (if m*k=n then (0:ℂ) else ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) /
            Real.sqrt (((m*k:ℕ):ℝ)*n)) • Gam w T (((m*k:ℕ):ℝ)/n))) := by
    unfold sumRowsG ReflectedExplicit.gammaRow
    refine Finset.sum_congr rfl fun k hk => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
    rw [← bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1]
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
  have hdiag : D.Gdiag w T = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
      (if m * k = n then Gam w T 1 * ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ)
        else 0) := by
    have hn : ∀ n : ℕ, D.v T n / n * diagCoef D.L T n = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
        (if m * k = n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      intro n
      unfold diagCoef
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have hswap : (∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n) = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
        ∑ n ∈ D.S T, (if m * k = n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      rw [Finset.sum_congr rfl fun n _ => hn n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    unfold NData.Gdiag
    rw [hswap, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hlhs, hdiag, offSum_eq]
  simp only [Finset.sum_add_distrib]
theorem gamma_off_boundG (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
      (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n)‖ ≤ C * T * Real.log T := by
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
  let K := ⌊ymol D.L.θ T⌋₊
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
      (by linarith [D.L.hθ, D.L.hθ'])).trans_eq (Real.rpow_one T))
  have hmul : T^h*T^(1-h)=T := by rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]
  have hg : w.kappa*(M+1)<T := by
    apply lt_of_le_of_lt (show w.kappa*(M+1) ≤ (T^h)*(2*w.kappa) by
      nlinarith only [mul_le_mul_of_nonneg_left hMt w.kappa_pos.le,mul_le_mul_of_nonneg_left ht w.kappa_pos.le])
    exact (mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hT₀ _)).trans_eq hmul
  have hpq : q ⊆ Finset.Icc 1 M := by simpa only [Krange, ymol] using D.hS T hT
  have ha : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ q,
      |bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n| ≤ 3*L*D.M := by
    intro k hk m hm n _
    rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
    have hb := abs_bcoef_le D (by linarith) hk
    have hd := (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT)
    have hv := D.hM.2 T hT n
    calc |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T n| ≤ 1 * (3*L) * D.M :=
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
theorem linear_rows (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 2 ≤ T) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T) = D.LinVp w T := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 < T := by linarith
  unfold sumRowsG NData.LinVp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := one_le_n D hT hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := (Finset.mem_Icc.mp hk).1
  rw [ReflectedArithmetic.divisor_row w hT₀ hk0 hn0, ← bcoefP_eq_mollifier D.L hT₁ hk0]
  have hc : ∀ M : ℕ, ((BHB.MT.kap2 M - Real.log ((k:ℝ)/n) * Real.log M : ℝ) : ℂ) = (acoefV k n M : ℂ) := by
    intro M; rw [acoefV, ReflectedPackets.linear_coefficient hk0 hn0 M]
  simp_rw [hc]
  push_cast; ring
end L1
namespace NData
variable (D : NData)
theorem reduction_long (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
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
  have hrows : -sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) +
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (recipRow w T) -
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T) -
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) := by
    rw [← L1.sumRowsG_neg, L1.sumRowsG_congr (Fm D.L) T D.L.θ (D.S T) (D.v T) (fun k hk n hn =>
      zero_rowG hRH w hT1.le (Finset.mem_Icc.mp hk).1 (L1.one_le_n D hT2 hn) (hgap n hn)),
      L1.sumRowsG_sub, L1.sumRowsG_sub, L1.sumRowsG_add]
  have hpois : sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T) +
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) :=
    L1.sumRowsG_add (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      (ReflectedRemainder.otherModes w T)
  have hrec := L1.sumRowsG_recip w hT1 D
  have hgam := L1.gamma_split w D hT1
  have hlin := L1.linear_rows w D hT2
  have key : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      (D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)))
      + sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      + (sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
          sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T))
      - sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)
      - ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
          (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) := by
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
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Reduction
section Src_Distinct67_WPD_LongRed_Main
open Filter
namespace Distinct67.WPD.NData
example : ∀ (D : NData) (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)),
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T * Real.log T :=
  fun D => reduction_long D
end Distinct67.WPD.NData
end Src_Distinct67_WPD_LongRed_Main
section Src_Distinct67_WPD_Principal_SumK
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace M1
theorem MainV_eq_perp (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.MainV w T =
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k n M : ℂ) * wmean w.h T ((M:ℝ) * n / k) (rmean k (M * n)) := by
  unfold NData.MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring
theorem MainV_eq_Iper (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) : D.MainV w T =
    ((∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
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
  · have hb : bcoefP D.L.P D.L.θ T k = 0 := b_eq_zero_of_not_squarefree D.L hsq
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
theorem sum_kred_le {θ T : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hT : 1 ≤ T) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hτ : (n.divisors.card : ℝ) ≤ B) :
    ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ B * (1 + Real.log T) ^ 4 := by
  have hKr : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
  rw [hKr]
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hτ
  have hg : ∀ m : ℕ, 0 ≤ BHB.Arith.dtau 2 m / (Nat.totient m : ℝ) := fun m =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 m) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ θ⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hθ hθ1 hT
  have hlogN : 0 ≤ Real.log (⌊T ^ θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  have hS0 : 0 ≤ ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
    Finset.sum_nonneg fun K _ => hg K
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        sum_comp_kred_le hn _ (fun m => BHB.Arith.dtau 2 m / (Nat.totient m : ℝ)) hg
    _ ≤ B * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        mul_le_mul_of_nonneg_right hτ hS0
    _ ≤ B * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          LowBand.SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) hB0
    _ ≤ B * (1 + Real.log (⌊T ^ θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS hB0
    _ ≤ B * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) hB0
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
theorem per_n_le (D : NData) (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) {c : ℕ} {Cτ : ℝ}
    (hτ : ∀ T, 2 ≤ T → ∀ n ∈ D.S T, (n.divisors.card : ℝ) ≤ Cτ * (1 + Real.log T) ^ c) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ n ∈ D.S T,
      |∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k)
        - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n|
        ≤ C * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  refine ⟨4 * MP * |C| * |Cτ|, max ((8 : ℝ) ^ (1 / (1 - D.h))) 2, fun T hT n hn => ?_⟩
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
  have hdiff : (∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
        (Real.log n - Real.log k)) - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n
      = ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * (Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k) - w.kap1 * (k * T / (2 * π * n)) / (Nat.totient (kred k n) : ℝ) *
            Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k)) := by
    unfold Phi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hn0' : (n:ℝ) ≠ 0 := hn0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := sum_kred_le (θ := D.L.θ) D.L.hθ.le (by linarith [D.L.hθ']) hT1.le (n := n) (by omega)
    (hτ T hT2 n hn)
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    positivity
  have hL1 : 1 ≤ 1 + Real.log T := by linarith
  have hX0 : 0 ≤ (T / n) ^ (1 - δ) + 1 := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    linarith
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange D.L.θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)) :=
        Finset.sum_le_sum fun k hk =>
          LowBand.SumKAux.term_le w D.L β hC hPb hT1 hn1' h2πn hlogn hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (Cτ * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4) := mul_le_mul_of_nonneg_left hsumg hE0
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (|Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 5) := by
        refine mul_le_mul_of_nonneg_left ?_ hE0
        have h45 : (1 + Real.log T) ^ 4 ≤ (1 + Real.log T) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
        have hc0 : 0 ≤ (1 + Real.log T) ^ c := by positivity
        calc Cτ * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4
            ≤ |Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hc0) (by positivity)
          _ ≤ |Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 5 :=
              mul_le_mul_of_nonneg_left h45 (by positivity)
    _ = 4 * MP * |C| * |Cτ| * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by ring
theorem sum_n_le (D : NData) (e : ℕ) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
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
  obtain ⟨U, hU⟩ := LowBand.SumKAux.eventually_rpow_log_le hac (e + 1)
  refine ⟨2 * D.M * 2 ^ (e + 1), δ * (1 - D.h) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : (2:ℝ) ≤ T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := LowBand.ArithAux.one_le_log hT3
  have hNT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T ^ D.h := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := D.hS T hT2
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) e) (by linarith)
  have step1 : ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
        ≤ ∑ n ∈ D.S T, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right (D.hM.2 T hT2 n) (hXnn n)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) :=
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
  have hpow : (1 + Real.log T) ^ (e + 1) ≤ 2 ^ (e + 1) * Real.log T ^ (e + 1) := by
    calc (1 + Real.log T) ^ (e + 1) ≤ (2 * Real.log T) ^ (e + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) (e + 1)
      _ = 2 ^ (e + 1) * Real.log T ^ (e + 1) := by ring
  have hLe : 0 ≤ (1 + Real.log T) ^ e := pow_nonneg (by linarith) e
  calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = D.M * (1 + Real.log T) ^ e * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ D.M * (1 + Real.log T) ^ e * (T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hLe)
    _ = 2 * D.M * ((1 + Real.log T) ^ e * (1 + Real.log T) * T ^ (1 - δ * (1 - D.h)))
          - D.M * (1 + Real.log T) ^ e * T ^ (1 - δ * (1 - D.h)) * Real.log T := by ring
    _ ≤ 2 * D.M * ((1 + Real.log T) ^ (e + 1) * T ^ (1 - δ * (1 - D.h))) := by
        have : 0 ≤ D.M * (1 + Real.log T) ^ e * T ^ (1 - δ * (1 - D.h)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hLe) hTa) (by linarith)
        have e : (1 + Real.log T) ^ e * (1 + Real.log T) = (1 + Real.log T) ^ (e + 1) := by ring
        rw [e]
        linarith
    _ ≤ 2 * D.M * (2 ^ (e + 1) * Real.log T ^ (e + 1) * T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * D.M * 2 ^ (e + 1) * (T ^ (1 - δ * (1 - D.h)) * Real.log T ^ (e + 1)) := by ring
    _ ≤ 2 * D.M * 2 ^ (e + 1) * T ^ (1 - δ * (1 - D.h) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)
end M1
namespace NData
variable (D : NData)
theorem MainV_approx_Phi (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨c, Cτ, hτ⟩ := D.hτ
  obtain ⟨C₂, T₂, h₂⟩ := M1.per_n_le D w β hβ hτ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := M1.sum_n_le D (10 + c)
  refine ⟨|C₂| * C₃, η, max T₂ (max T₃ 2), hη, fun T hT => ?_⟩
  have hT₂ : T ≥ T₂ := le_trans (le_max_left _ _) hT
  have hT₃ : T ≥ T₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : (2:ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT1 : (1:ℝ) ≤ T := by linarith
  rw [M1.MainV_eq_Iper D w hT2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold NData.PhiSum
  have hsplit : (∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
      = ∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)| ≤
      |C₂| * (|D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) := by
    intro n hn
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTn : 0 ≤ T / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have := Real.rpow_nonneg hTn (1 - δ)
      positivity
    calc |D.v T n| * |(∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
          Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
            - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n|
        ≤ |D.v T n| * (C₂ * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ n hn) (abs_nonneg _)
      _ ≤ |D.v T n| * (|C₂| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)|
      ≤ ∑ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ D.S T, |C₂| * (|D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_SumK
section Src_Distinct67_WPD_Principal_IdentAux
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace Ident
theorem vm_log_conv {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, Real.log d * Λ (m / d) = Real.log m ^ 2 - varpi m := by
  have h1 : ∑ d ∈ m.divisors, Real.log d * Λ (m / d) =
      ∑ e ∈ m.divisors, Real.log (m / e : ℕ) * Λ e := by
    rw [← Nat.sum_div_divisors m (fun e => Real.log (m / e : ℕ) * Λ e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_div_self hdm hm.ne']
  rw [h1, varpi, sq]
  have h2 : ∀ e ∈ m.divisors, Real.log (m / e : ℕ) * Λ e = Real.log m * Λ e - Λ e * Real.log e := by
    intro e he
    have hem : e ∣ m := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [Nat.cast_div hem (by exact_mod_cast he0.ne'),
      Real.log_div (by exact_mod_cast hm.ne') (by exact_mod_cast he0.ne')]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
theorem kred_eq_one_iff {k n : ℕ} (hk : 0 < k) : kred k n = 1 ↔ k ∣ n := by
  unfold kred
  constructor
  · intro h
    have hg : Nat.gcd k n ∣ k := Nat.gcd_dvd_left k n
    have he : k = Nat.gcd k n := by
      have := Nat.div_mul_cancel hg
      rw [h, one_mul] at this
      exact this.symm
    rw [he]
    exact Nat.gcd_dvd_right k n
  · intro h
    rw [Nat.gcd_eq_left h, Nat.div_self hk]
theorem gcd_mul_kred (k n : ℕ) : Nat.gcd k n * kred k n = k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)
theorem card_sqfree_divisors_le {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter Squarefree).card ≤ 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun k => k.primeFactors) ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk'.1
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hkn hn)
  · intro k₁ hk₁ k₂ hk₂ he
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    simp only at he
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, he]
theorem log_div_pred_le {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Real.log ℓ / ((ℓ : ℝ) - 1) ≤ 2 * (Λ ℓ / ℓ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime hℓ]
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have : 2 * (Real.log ℓ / ℓ) * ((ℓ : ℝ) - 1) = Real.log ℓ * (2 * ((ℓ : ℝ) - 1) / ℓ) := by
    field_simp
  rw [this]
  have h3 : 1 ≤ 2 * ((ℓ : ℝ) - 1) / ℓ := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith
theorem sum_primes_log_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log ℓ / ((ℓ : ℝ) - 1) ≤
      2 * (Real.log N + (Real.log 4 + 4)) := by
  have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hM
  have hM' : ∑ n ∈ Finset.Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
    have := (abs_le.mp hM).2
    linarith
  calc ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log ℓ / ((ℓ : ℝ) - 1)
      ≤ ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, 2 * (Λ ℓ / ℓ) :=
        Finset.sum_le_sum fun ℓ hℓ => log_div_pred_le (Finset.mem_filter.mp hℓ).2
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, 2 * (Λ n / n) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
        · intro ℓ hℓ
          have h := Finset.mem_filter.mp hℓ
          have h1 := Finset.mem_Icc.mp h.1
          exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
        · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          positivity
    _ = 2 * ∑ n ∈ Finset.Ioc 0 N, Λ n / n := by rw [Finset.mul_sum]
    _ ≤ 2 * (Real.log N + (Real.log 4 + 4)) := by linarith
theorem diagCoef_eq (L : LowBand.Data) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    diagCoef L T n = ∑ k ∈ Krange L.θ T, if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0 := by
  have hX : (T : ℝ) ≤ Xtr T := by
    unfold Xtr
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hX0 : 0 < Xtr T := by linarith
  unfold diagCoef
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  have h := D9.M3.sum_Mrange_eq (X := Xtr T) hk0 hn (by linarith)
    (fun m => L.b T k * dco (Xtr T) m)
  rw [h]
  split_ifs with hkn
  · rw [D9.M3.dco_eq_log hX0]
    calc ((n / k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n k
      _ ≤ Xtr T := hnT.trans hX
  · rfl
theorem forwCoef_eq (L : LowBand.Data) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    forwCoef L T n = ∑ k ∈ Krange L.θ T,
      if k ∣ n then L.b T k * (Real.log (n / k : ℕ) ^ 2 - varpi (n / k)) else 0 := by
  have hX : (T : ℝ) ≤ Xtr T := by
    unfold Xtr
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hX0 : 0 < Xtr T := by linarith
  unfold forwCoef
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    obtain ⟨n', rfl⟩ := hkn
    have hn' : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with h | h
      · rw [h, mul_zero] at hn; omega
      · exact h
    have hdiv : k * n' / k = n' := Nat.mul_div_cancel_left n' hk0
    rw [hdiv, ← vm_log_conv hn', Finset.mul_sum]
    have hsub : n'.divisors ⊆ Mrange (Xtr T) := by
      intro m hm
      have hm1 := Nat.pos_of_mem_divisors hm
      have hmn : m ≤ n' := Nat.divisor_le hm
      refine D9.M3.mem_Mrange hm1 ?_
      have : (m : ℝ) ≤ k * n' := by
        have : m ≤ k * n' := hmn.trans (Nat.le_mul_of_pos_left n' hk0)
        exact_mod_cast this
      push_cast at hnT
      linarith
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ∣ n' := Nat.dvd_of_mem_divisors hm
      have hm1 := Nat.pos_of_mem_divisors hm
      rw [if_pos (by rw [mul_comm m k]; exact Nat.mul_dvd_mul_left k hmn)]
      have hq : k * n' / (m * k) = n' / m := by
        rw [mul_comm m k, Nat.mul_div_mul_left n' m hk0]
      rw [hq, D9.M3.dco_eq_log hX0]
      · ring
      · have : (m : ℝ) ≤ n' := by exact_mod_cast Nat.divisor_le hm
        have h2 : (n' : ℝ) ≤ k * n' := by
          have : n' ≤ k * n' := Nat.le_mul_of_pos_left n' hk0
          exact_mod_cast this
        push_cast at hnT
        linarith
    · intro m _ hm
      rw [if_neg]
      intro hd
      apply hm
      rw [mul_comm m k] at hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hk0 hd, hn'.ne'⟩
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro hd
    exact hkn (Dvd.dvd.trans (Dvd.intro_left m rfl) hd)
end Ident
end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_IdentAux
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
