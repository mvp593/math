/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part26
import Lean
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

section Src_Distinct67_WPD_Principal_IdentTerm

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Ident

def term (β : Betas) (T : ℝ) (b : ℝ) (k n : ℕ) : ℝ :=
  b * Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k) / (Nat.totient (kred k n) : ℝ)
    + (if k ∣ n then b * (-(Real.log T - Real.log (2 * π)) * Real.log (n / k : ℕ)
        + (Real.log (n / k : ℕ) ^ 2 - varpi (n / k))) else 0)
    - b * ckn T k n

def C0 (β : Betas) : ℝ :=
  Real.log (2 * π) + Real.log (2 * π) ^ 2 / 2 + |β.β₁| * (1 + Real.log (2 * π)) + |β.β₀| + |β.βL|

def C1 (β : Betas) : ℝ := |Real.log (2 * π) - β.β₁| + 1

theorem log_two_pi_pos : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])

theorem C0_nonneg (β : Betas) : 0 ≤ C0 β := by
  have := log_two_pi_pos
  unfold C0; positivity

theorem C1_nonneg (β : Betas) : 0 ≤ C1 β := by unfold C1; positivity

theorem log_Y {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Real.log (k * T / (2 * π * n)) = Real.log k + Real.log T - Real.log (2 * π) - Real.log n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2π : 0 < 2 * π := by positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hk'.ne' hT.ne',
    Real.log_mul h2π.ne' hn'.ne']
  ring

theorem log_div_nat {n g : ℕ} (hg : g ∣ n) (hn : 0 < n) :
    Real.log (n / g : ℕ) = Real.log n - Real.log g := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  rw [Nat.cast_div hg (by exact_mod_cast hg0.ne'),
    Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hg0.ne')]

theorem term_one (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) (hkn : k ∣ n) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C0 β * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hK : kred k n = 1 := (kred_eq_one_iff hk).mpr hkn
  have hg : Nat.gcd k n = k := Nat.gcd_eq_left hkn
  set L := Real.log T
  set c₀ := Real.log (2 * π)
  set lk := Real.log k
  set ln := Real.log n
  have hlk0 : 0 ≤ lk := Real.log_natCast_nonneg k
  have hlkn : lk ≤ ln := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_of_dvd hn hkn)
  have hlnL : ln ≤ L := Real.log_le_log (by exact_mod_cast hn) hnT
  have hν : Real.log (n / k : ℕ) = ln - lk := log_div_nat hkn hn
  have hck : ckn T k n = (L - (ln - lk)) ^ 2 / 2 - varpi (n / k) := by
    simp only [ckn, hg, Nat.div_self hk, if_true]
    rw [hν]
  have hc₀ := log_two_pi_pos
  unfold term
  rw [hK, Gdiv_one, if_pos hkn, hck, hν, log_Y hT0 hk hn, Nat.totient_one, Nat.cast_one, div_one]
  simp only [Qpoly]
  have hid : b * ((lk + L - c₀ - ln) ^ 2 / 2 + β.β₁ * (lk + L - c₀ - ln) + β.β₀ +
      (ln - lk) * (lk + L - c₀ - ln + β.βL)) +
      b * (-(L - c₀) * (ln - lk) + ((ln - lk) ^ 2 - varpi (n / k))) -
      b * ((L - (ln - lk)) ^ 2 / 2 - varpi (n / k)) =
      b * (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL) := by
    ring
  rw [hid, abs_mul]
  have hν0 : 0 ≤ ln - lk := by linarith
  have hνL : ln - lk ≤ L := by linarith
  have hin : |-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL|
      ≤ C0 β * L := by
    have e1 : |-c₀ * (L - (ln - lk))| ≤ c₀ * L := by
      rw [abs_mul, abs_neg, abs_of_pos hc₀, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc₀.le
    have e2 : |β.β₁ * (L - c₀ - (ln - lk))| ≤ |β.β₁| * (L + c₀) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have e3 : |(ln - lk) * β.βL| ≤ L * |β.βL| := by
      rw [abs_mul, abs_of_nonneg hν0]
      exact mul_le_mul_of_nonneg_right hνL (abs_nonneg _)
    have e4 : c₀ ^ 2 / 2 ≤ c₀ ^ 2 / 2 * L := le_mul_of_one_le_right (by positivity) hL1
    have e5 : |β.β₀| ≤ |β.β₀| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    have e6 : |β.β₁| * c₀ ≤ |β.β₁| * c₀ * L := le_mul_of_one_le_right (by positivity) hL1
    calc _ ≤ |-c₀ * (L - (ln - lk))| + |c₀ ^ 2 / 2| + |β.β₁ * (L - c₀ - (ln - lk))| + |β.β₀|
          + |(ln - lk) * β.βL| := by
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀)
            ((ln - lk) * β.βL)
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk))) β.β₀
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2) (β.β₁ * (L - c₀ - (ln - lk)))
          have := abs_add_le (-c₀ * (L - (ln - lk))) (c₀ ^ 2 / 2)
          linarith
      _ ≤ C0 β * L := by
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ c₀ ^ 2 / 2)]
          unfold C0
          nlinarith [abs_nonneg β.β₁, abs_nonneg β.βL, abs_nonneg β.β₀]
  calc |b| * _ ≤ 1 * (C0 β * L) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C0 β * L := one_mul _

theorem log_le_pred (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log ℓ ≤ (ℓ : ℝ) - 1 :=
  Real.log_le_sub_one_of_pos (by exact_mod_cast hℓ)

theorem term_prime (β : Betas) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hK : (kred k n).Prime) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) := by
  set ℓ := kred k n with hℓdef
  set g := Nat.gcd k n with hgdef
  have hkn : ¬ k ∣ n := by
    intro h
    have := (kred_eq_one_iff hk).mpr h
    rw [← hℓdef] at this
    exact hK.one_lt.ne' this
  have hgk : g * ℓ = k := gcd_mul_kred k n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hk
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hK.two_le
  set D := (ℓ : ℝ) - 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set lam := Real.log ℓ with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hlamD : lam ≤ D := log_le_pred ℓ hK.one_lt.le
  set c₀ := Real.log (2 * π)

  have hlk : Real.log k = Real.log g + lam := by
    rw [← hgk, Nat.cast_mul, Real.log_mul (by exact_mod_cast hg0.ne') (by exact_mod_cast hK.ne_zero)]
  have hν : Real.log (n / g : ℕ) = Real.log n - Real.log g := log_div_nat hgn hn
  have hck : ckn T k n = lam / D * (Real.log (n / g : ℕ) - Real.log T + lam / 2) := by
    simp only [ckn, ← hgdef]
    have hK' : k / g = ℓ := rfl
    rw [hK', if_neg hK.one_lt.ne', if_pos hK]
  have hφ : (Nat.totient ℓ : ℝ) = D := by
    rw [Nat.totient_prime hK, Nat.cast_sub hK.one_lt.le, Nat.cast_one]
  unfold term
  rw [← hℓdef, Gdiv_prime β hK, if_neg hkn, add_zero, hck, hφ, log_Y hT hk hn, hlk, hν]
  have hqq : (ℓ : ℝ) / ((ℓ : ℝ) - 1) = 1 + 1 / D := by
    rw [← hD]; field_simp; ring
  rw [hqq]
  have hD0 : D ≠ 0 := by linarith
  have hid : b * (-lam * (Real.log g + lam + Real.log T - c₀ - Real.log n) + lam ^ 2 / 2 - β.β₁ * lam
      + lam ^ 2 * (1 + 1 / D)) / D - b * (lam / D * (Real.log n - Real.log g - Real.log T + lam / 2)) =
      b * (lam * (c₀ - β.β₁) / D + lam / D * (lam / D)) := by
    field_simp
    ring
  rw [hid, abs_mul]
  have hq0 : 0 ≤ lam / D := div_nonneg hlam0 (by linarith)
  have hq1 : lam / D ≤ 1 := (div_le_one (by linarith)).mpr hlamD
  have hin : |lam * (c₀ - β.β₁) / D + lam / D * (lam / D)| ≤ C1 β * (lam / D) := by
    have e : lam * (c₀ - β.β₁) / D = (c₀ - β.β₁) * (lam / D) := by ring
    rw [e]
    calc |(c₀ - β.β₁) * (lam / D) + lam / D * (lam / D)|
        ≤ |(c₀ - β.β₁) * (lam / D)| + |lam / D * (lam / D)| := abs_add_le _ _
      _ = |c₀ - β.β₁| * (lam / D) + lam / D * (lam / D) := by
          rw [abs_mul, abs_of_nonneg hq0, abs_of_nonneg (mul_nonneg hq0 hq0)]
      _ ≤ |c₀ - β.β₁| * (lam / D) + 1 * (lam / D) := by nlinarith
      _ = C1 β * (lam / D) := by unfold C1; ring
  calc |b| * _ ≤ 1 * (C1 β * (lam / D)) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C1 β * (lam / D) := one_mul _

theorem term_two (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card = 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  obtain ⟨ℓ₁, ℓ₂, hne, hpf⟩ := Finset.card_eq_two.mp h2
  have hK12 : K = ℓ₁ * ℓ₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree hKsq, hpf, Finset.prod_pair hne]
  have h₁ : ℓ₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have h₂ : ℓ₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hck : ckn T k n = Real.log ℓ₁ / ((ℓ₁ : ℝ) - 1) * (Real.log ℓ₂ / ((ℓ₂ : ℝ) - 1)) := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_pos ⟨hKsq, h2⟩, hpf, Finset.prod_pair hne]
  have hcop : Nat.Coprime ℓ₁ ℓ₂ := (Nat.coprime_primes h₁ h₂).mpr hne
  have hφ : (Nat.totient K : ℝ) = ((ℓ₁ : ℝ) - 1) * ((ℓ₂ : ℝ) - 1) := by
    rw [hK12, Nat.totient_mul hcop, Nat.totient_prime h₁, Nat.totient_prime h₂, Nat.cast_mul,
      Nat.cast_sub h₁.one_lt.le, Nat.cast_sub h₂.one_lt.le, Nat.cast_one]
  have hd1 : (ℓ₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₁ := by exact_mod_cast h₁.two_le
    linarith
  have hd2 : (ℓ₂ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₂ := by exact_mod_cast h₂.two_le
    linarith
  unfold term
  rw [← hKdef, hK12, Gdiv_two β h₁ h₂ hne, if_neg hkn, add_zero, hck, ← hK12, hφ]
  field_simp
  ring

theorem term_three (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card ≠ 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hK0 : K ≠ 0 := hKsq.ne_zero
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  have h3 : 3 ≤ K.primeFactors.card := by
    have hc0 : K.primeFactors.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
      rcases h with h | h
      · exact hK0 h
      · exact hK1 h
    have hc1 : K.primeFactors.card ≠ 1 := by
      intro h
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
      apply hKp
      have : K = p := by rw [← Nat.prod_primeFactors_of_squarefree hKsq, hp, Finset.prod_singleton]
      rw [this]
      exact Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    omega
  have hck : ckn T k n = 0 := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_neg (fun h => h2 h.2)]
  unfold term
  rw [← hKdef, Gdiv_three β hKsq h3, if_neg hkn, add_zero, hck]
  simp

end Ident

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_IdentTerm

section Src_Distinct67_WPD_Principal_Ident

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Ident

def bnd (β : Betas) (T : ℝ) (k n : ℕ) : ℝ :=
  (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
    (if Squarefree k ∧ (kred k n).Prime then C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0)

theorem term_le_bnd (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) {b : ℝ} (hb : |b| ≤ 1) (hb0 : ¬ Squarefree k → b = 0) :
    |term β T b k n| ≤ bnd β T k n := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hC0 := C0_nonneg β
  have hC1 := C1_nonneg β
  have hf : ∀ ℓ : ℕ, ℓ.Prime → 0 ≤ C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1)) := by
    intro ℓ hℓ
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg hC1 (div_nonneg this (by linarith))
  by_cases hsq : Squarefree k
  · by_cases h1 : kred k n = 1
    · have hkn : k ∣ n := (kred_eq_one_iff hk).mp h1
      have hnp : ¬ (kred k n).Prime := by rw [h1]; exact Nat.not_prime_one
      unfold bnd
      rw [if_pos ⟨hkn, hsq⟩, if_neg (fun h => hnp h.2), add_zero]
      exact term_one β hT hk hn hnT hkn hb
    · have hkn : ¬ k ∣ n := fun h => h1 ((kred_eq_one_iff hk).mpr h)
      by_cases hp : (kred k n).Prime
      · unfold bnd
        rw [if_neg (fun h => hkn h.1), if_pos ⟨hsq, hp⟩, zero_add]
        exact term_prime β hT0 hk hn hp hb
      · have h0 : term β T b k n = 0 := by
          by_cases h2 : (kred k n).primeFactors.card = 2
          · exact term_two β T hk hsq h1 hp h2 b
          · exact term_three β T hk hsq h1 hp h2 b
        rw [h0, abs_zero]
        unfold bnd
        rw [if_neg (fun h => hkn h.1), if_neg (fun h => hp h.2), add_zero]
  · have : b = 0 := hb0 hsq
    subst this
    have h0 : term β T 0 k n = 0 := by unfold term; simp
    rw [h0, abs_zero]
    unfold bnd
    rw [if_neg (fun h => hsq h.2), if_neg (fun h => hsq h.1), add_zero]

theorem combo_eq (L : LowBand.Data) (β : Betas) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
      - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n = ∑ k ∈ Krange L.θ T, term β T (L.b T k) k n := by
  rw [diagCoef_eq L hT hn hnT, forwCoef_eq L hT hn hnT]
  unfold Phi term
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem sum_div_part (β : Betas) (T : ℝ) {θ : ℝ} {n R : ℕ} (hn : n ≠ 0) (hR : n.primeFactors.card ≤ R)
    (hL : 0 ≤ Real.log T) :
    ∑ k ∈ Krange θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) ≤
      2 ^ R * (C0 β * Real.log T) := by
  rw [← Finset.sum_filter]
  have hsub : (Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn⟩, h.2⟩
  have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn)
  have hc' : (((Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
    have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
    exact_mod_cast hc.trans this
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (C0_nonneg β) hL)

theorem sum_prime_part (β : Betas) {T : ℝ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ≤ 1) {n R : ℕ} (hn : n ≠ 0)
    (hR : n.primeFactors.card ≤ R) :
    ∑ k ∈ Krange θ T, (if Squarefree k ∧ (kred k n).Prime then
        C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) ≤
      2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
  rw [← Finset.sum_filter]
  set A := (Krange θ T).filter (fun k => Squarefree k ∧ (kred k n).Prime)
  set N := ⌊T⌋₊
  set PR := (Finset.Icc 1 N).filter Nat.Prime
  set SD := n.divisors.filter Squarefree
  set f : ℕ → ℝ := fun ℓ => C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1))
  have hf0 : ∀ ℓ ∈ PR, 0 ≤ f ℓ := by
    intro ℓ hℓ
    have hp := (Finset.mem_filter.mp hℓ).2
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg (C1_nonneg β) (div_nonneg this (by linarith))
  set φ : ℕ → ℕ × ℕ := fun k => (Nat.gcd k n, kred k n)
  have hinj : Set.InjOn φ A := by
    intro k₁ _ k₂ _ he
    have h1 := gcd_mul_kred k₁ n
    have h2 := gcd_mul_kred k₂ n
    simp only [φ, Prod.mk.injEq] at he
    rw [← h1, ← h2, he.1, he.2]
  have himg : A.image φ ⊆ SD ×ˢ PR := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkA := Finset.mem_filter.mp hk
    have hk1 := (BHB.Arith.Asm.mem_Krange hkA.1).1
    have hkT := (BHB.Arith.Asm.mem_Krange hkA.1).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn⟩,
        hkA.2.1.squarefree_of_dvd (Nat.gcd_dvd_left k n)⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(LowBand.SumKAux.kred_bounds hk1).1, ?_⟩, hkA.2.2⟩
      have hle := (LowBand.SumKAux.kred_bounds (p := n) hk1).2
      have hkT' : (k : ℝ) ≤ T := hkT.trans
        ((Real.rpow_le_rpow_of_exponent_le hT hθ).trans_eq (Real.rpow_one T))
      exact Nat.le_floor ((Nat.cast_le.mpr hle).trans hkT')
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hlogN : Real.log N ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  calc ∑ k ∈ A, f (kred k n) = ∑ x ∈ A.image φ, f x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => f x.2) hinj).symm
    _ ≤ ∑ x ∈ SD ×ˢ PR, f x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x hx _ => hf0 x.2 (Finset.mem_product.mp hx).2
    _ = (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
        have hc : (SD.card : ℝ) ≤ 2 ^ R := by
          have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
          exact_mod_cast (card_sqfree_divisors_le hn).trans this
        have hs : ∑ ℓ ∈ PR, f ℓ ≤ C1 β * (2 * (Real.log T + (Real.log 4 + 4))) := by
          simp only [f]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_primes_log_le N hN1).trans ?_) (C1_nonneg β)
          linarith
        have hs0 : 0 ≤ ∑ ℓ ∈ PR, f ℓ := Finset.sum_nonneg hf0
        calc (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ ≤ 2 ^ R * ∑ ℓ ∈ PR, f ℓ :=
              mul_le_mul_of_nonneg_right hc hs0
          _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
              mul_le_mul_of_nonneg_left hs (by positivity)

theorem per_n (L : LowBand.Data) (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |L.P x| ≤ 1) (β : Betas) (R : ℕ) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T → n.primeFactors.card ≤ R →
      |Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
        - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n| ≤ C * Real.log T ∧
      |diagCoef L T n| ≤ 2 ^ R * Real.log T := by
  refine ⟨2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))), fun T hT n hn hnT hR => ⟨?_, ?_⟩⟩
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hn0 : n ≠ 0 := by omega
    rw [combo_eq L β hT1 hn hnT]
    have hθ1 : L.θ ≤ 1 := by linarith [L.hθ']
    calc |∑ k ∈ Krange L.θ T, term β T (L.b T k) k n|
        ≤ ∑ k ∈ Krange L.θ T, |term β T (L.b T k) k n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, bnd β T k n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          exact term_le_bnd β hT hk1 (by omega) hnT (LowBand.abs_b_le L hPb (by linarith) hk)
            (fun h => LowBand.b_eq_zero_of_not_squarefree L h)
      _ = ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
          ∑ k ∈ Krange L.θ T, (if Squarefree k ∧ (kred k n).Prime then
            C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) := by
          unfold bnd; rw [Finset.sum_add_distrib]
      _ ≤ 2 ^ R * (C0 β * Real.log T) + 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
          add_le_add (sum_div_part β T hn0 hR (by linarith)) (sum_prime_part β hT1 hθ1 hn0 hR)
      _ ≤ 2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))) * Real.log T := by
          have hC1 := C1_nonneg β
          have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
          have : C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤
              C1 β * (2 * (1 + (Real.log 4 + 4))) * Real.log T := by
            have : 2 * (Real.log T + (Real.log 4 + 4)) ≤ 2 * (1 + (Real.log 4 + 4)) * Real.log T := by
              nlinarith
            calc C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤ C1 β * (2 * (1 + (Real.log 4 + 4)) * Real.log T) :=
                  mul_le_mul_of_nonneg_left this hC1
              _ = _ := by ring
          have hp : (0 : ℝ) ≤ 2 ^ R := by positivity
          nlinarith
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hn0 : n ≠ 0 := by omega
    rw [diagCoef_eq L hT1 hn hnT]
    calc |∑ k ∈ Krange L.θ T, (if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)|
        ≤ ∑ k ∈ Krange L.θ T, |(if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then 1 * Real.log T else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          by_cases h1 : k ∣ n
          · by_cases hsq : Squarefree k
            · rw [if_pos h1, if_pos ⟨h1, hsq⟩, abs_mul]
              have hb := LowBand.abs_b_le L hPb (by linarith) hk
              have hl0 : 0 ≤ Real.log (n / k : ℕ) := Real.log_natCast_nonneg _
              have hl : Real.log (n / k : ℕ) ≤ Real.log T := by
                rcases Nat.eq_zero_or_pos (n / k) with h0 | h0
                · rw [h0, Nat.cast_zero, Real.log_zero]; exact hL0
                · exact Real.log_le_log (by exact_mod_cast h0)
                    ((Nat.cast_le.mpr (Nat.div_le_self n k)).trans hnT)
              rw [abs_of_nonneg hl0]
              exact mul_le_mul hb hl hl0 zero_le_one
            · rw [if_pos h1, if_neg (fun h => hsq h.2), LowBand.b_eq_zero_of_not_squarefree L hsq]
              simp
          · rw [if_neg h1, if_neg (fun h => h1 h.1)]
            simp
      _ ≤ 2 ^ R * (1 * Real.log T) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hsub : (Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
            intro k hk
            have h := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn0⟩, h.2⟩
          have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn0)
          have hc' : (((Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
            have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
            exact_mod_cast hc.trans this
          exact mul_le_mul_of_nonneg_right hc' (by linarith)
      _ = 2 ^ R * Real.log T := by ring

end Ident

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Ident

section Src_Distinct67_WPD_Principal_Main

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace NData
variable (D : NData)

example (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) :=
  D.MainV_approx_Phi w β hβ

theorem main_ident (w : BHB.Weight) (β : Betas) (R : ℕ)
    (hR : ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      ‖((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
        - ((w.kap1 * (T / (2 * π)) *
            ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨Cn, hCn⟩ := Ident.per_n D.L D.hPb β R
  obtain ⟨CG, TG, hG⟩ := LowBand.Gam_one w
  obtain ⟨Cs, Ts, hs⟩ := D.hsum
  set κ := w.kap1 with hκ
  refine ⟨|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|, ?_⟩
  filter_upwards [hR, eventually_ge_atTop (max (max TG Ts) 3)] with T hRT hT
  have hTG : T ≥ TG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTs : T ≥ Ts := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  set c₀ := Real.log (2 * π)

  have hnT : ∀ n ∈ D.S T, 1 ≤ n ∧ (n : ℝ) ≤ T := by
    intro n hn
    have h := D.hS T (by linarith) hn
    refine ⟨BHB.Red.one_le_of_mem_Krange h, (BHB.Red.le_of_mem_Krange hT0.le h).trans ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) D.hh₁.le).trans_eq (Real.rpow_one T)
  set E : ℕ → ℝ := fun n => Phi D.L β T n - (L - c₀) * diagCoef D.L T n + forwCoef D.L T n
    - ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n with hE
  set PS := ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
  set DS := ∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n
  set FS := ∑ n ∈ D.S T, D.v T n / n * forwCoef D.L T n
  set MS := ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n
  have hES : ∑ n ∈ D.S T, D.v T n / n * E n = PS - (L - c₀) * DS + FS - MS := by
    simp only [PS, DS, FS, MS]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hE]
    ring
  have hk0 : w.k 0 = ((κ / (2 * π) : ℝ) : ℂ) := TMA.T12.k_zero w.toHeightWeight
  have hlog : Real.log (T / (2 * π)) = L - c₀ := Real.log_div hT0.ne' hπ.ne'
  set G₀ : ℂ := ((κ * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)
  have hid : ((κ * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
      - ((κ * (T / (2 * π)) * MS : ℝ) : ℂ) =
      ((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ) := by
    rw [hES, show D.PhiSum β T = PS from rfl, show D.Gdiag w T = Gam w T 1 * (DS : ℂ) from rfl,
      show D.Forw w T = ((T : ℂ) * w.k 0) * (FS : ℂ) from rfl, hk0]
    simp only [G₀, hlog]
    push_cast
    ring
  rw [hid]

  have hsum0 : 0 ≤ ∑ n ∈ D.S T, |D.v T n| / n := Finset.sum_nonneg fun n _ => by positivity
  have hsumC : ∑ n ∈ D.S T, |D.v T n| / n ≤ |Cs| := (hs T hTs).trans (le_abs_self _)
  have b1 : |∑ n ∈ D.S T, D.v T n / n * E n| ≤ |Cn| * L * |Cs| := by
    calc |∑ n ∈ D.S T, D.v T n / n * E n| ≤ ∑ n ∈ D.S T, |D.v T n / n * E n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (|Cn| * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hCn T hT3 n h1 h2 (hRT n hn)).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (|Cn| * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (|Cn| * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = |Cn| * L * |Cs| := by ring
  have b2 : |DS| ≤ 2 ^ R * L * |Cs| := by
    calc |DS| ≤ ∑ n ∈ D.S T, |D.v T n / n * diagCoef D.L T n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (2 ^ R * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hCn T hT3 n h1 h2 (hRT n hn)).2 (by positivity)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (2 ^ R * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (2 ^ R * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = 2 ^ R * L * |Cs| := by ring
  have hG' : ‖Gam w T 1 - G₀‖ ≤ |CG| * T :=
    (hG T hTG).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le)
  calc ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ)‖
      ≤ ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ)‖ + ‖(Gam w T 1 - G₀) * (DS : ℂ)‖ :=
        norm_sub_le _ _
    _ = |κ| * (T / (2 * π)) * |∑ n ∈ D.S T, D.v T n / n * E n| + ‖Gam w T 1 - G₀‖ * |DS| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_pos (div_pos hT0 hπ)]
    _ ≤ |κ| * (T / (2 * π)) * (|Cn| * L * |Cs|) + |CG| * T * (2 ^ R * L * |Cs|) := by
        gcongr
    _ = (|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|) * T * L := by ring

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Main

section Src_Distinct67_WPD_LongDev_LogPart

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
open D9.LongDevAux (Jk lgf dconv_eq_sum_S DB_lgf DB_kap2 reindex_S J_unit J_bound)

namespace LongDev
variable (D : NData)

def a1 (T : ℝ) : ℕ → ℝ := dconv (D.v T) BHB.MT.kap2

def zk (T : ℝ) (k n : ℕ) : ℝ := D.v T n * (Real.log n - Real.log k)

def a2 (T : ℝ) (k : ℕ) : ℕ → ℝ := dconv (zk D T k) lgf

theorem S_pos {T : ℝ} (hT : 2 ≤ T) : ∀ n ∈ D.S T, 0 < n :=
  fun n hn => BHB.Red.one_le_of_mem_Krange (D.hS T hT hn)

theorem v_zero {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by have := S_pos D hT 0 h; omega

theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) : |D.L.b T k| ≤ 1 :=
  LowBand.abs_b_le D.L D.hPb hT hk

theorem AV_split {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 0 < k) (u : ℕ) :
    D.AV T k u = a1 D T u + a2 D T k u := by
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  rw [a1, a2, dconv_eq_sum_S _ _ _ (D.hv T) (by simp [BHB.MT.kap2]) u,
    dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u, ← Finset.sum_add_distrib]
  show (∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0) = _
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs with hnu
  · rw [LowBand.PerKAux.acoefV_eq hk (S_pos D hT n hn)]
    unfold zk lgf
    ring
  · simp

theorem DB_v {T : ℝ} (hT : 2 ≤ T) : DB 2 D.M (D.v T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [v_zero D hT, abs_zero, dtau_zero_right, mul_zero]
  · have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    have h2 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ (by linarith [Real.log_natCast_nonneg n])
    calc |D.v T n| ≤ D.M := D.hM.2 T hT n
      _ ≤ D.M * (1 + Real.log n) ^ 2 * dtau 2 n := by
          have := D.hM.1
          nlinarith [mul_le_mul h2 h1 zero_le_one (by positivity)]

theorem DB_zk {T : ℝ} (hT : 2 ≤ T) {k : ℕ} : DB 1 (D.M * (2 * (1 + Real.log k))) (zk D T k) := by
  intro n
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : zk D T k 0 = 0 := by unfold zk; rw [v_zero D hT, zero_mul]
    rw [h0, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one hn.ne', mul_one, pow_one]
    have hy := D.hM.2 T hT n
    have hln := Real.log_natCast_nonneg n
    have hd : |Real.log n - Real.log k| ≤ Real.log n + Real.log k := by
      rw [abs_le]; constructor <;> linarith
    unfold zk
    rw [abs_mul]
    calc |D.v T n| * |Real.log n - Real.log k| ≤ D.M * (Real.log n + Real.log k) :=
          mul_le_mul hy hd (abs_nonneg _) hM
      _ ≤ D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) := by
          have hx : Real.log n + Real.log k ≤ 2 * (1 + Real.log k) * (1 + Real.log n) := by nlinarith
          have := mul_le_mul_of_nonneg_left hx hM
          linarith [show D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) =
            D.M * (2 * (1 + Real.log k) * (1 + Real.log n)) by ring]

theorem inner_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 1 ≤ k) :
    (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
      - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) =
    (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  have hT0 : 0 < T := by linarith
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  have h1 : DB (2 + 2) (D.M * 1) (a1 D T) :=
    (DB_v D hT).dconv DB_kap2 hM (by norm_num)
  have h2' : DB (1 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    (DB_zk D hT).dconv DB_lgf (by positivity) (by norm_num)
  have h2 : DB (2 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    h2'.mono (by norm_num) le_rfl (by positivity)
  have hAV : D.AV T k = fun u => a1 D T u + a2 D T k u := funext (AV_split D hT hk)
  have hDB : DB (2 + 2) (D.M * 1 + D.M * (2 * (1 + Real.log k)) * 1) (D.AV T k) := by
    rw [hAV]; exact h1.add h2
  rw [Asm.tsum_wtwo_sub_tsum_wmean w hDB hk hT0, hAV, Asm.Dev_add w h1 h2 hk hT0 (Or.inl rfl),
    Asm.Dev_add w h1 h2 hk hT0 (Or.inr rfl)]
  have h3 := Asm.tsum_wtwo_sub_tsum_wmean w h2 hk hT0
  obtain ⟨C1, hW1⟩ := LowBand.ArithAux.wtwo_decay w hT0 hk
  obtain ⟨C2, hW2⟩ := LowBand.ArithAux.wmean_decay w hT0 hk
  have hS : ∀ n ∈ D.S T, 1 ≤ n := S_pos D hT
  have hr1 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wtwo w.h T ((u : ℝ) / k)) hW1
  have hr2 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wmean w.h T ((u : ℝ) / k) (rmean k u)) hW2
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  have ha2 : ∀ u, (∑ n ∈ D.S T, if n ∣ u then zk D T k n * lgf (u / n) else 0) = a2 D T k u :=
    fun u => (dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u).symm
  simp only [ha2] at hr1 hr2
  have hlog : Dev w.h T (a2 D T k) k 1 + Dev w.h T (a2 D T k) k (-1) =
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
    rw [← h3, ← hr1, ← hr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Jk
    ring
  rw [← hlog]
  ring

theorem LinV_sub_MainV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.LinV w T - D.MainV w T =
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  unfold NData.LinV NData.MainV
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Asm.mem_Krange hk).1
  rw [← mul_sub, inner_eq D w hT hk1, mul_add]

theorem log_part (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ‖∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ C * T := by
  obtain ⟨CJ0, hCJ00, hCJ⟩ := J_bound w
  set θ := D.L.θ with hθdef
  set H := max D.h θ with hHdef
  have hθ0 : (0 : ℝ) < θ := D.L.hθ
  have hθH : θ ≤ H := le_max_right _ _
  have hhH : D.h ≤ H := le_max_left _ _
  have hH1 : H < 1 := max_lt D.hh₁ (by linarith [D.L.hθ'])
  have hε : (0 : ℝ) < 1 - H := by linarith
  have hM0 := D.hM.1
  set CJ := CJ0 * (D.M + 1) with hCJdef
  have hCJ0 : 0 ≤ CJ := by positivity
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 7
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁, eventually_ge_atTop 2,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hT2 hTε
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  have hTsplit : T ^ (1 - H) * T ^ H = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (H) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (H) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (H) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hS : ∀ n ∈ D.S T, 1 ≤ n ∧ n ≤ ⌊T ^ H⌋₊ ∧ (n : ℝ) ≤ T ^ H := by
    intro n hn
    have hmem := D.hS T hT2 hn
    have h1 := BHB.Red.one_le_of_mem_Krange hmem
    have h2 : (n : ℝ) ≤ T ^ H := (BHB.Red.le_of_mem_Krange hT0.le hmem).trans
      (Real.rpow_le_rpow_of_exponent_le hT1.le hhH)
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange D.L.θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (H)⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Asm.mem_Krange hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (H)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((D.S T).card : ℝ) ≤ M := by
    have hsub : D.S T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : (D.S T).card ≤ M)

  have hterm : ∀ k ∈ Krange D.L.θ T, ‖((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by
    intro k hk
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ BHB.Arith.dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hRHS : 0 ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsq : Squarefree k
    · have hb : |D.L.b T k / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk0]
        exact div_le_div_of_nonneg_right (abs_bcoef_le D hT1 hk) hk0.le
      have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
      have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
      have hlk0 := Real.log_natCast_nonneg k
      have hn_bound : ∀ n ∈ D.S T, ‖(zk D T k n : ℂ) * Jk w T k n‖ ≤
          (if ¬ k ∣ n then 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)
            else 0) := by
        intro n hn
        obtain ⟨hn1, _, hnT⟩ := hS n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        by_cases hkn : k ∣ n
        · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
        rw [if_pos hkn]
        have hpi : 0 < 2 * π * n := by positivity
        have hnT' : 2 * π * n ≤ T :=
          (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
        have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
          rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
        have h1 : (1 : ℝ) ≤ 2 * π * n := by
          have hp3 := Real.pi_gt_three
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc (1 : ℝ) ≤ 2 * π * 1 := by linarith
            _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
        have hYle : k * T / (2 * π * n) ≤ T * T := by
          rw [div_le_iff₀ hpi]
          calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
            _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
        have hYpos : 0 < k * T / (2 * π * n) := by positivity
        have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
          have h := Real.log_le_log hYpos hYle
          rw [Real.log_mul hT0.ne' hT0.ne'] at h
          linarith
        have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY
        have hz : |zk D T k n| ≤ (D.M + 1) * L := by
          have hln : Real.log n ≤ L := Real.log_le_log hn0 (hnT.trans h2θT)
          have hln0 := Real.log_natCast_nonneg n
          unfold zk
          rw [abs_mul]
          have hd : |Real.log n - Real.log k| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul ((D.hM.2 T hT2 n).trans (by linarith)) hd (abs_nonneg _) (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2 := by positivity
        calc |zk D T k n| * ‖Jk w T k n‖
            ≤ ((D.M + 1) * L) * (CJ0 * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)) :=
              mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogY hCJ00) hX)) (norm_nonneg _) (by positivity)
          _ = 3 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              rw [hCJdef]; ring
          _ ≤ 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              have : 0 ≤ CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
                positivity
              nlinarith
      have hsp := ReflectedLog.label_spacing hk1 ((D.S T).filter (fun n => ¬ k ∣ n))
        (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      have hcf : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
        (by exact_mod_cast Finset.card_filter_le _ _ : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ)
          ≤ (D.S T).card).trans hcard
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hsum : ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
          calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = 4 * L * M := by ring
        have h2 : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) * BHB.Arith.dtau 2 k ^ 2 ≤
            M * BHB.Arith.dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
        have h3 : 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2) ≤
            30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
          have hA : 4 * L * M ≤ 4 * L * M * BHB.Arith.dtau 2 k ^ 2 :=
            le_mul_of_one_le_right (by positivity) hτ1
          have hB : M * BHB.Arith.dtau 2 k ^ 2 ≤ L * (M * BHB.Arith.dtau 2 k ^ 2) :=
            le_mul_of_one_le_left (by positivity) hL
          have hC : 0 ≤ 6 * CJ * L ^ 2 := by positivity
          calc 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2)
              ≤ 6 * CJ * L ^ 2 * (4 * L * M * BHB.Arith.dtau 2 k ^ 2 + L * (M * BHB.Arith.dtau 2 k ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
            _ = 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by ring
        refine le_trans ?_ h3
        exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
      calc |D.L.b T k / k| * ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖
          ≤ 1 / k * (30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2) :=
            mul_le_mul hb hsum (norm_nonneg _) (by positivity)
        _ = BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by ring
    · have hb0 : D.L.b T k = 0 := LowBand.b_eq_zero_of_not_squarefree D.L hsq
      rw [hb0, zero_div, abs_zero, zero_mul]
      exact hRHS

  have hKsum : ∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hK : Krange D.L.θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 7 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (H) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (H) = T * T ^ (-(1 - H)) := by
      rw [← Real.rpow_one_add' hT0.le (by linarith)]
      norm_num
    calc L ^ 7 * M ≤ L ^ 7 * T ^ (H) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - H)) * L ^ 7) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 3 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 3 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 7 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LogPart

section Src_Distinct67_WPD_LongDev_LargeCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace LongDev

theorem lcu_gen {θ' : ℝ} (hθ0 : 0 < θ') (hθ1 : θ' < 1 / 2) {H : ℝ → ℝ} (hH : Adm H) {θ₁ h : ℝ}
    (hcut : θ' + 5 * eps θ' ≤ θ₁) (hh : h ≤ 1 - 3 * eps θ') :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop, ∀ (v : ℕ → ℝ) (M : ℝ), 0 ≤ M → v 0 = 0 →
      (∀ n, |v n| ≤ M) → SuppGt (T ^ θ₁) v → SuppLe (T ^ h) v →
      LCU θ' H T (dconv v BHB.MT.kap2) (C * M * Real.log T ^ c) := by
  obtain ⟨C, T₀, c, hC, hband⟩ := D9.large_conductor_band_V hθ0 hθ1 H hH 2
  refine ⟨8 * C, c + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  intro v M hM hv0 hvb hlowv hupv
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith)
  have hX0 : X0 θ' T ≤ A0 θ' T * T ^ θ₁ := by
    unfold X0 A0
    rw [← Real.rpow_add hTpos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hupA : SuppLe (A0 θ' T) v := D9.LargeCondAux.suppLe_mono hupv
    (Real.rpow_le_rpow_of_exponent_le hT1 hh)
  intro g r Q hg hr hQ hcap
  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith) hgT
  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd v g₁ (r * (g / g₁))) (rd BHB.MT.kap2 (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap2_DB h2 r) hM (sq_nonneg _)⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ' H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ θ₁ / g) (rd v g₁ (r * (g / g₁))) := by
      apply BHB.Arith.T2.suppGt_mono (hlowv.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ' T) (rd v g₁ (r * (g / g₁))) := by
      apply D9.LargeCondAux.suppLe_mono (hupA.rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    have := hband T hT₀ g (T ^ θ₁) M _ _ _ hg hM (sq_nonneg _) hX0
      (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁ _)
      (HighPrime.reduced_kap2_DB h2 r) hlow hupp
    simpa [K, b, mul_comm, mul_assoc, mul_left_comm] using this
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv v BHB.MT.kap2) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv v BHB.MT.kap2 hg r
  rw [hrd]
  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 4 * C * M * Real.log T ^ (c + 2) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith) c
      calc K g₁ = C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c := rfl
        _ ≤ C * M * (4 * Real.log T ^ 2) * Real.log T ^ c := by gcongr
        _ = 4 * C * M * Real.log T ^ (c + 2) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 4 * C * M * Real.log T ^ (c + 2) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (4 * C * M * Real.log T ^ (c + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (4 * C * M * Real.log T ^ (c + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
          have hw : 0 ≤ wt g r := by unfold wt; positivity
          have : 4 * C * M * Real.log T ^ (c + 2) ≤ 8 * C * M * Real.log T ^ (c + 2) := by
            have : 0 ≤ C * M * Real.log T ^ (c + 2) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left this hw
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')))
      ≤ (wt g r * (8 * C * M * Real.log T ^ (c + 2))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 8 * C * M * Real.log T ^ (c + 2) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) := by ring

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LargeCond

section Src_Distinct67_WPD_LongDev_SCUSplit

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD

namespace SCU

def Qset (d Z m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => m.factorization p = 1 ∧ ¬ p ∣ d ∧ Z < p

def Qsup (d Z m : ℕ) : ℕ := (Qset d Z m).sup id

def uu (T θ₁ : ℝ) (a : ℕ → ℝ) (d Dm m : ℕ) : ℝ :=
  if Nat.Coprime m Dm then (if T ^ θ₁ < ((d * m : ℕ) : ℝ) then a (d * m) else 0) else 0

def lo (T θ₁ : ℝ) (d Z m₀ : ℕ) : ℕ := max Z (max (Qsup d Z m₀) ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊)

def hi (T h : ℝ) (d m₀ : ℕ) : ℕ := ⌊T ^ h / ((d * m₀ : ℕ) : ℝ)⌋₊

open Classical in

def prange (T θ₁ h : ℝ) (d Dm Z m₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter fun p => p.Prime ∧ Nat.Coprime p (d * m₀ * Dm)

theorem le_Qsup {d Z m p : ℕ} (hp : p ∈ Qset d Z m) : p ≤ Qsup d Z m :=
  Finset.le_sup (f := id) hp

theorem Qsup_mem {d Z m : ℕ} (hg : (Qset d Z m).Nonempty) : Qsup d Z m ∈ Qset d Z m := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hg id
  unfold Qsup; rw [he]; exact hp

theorem Qset_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) : Qset d Z (m₀ * p) = insert p (Qset d Z m₀) := by
  have hfac : ∀ q, (m₀ * p).factorization q = m₀.factorization q + p.factorization q := by
    intro q; rw [Nat.factorization_mul hm₀ hp.ne_zero]; rfl
  have hpp : m₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
  ext q
  simp only [Qset, Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors, hfac]
  constructor
  · rintro ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      rw [hpq, add_zero] at h1
      refine ⟨⟨hq, ?_, hm₀⟩, h1, h2, h3⟩
      exact (Nat.Prime.dvd_mul hq).mp hqd |>.resolve_right fun h =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  · rintro (rfl | ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩)
    · refine ⟨⟨hp, dvd_mul_left _ _, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, hpd, hZ⟩
      rw [hpp, hp.factorization]; simp
    · have hqp : q ≠ p := fun h => hpm (h ▸ (Nat.dvd_of_mem_primeFactors
        (Nat.mem_primeFactors.mpr ⟨hq, hqd, hm₀⟩)))
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      refine ⟨⟨hq, Dvd.dvd.mul_right hqd p, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, h2, h3⟩
      rw [hpq, add_zero]; exact h1

theorem Qsup_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) (hlt : Qsup d Z m₀ < p) : Qsup d Z (m₀ * p) = p := by
  unfold Qsup
  rw [Qset_mul hm₀ hp hpm hpd hZ, Finset.sup_insert]
  exact max_eq_left (le_of_lt (by simpa [Qsup] using hlt))

theorem split_sum {T θ₁ h M : ℝ} {R : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (d Dm Z N : ℕ) (hd : 1 ≤ d) (hN : T ^ h ≤ N)
    (W : ℕ → ℝ → ℝ) (hW : ∀ m, 1 ≤ m → ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * W m (un T p))
    (ψ : ℕ → ℂ) (hψ : ∀ x y, ψ (x * y) = ψ x * ψ y) (φ : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 N, (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m =
      ∑ m₀ ∈ Finset.Icc 1 N, (if Nat.Coprime m₀ Dm then ψ m₀ else 0) *
        ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p) +
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅), (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m := by
  classical
  have hT0 : 0 < T := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun m => (Qset d Z m).Nonempty)]
  have hbad : (Finset.Icc 1 N).filter (fun m => ¬ (Qset d Z m).Nonempty) =
      (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅) := by
    ext m; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hbad]
  congr 1

  set c : ℕ → ℂ := fun m₀ => if Nat.Coprime m₀ Dm then ψ m₀ else 0
  set t : ℕ → ℕ → ℂ := fun m₀ p => ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p)
  set g : ℕ → ℂ := fun m => (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m
  have hpair : ∀ m₀ ∈ Finset.Icc 1 N, ∀ p ∈ prange T θ₁ h d Dm Z m₀,
      c m₀ * t m₀ p = g (m₀ * p) ∧ 1 ≤ m₀ * p ∧ m₀ * p ≤ N ∧ Qsup d Z (m₀ * p) = p ∧
        (Qset d Z (m₀ * p)).Nonempty := by
    intro m₀ hm₀ p hp
    have hm₀' := Finset.mem_Icc.mp hm₀
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp'.1
    obtain ⟨hpr, hcop⟩ := hp'.2
    have hm₀0 : m₀ ≠ 0 := by omega
    have hcop' := (Nat.Prime.coprime_iff_not_dvd hpr).mp hcop
    have hpd : ¬ p ∣ d := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_right h m₀) Dm)
    have hpm : ¬ p ∣ m₀ := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_left h d) Dm)
    have hpD : ¬ p ∣ Dm := fun h => hcop' (Dvd.dvd.mul_left h (d * m₀))
    have hZ : Z < p := lt_of_le_of_lt (le_max_left _ _) hlo
    have hQ : Qsup d Z m₀ < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlo
    have hfl : ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊ < p :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlo
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hlow : T ^ θ₁ < ((d * m₀ * p : ℕ) : ℝ) := by
      have h1 := (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hfl
      rw [div_lt_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hup : ((d * m₀ * p : ℕ) : ℝ) ≤ T ^ h := by
      have h1 := (Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hhi
      rw [le_div_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hmp1 : 1 ≤ m₀ * p := Nat.mul_pos (by omega) hpr.pos
    have hmpN : m₀ * p ≤ N := by
      have : ((m₀ * p : ℕ) : ℝ) ≤ ((d * m₀ * p : ℕ) : ℝ) := by
        have : m₀ * p ≤ d * m₀ * p := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this
      exact_mod_cast this.trans (hup.trans hN)
    refine ⟨?_, hmp1, hmpN, Qsup_mul hm₀0 hpr hpm hpd hZ hQ, ?_⟩
    · simp only [c, t, g, uu]
      have hcop2 : Nat.Coprime (m₀ * p) Dm ↔ Nat.Coprime m₀ Dm :=
        ⟨fun h => Nat.Coprime.coprime_mul_right h, fun h =>
          Nat.Coprime.mul_left h ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hpD)⟩
      have hdm : d * (m₀ * p) = p * (d * m₀) := by ring
      have hW' := hW (d * m₀) (Nat.mul_pos (by omega) (by omega)) p hpr
        (fun h => (Nat.Prime.dvd_mul hpr).mp h |>.elim hpd hpm)
      by_cases hc0 : Nat.Coprime m₀ Dm
      · rw [if_pos hc0, if_pos (hcop2.mpr hc0), if_pos (by rw [← mul_assoc]; exact hlow), hdm, hW', hψ]
        push_cast; ring
      · rw [if_neg hc0, if_neg (fun h => hc0 (hcop2.mp h))]
        simp
    · rw [Qset_mul hm₀0 hpr hpm hpd hZ]; exact Finset.insert_nonempty _ _

  rw [show (∑ m₀ ∈ Finset.Icc 1 N, c m₀ * ∑ p ∈ prange T θ₁ h d Dm Z m₀, t m₀ p) =
      ∑ x ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z), c x.1 * t x.1 x.2 by
    rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, h1, h2, _, h4⟩ := hpair x.1 hx1 x.2 hx2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h4⟩
  · intro x hx _ y hy _ he
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    have qx := (hpair x.1 hx1 x.2 hx2).2.2.2.1
    have qy := (hpair y.1 hy1 y.2 hy2).2.2.2.1
    have hp : x.2 = y.2 := by rw [← qx, ← qy, he]
    have hp0 : 0 < x.2 := (Finset.mem_filter.mp hx2).2.1.pos
    have hm : x.1 = y.1 := by
      rw [hp] at he
      exact Nat.eq_of_mul_eq_mul_right (hp ▸ hp0) he
    exact Sigma.ext hm (heq_of_eq hp)
  · intro m hm hg
    obtain ⟨hmF, hgood⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmF
    have hm0 : m ≠ 0 := by omega
    set p := Qsup d Z m with hpdef
    have hpQ := Qsup_mem hgood
    rw [← hpdef] at hpQ
    have hpQ' := Finset.mem_filter.mp hpQ
    have hpf := hpQ'.1
    obtain ⟨hfac, hpd, hZ⟩ := hpQ'.2
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hpf
    set m₀ := m / p with hm₀def
    have hmm : m₀ * p = m := Nat.div_mul_cancel hpm
    have hm₀0 : m₀ ≠ 0 := by intro h; rw [h, zero_mul] at hmm; omega
    have hpm₀ : ¬ p ∣ m₀ := by
      intro h
      have h2 : p * p ∣ m := by rw [← hmm]; exact Nat.mul_dvd_mul_right h p
      have := (Nat.Prime.pow_dvd_iff_le_factorization hpr hm0).mp (by rw [sq]; exact h2)
      omega
    have hQ : Qsup d Z m₀ < p := by
      have hins := Qset_mul hm₀0 hpr hpm₀ hpd hZ
      rw [hmm] at hins
      have hnot : p ∉ Qset d Z m₀ := fun h =>
        hpm₀ (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      unfold Qsup
      rw [Finset.sup_lt_iff (show (⊥ : ℕ) < p from hpr.pos)]
      intro q hq
      have hqm : q ∈ Qset d Z m := by rw [hins]; exact Finset.mem_insert_of_mem hq
      have hle : q ≤ p := le_Qsup hqm
      exact lt_of_le_of_ne hle (fun h => hnot (h ▸ hq))

    have hu : uu T θ₁ a d Dm m ≠ 0 := by
      intro h; apply hg; simp only [g, h]; simp
    simp only [uu] at hu
    split_ifs at hu with hcop hlow
    rotate_left
    · exact absurd rfl hu
    · exact absurd rfl hu
    have hsupp := (hc.supp _ hu).2.1
    have hpD : ¬ p ∣ Dm := fun h => (Nat.Prime.coprime_iff_not_dvd hpr).mp
      (Nat.Coprime.coprime_dvd_left hpm hcop) h
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm₀0)
      exact_mod_cast this
    have hdm : ((d * m : ℕ) : ℝ) = ((d * m₀ : ℕ) : ℝ) * p := by
      rw [← hmm]; push_cast; ring
    refine ⟨⟨m₀, p⟩, ?_, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
        (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
      · refine max_lt hZ (max_lt hQ ?_)
        refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
        rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
      · refine Nat.le_floor ?_
        rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
      · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
        rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
        · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
          · exact hpd h2
          · exact hpm₀ h2
        · exact hpD h1
    · have hx : (⟨m₀, p⟩ : (_ : ℕ) × ℕ) ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z) := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
          (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
        · refine max_lt hZ (max_lt hQ ?_)
          refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
          rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
        · refine Nat.le_floor ?_
          rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
        · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
          rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
          · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
            · exact hpd h2
            · exact hpm₀ h2
          · exact hpD h1
      obtain ⟨hv, -⟩ := hpair m₀ (Finset.mem_sigma.mp hx).1 p (Finset.mem_sigma.mp hx).2
      simp only
      rw [hv, hmm]; exact hg
    · simp only; exact hmm
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    exact (hpair x.1 hx1 x.2 hx2).1

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUSplit

section Src_Distinct67_WPD_LongDev_SCUWindow

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall

namespace SCU

theorem wvar_le (w : ℝ → ℝ) {Mw : ℝ} (hMw : 0 ≤ Mw) (hvar : eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw)
    {D : ℝ} (hD : 0 < D) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| ≤ Mw := by
  set u : ℕ → ℝ := fun k => Real.log ((a : ℝ) + 1 + k) / D with hu
  have hmono : Monotone u := by
    intro k₁ k₂ hk
    have h1 : (0 : ℝ) < (a : ℝ) + 1 + k₁ := by positivity
    have h2 : ((a : ℝ) + 1 + k₁) ≤ (a : ℝ) + 1 + k₂ := by
      have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
      linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hD.le
  have hmem : ∀ k, u k ∈ Set.Ici (0 : ℝ) := fun k =>
    div_nonneg (Real.log_nonneg (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)) hD.le
  have hs := eVariationOn.sum_le (f := w) (n := b - 1 - a) hmono hmem
  have hconv : ∑ i ∈ Finset.range (b - 1 - a), edist (w (u (i + 1))) (w (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, Real.dist_eq]
  rw [hconv] at hs
  have hs' := (ENNReal.ofReal_le_ofReal_iff hMw).mp (hs.trans hvar)
  have hre : ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| =
      ∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)| := by
    rcases Nat.lt_or_ge a (b - 1) with hlt | hge
    · have hI : Finset.Ioc a (b - 1) = Finset.Ico (a + 1) (b - 1 + 1) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hI, Finset.sum_Ico_eq_sum_range]
      have hn : b - 1 + 1 - (a + 1) = b - 1 - a := by omega
      rw [hn]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [u]
      push_cast
      ring_nf
    · rw [Finset.Ioc_eq_empty (by omega), show b - 1 - a = 0 by omega]
      simp
  rw [hre]
  exact hs'

theorem taper_dyad_gen (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
              (w (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
            C*Mw*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := D9.prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(6*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv w Mw hMw hwb hvar
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX₁' : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  have hLX := Real.log_pos hX₁'
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let hf := fun y : ℝ => H (v*y)
  let hf' := fun y : ℝ => H' (v*y)*v
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |hf y| ≤ U ∧ HasDerivAt hf (hf' y) y ∧ |hf' y| ≤ U/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨hH₀, ?_, ?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      exact (hd (v*y)).comp y inner
    · dsimp [hf']
      rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_right hdH hv).trans hd₁
  have hvsum := D9.L3.variation_on_dyad hXpos ha hab hb hf hf' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) hU (fun y hy => (hpair y hy).2.2)
  have ha1 : 1 ≤ a := by
    have : (1:ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hwv := wvar_le w hMw hvar hDpos a b ha1

  let f := fun y : ℝ => w (Real.log y/D)*H (v*y)
  have hwy : ∀ y : ℝ, 1 ≤ y → |w (Real.log y/D)| ≤ Mw := fun y hy =>
    hwb _ (div_nonneg (Real.log_nonneg hy) hDpos.le)
  have hfb : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ Mw*U := by
    intro y hy
    have hy1 : 1 ≤ y := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                           linarith [hy.1]
    show |w (Real.log y/D)*H (v*y)| ≤ Mw*U
    rw [abs_mul]
    exact mul_le_mul (hwy y hy1) (hpair y hy).1 (abs_nonneg _) hMw
  have hfvar : |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 6*Mw*U := by
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have e1 := hfb b ⟨by exact_mod_cast hab.le, le_rfl⟩
    have e2 := hfb ((a:ℝ)+1) ⟨by linarith, hab'⟩
    have hstep : ∀ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i| ≤
        Mw*|hf ((i:ℝ)+1)-hf i| + U*|w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D)| := by
      intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hi1 : (1:ℝ) ≤ i := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                                 linarith
      have e : f ((i:ℝ)+1)-f i = w (Real.log ((i:ℝ)+1)/D)*(hf ((i:ℝ)+1)-hf i)
          + (w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D))*hf i := by
        simp only [f, hf]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hwy _ (by linarith)) (abs_nonneg _)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpair i ⟨hlo, by linarith⟩).1 (abs_nonneg _)
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hhv : ∑ i ∈ Finset.Ioc a (b-1), |hf ((i:ℝ)+1)-hf i| ≤ 3*U := by
      have := hvsum
      linarith [abs_nonneg (hf b), abs_nonneg (hf ((a:ℝ)+1))]
    have t1 := mul_le_mul_of_nonneg_left hhv hMw
    have t2 := mul_le_mul_of_nonneg_left hwv hU
    nlinarith
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ Mw*U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact hfb n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) (Mw*U) ha hab hb hMf
  push_cast at hm
  have hlog2 : Real.log (2*X) ≤ 2*Real.log X := by
    rw [← Real.log_rpow hXpos, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLX2 : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h1.le h1.le h0.le (by norm_num)
    linarith
  have hbig : 2*Real.log X^(P+3) ≤ X := by
    have h := he X hXX₁
    rw [Real.rpow_neg hXpos.le, Real.rpow_one, inv_mul_le_iff₀ hXpos, mul_one] at h
    calc 2*Real.log X^(P+3) ≤ Real.log X*Real.log X^(P+3) :=
          mul_le_mul_of_nonneg_right hLX2 (by positivity)
      _ = Real.log X^(P+4) := by ring
      _ ≤ X := h
  have hmask : (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) ≤ Mw*U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) = (Mw*U)*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ (Mw*U)*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  apply hm.trans
  calc
    _ ≤ (6*Mw*U)*(C*X/Real.log X^P)+Mw*U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hfvar (by positivity)) hmask
    _ = _ := by dsimp [U]; ring

theorem taper_series_gen (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*Mw*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad_gen P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY w Mw hMw hwb hvar
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*Mw*(X/Real.log X^P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity) w Mw hMw
      hwb hvar
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)

def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (w (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n

theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm w D S a c j = blk H χ g r Dm w D S a b j + blk H χ g r Dm w D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]

theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm w D S a u) ∧ ‖∑' j, blk H χ g r Dm w D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm w D S b U) ∧
      ‖∑' j, blk H χ g r Dm w D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm w D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm w D S b x) ∧ ‖∑' j, blk H χ g r Dm w D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk H χ g r Dm w D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem window_gen (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, blk H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series_gen P hP H hH
  let κ : ℝ := max 1 (1 / c)
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκc : 1 ≤ κ * c := by
    have : 1 / c ≤ κ := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (6*κ^2)),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro w Mw hMw hwb hvar g r Dm q χ S b₀ U hg hgT hDm hDmT hq hqL hχ hb₀ hUS hUT hS0 hST
  let L := Real.log T
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 6*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^c := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^c := (le_max_right _ _).trans hx
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)

  by_cases hUb : U ≤ b₀
  · have hz : blk H χ g r Dm w L S b₀ U = 0 := by
      funext j; simp [blk, Finset.Ioc_eq_empty_of_le hUb]
    rw [hz]
    refine ⟨summable_zero, ?_⟩
    simp only [Pi.zero_apply, tsum_zero, norm_zero]
    positivity
  have hUb' : b₀ < U := lt_of_not_ge hUb
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by exact_mod_cast (hb.trans hUb')
    linarith
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := D9.L3.natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 6*L := by
    have hT3 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ hT₁.le
    have h := D9.L3.natLog_le hT3 hDmT
    rw [Real.log_pow] at h
    push_cast at h; dsimp [L]; linarith
  let E := K₀*Mw*S/L^(B+2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm w L S a u) ∧ ‖∑' j, blk H χ g r Dm w L S a u j‖ ≤ E := by
    have hax : T^c ≤ (a:ℝ) := hb₀.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by
      have : κ * (c * L) ≤ κ * Real.log a := mul_le_mul_of_nonneg_left hla (by linarith)
      dsimp [L] at this ⊢; nlinarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by linarith)
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 6*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 6*L ≤ Real.log a^2 := by
        have : 6*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu w Mw hMw hwb hvar
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+8) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ = C*Mw*(1+Real.log g)^2*(S/Real.log a^P)*(1+Real.log (S/a))^4 := by ring
      _ ≤ C*Mw*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) (by positivity))
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm w L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*Mw*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUWindow

section Src_Distinct67_WPD_LongDev_SCUBad

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD

namespace SCU

def B1 (d Z m : ℕ) : Prop := ∃ p ∈ d.primeFactors, Z < p ∧ p ∣ m

def B2 (Z m : ℕ) : Prop := ∃ p, p.Prime ∧ 2 ≤ m.factorization p ∧ Z < p ^ m.factorization p

theorem bad_structure {T θ₁ θ' h M : ℝ} {R R' : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (hRR : R ≤ R') (hR' : 1 ≤ R') {d Dm Z m : ℕ} (hd : 1 ≤ d) (hdT : (d : ℝ) ≤ T ^ θ')
    (hZ : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R')) (hθ : θ' ≤ θ₁)
    (hm : 1 ≤ m) (hu : uu T θ₁ a d Dm m ≠ 0) (hQ : Qset d Z m = ∅) : B1 d Z m ∨ B2 Z m := by
  have hT0 : 0 < T := by linarith
  simp only [uu] at hu
  split_ifs at hu with hcop hlow
  rotate_left
  · exact absurd rfl hu
  · exact absurd rfl hu
  have hcard : m.primeFactors.card ≤ R :=
    (Finset.card_le_card (Nat.primeFactors_mono (Dvd.intro_left d rfl)
      (Nat.mul_ne_zero (by omega) (by omega)))).trans (hc.supp _ hu).2.2
  set Z' : ℝ := T ^ ((θ₁ - θ') / R') with hZ'
  have hZ'1 : 1 ≤ Z' := Real.one_le_rpow hT.le (div_nonneg (by linarith) (by positivity))

  have hbig : ∃ p ∈ m.primeFactors, Z' < ((p ^ m.factorization p : ℕ) : ℝ) := by
    by_contra hno
    push Not at hno
    have hprod : (m : ℝ) ≤ Z' ^ m.primeFactors.card := by
      have hm' : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
        push_cast; rfl
      rw [hm', ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => by positivity) hno
    have hpow : Z' ^ m.primeFactors.card ≤ T ^ (θ₁ - θ') := by
      calc Z' ^ m.primeFactors.card ≤ Z' ^ R' := pow_le_pow_right₀ hZ'1 (hcard.trans hRR)
        _ = T ^ (θ₁ - θ') := by
          rw [hZ', ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
          congr 1; field_simp
    have hdm : T ^ θ₁ < (d : ℝ) * m := by push_cast at hlow; exact hlow
    have hlow' : T ^ θ' * T ^ (θ₁ - θ') = T ^ θ₁ := by
      rw [← Real.rpow_add hT0]; ring_nf
    have : (d : ℝ) * m ≤ T ^ θ' * T ^ (θ₁ - θ') :=
      mul_le_mul hdT (hprod.trans hpow) (Nat.cast_nonneg _) (Real.rpow_nonneg hT0.le _)
    linarith
  obtain ⟨p, hp, hpv⟩ := hbig
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv1 : 1 ≤ m.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  have hZp : Z < p ^ m.factorization p := by
    have : (Z : ℝ) < ((p ^ m.factorization p : ℕ) : ℝ) := lt_of_le_of_lt hZ hpv
    exact_mod_cast this
  rcases Nat.lt_or_ge (m.factorization p) 2 with hv | hv
  · have hv' : m.factorization p = 1 := by omega
    rw [hv', pow_one] at hZp
    left
    by_contra hnot
    have hpd : ¬ p ∣ d := fun hpd => hnot ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩, hZp,
      Nat.dvd_of_mem_primeFactors hp⟩
    have : p ∈ Qset d Z m := Finset.mem_filter.mpr ⟨hp, hv', hpd, hZp⟩
    rw [hQ] at this
    exact absurd this (Finset.notMem_empty p)
  · right; exact ⟨p, hpp, hv, hZp⟩

theorem sum_multiples_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => k ∣ m), (1 : ℝ) / m ≤ (1 + Real.log N) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have himg : (Finset.Icc 1 N).filter (fun m => k ∣ m) = (Finset.Icc 1 (N / k)).image (fun i => k * i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at h1; omega
        · exact h
      · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk h1, ?_⟩, dvd_mul_right k i⟩
      have := (Nat.le_div_iff_mul_le hk).mp h2
      rw [mul_comm]; exact this
  rw [himg, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hk hxy)]
  have h1 : ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / ((k * i : ℕ) : ℝ) =
      (1 / k) * ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  rw [h1, div_eq_mul_one_div (1 + Real.log N), mul_comm (1 + Real.log N)]
  refine mul_le_mul_of_nonneg_left ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans ?_) (by positivity)
  have : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / k) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N k)
  linarith

theorem exists_exp {p Z : ℕ} (hp : 2 ≤ p) : ∃ e, 2 ≤ e ∧ Z < p ^ e :=
  ⟨Z + 2, by omega, lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp _ |>.trans' (by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

open Classical in

def ee (p Z : ℕ) : ℕ := if h : 2 ≤ p then Nat.find (exists_exp (Z := Z) h) else 2

theorem ee_spec {p Z : ℕ} (hp : 2 ≤ p) : 2 ≤ ee p Z ∧ Z < p ^ ee p Z := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_spec (exists_exp hp)

theorem ee_le {p Z v : ℕ} (hp : 2 ≤ p) (hv : 2 ≤ v) (hZ : Z < p ^ v) : ee p Z ≤ v := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_min' (exists_exp hp) ⟨hv, hZ⟩

theorem sum_min_le {Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤ 3 / Real.sqrt Z := by
  set K := Nat.sqrt Z
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hs0 : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ0
  have hK : (K : ℝ) ≤ Real.sqrt Z := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hZ0.le]; exact_mod_cast Nat.sqrt_le' Z
  have hK1 : Real.sqrt Z < K + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' Z
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ K)]
  have h1 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      1 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), (1 : ℝ) / Z :=
          Finset.sum_le_sum fun n _ => min_le_right _ _
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ K)).card : ℝ) * (1 / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (1 / Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((Finset.Icc 2 N).filter (fun n => n ≤ K)) ⊆ Finset.Icc 1 K := by
            intro n hn
            have h := Finset.mem_filter.mp hn
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, h.2⟩
          have hc := Finset.card_le_card this
          rw [Nat.card_Icc] at hc
          exact_mod_cast (by omega : ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card ≤ K)
      _ ≤ Real.sqrt Z * (1 / Z) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 1 / Real.sqrt Z := by
          have h := Real.mul_self_sqrt hZ0.le
          calc Real.sqrt Z * (1 / Z) = Real.sqrt Z / (Real.sqrt Z * Real.sqrt Z) := by rw [h]; ring
            _ = 1 / Real.sqrt Z := by field_simp
  have h2 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      2 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ Finset.Ioo K (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum fun n _ => (min_le_left _ _).trans_eq (one_div _)).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity
          intro n hn
          have h := Finset.mem_filter.mp hn
          exact Finset.mem_Ioo.mpr ⟨by omega, by have := (Finset.mem_Icc.mp h.1).2; omega⟩
      _ ≤ 2 / (K + 1) := sum_Ioo_inv_sq_le K (N + 1)
      _ ≤ 2 / Real.sqrt Z := div_le_div_of_nonneg_left (by norm_num) hs0 hK1.le
  calc _ ≤ 1 / Real.sqrt Z + 2 / Real.sqrt Z := add_le_add h1 h2
    _ = 3 / Real.sqrt Z := by ring

open Classical in

theorem bad_sum_le {d Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => B1 d Z m ∨ B2 Z m), (1 : ℝ) / m ≤
      (1 + Real.log N) * (d.primeFactors.card / Z + 3 / Real.sqrt Z) := by
  classical
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hL : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  set F := Finset.Icc 1 N
  set P1 := d.primeFactors.filter (fun p => Z < p)
  set P2 := (Finset.Icc 2 N).filter Nat.Prime
  have hpt : ∀ m ∈ F, (if B1 d Z m ∨ B2 Z m then (1 : ℝ) / m else 0) ≤
      ∑ p ∈ P1, (if p ∣ m then (1 : ℝ) / m else 0) +
        ∑ p ∈ P2, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    have hnn : 0 ≤ (1 : ℝ) / m := by positivity
    split_ifs with hB
    · rcases hB with ⟨p, hp, hZp, hpm⟩ | ⟨p, hpp, hv, hZp⟩
      · have hpP : p ∈ P1 := Finset.mem_filter.mpr ⟨hp, hZp⟩
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hpm])
        have h2 : 0 ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
      · have hpm : p ∣ m := by
          have : m.factorization p ≠ 0 := by omega
          exact Nat.dvd_of_factorization_pos this
        have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpm).trans hmN
        have hpP : p ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩, hpp⟩
        have hdiv : p ^ ee p Z ∣ m := by
          have hle := ee_le hpp.two_le hv hZp
          exact (pow_dvd_pow p hle).trans (Nat.ordProj_dvd m p)
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hdiv])
        have h2 : 0 ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
    · exact add_nonneg (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
        (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := F)]
  have hA : ∑ p ∈ P1, ∑ m ∈ F, (if p ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (d.primeFactors.card / Z) := by
    calc _ ≤ ∑ p ∈ P1, (1 + Real.log N) / Z := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp'.1).one_lt.le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le hp1 N).trans ?_
          exact div_le_div_of_nonneg_left hL hZ0 (by exact_mod_cast hp'.2.le)
      _ = (P1.card : ℝ) * ((1 + Real.log N) / Z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d.primeFactors.card : ℝ) * ((1 + Real.log N) / Z) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (1 + Real.log N) * (d.primeFactors.card / Z) := by ring
  have hB : ∑ p ∈ P2, ∑ m ∈ F, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (3 / Real.sqrt Z) := by
    calc _ ≤ ∑ p ∈ P2, (1 + Real.log N) * min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Finset.mem_filter.mp hp).2
          obtain ⟨he2, heZ⟩ := ee_spec (Z := Z) hpp.two_le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)) N).trans ?_
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hL
          · have : (p : ℝ) ^ 2 ≤ ((p ^ ee p Z : ℕ) : ℝ) := by
              push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) he2
            exact div_le_div_of_nonneg_left (by norm_num) (by have := hpp.pos; positivity) this
          · exact div_le_div_of_nonneg_left (by norm_num) hZ0 (by exact_mod_cast heZ.le)
      _ = (1 + Real.log N) * ∑ p ∈ P2, min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by rw [Finset.mul_sum]
      _ ≤ (1 + Real.log N) * ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => le_min (by positivity) (by positivity)) hL
      _ ≤ (1 + Real.log N) * (3 / Real.sqrt Z) := mul_le_mul_of_nonneg_left (sum_min_le hZ N) hL
  calc _ ≤ (1 + Real.log N) * (d.primeFactors.card / Z) + (1 + Real.log N) * (3 / Real.sqrt Z) :=
        add_le_add hA hB
    _ = _ := by ring

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUBad

section Src_Distinct67_WPD_LongDev_SCUParts

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall

namespace SCU

theorem prange_sum_eq {T θ₁ h S : ℝ} (hT : 1 < T) (hS : 0 < S) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (H : ℝ → ℝ) (Wf : ℝ → ℝ) (d Dm Z m₀ j : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * Wf (un T p) : ℝ) : ℂ) * χ (p : ZMod q) *
        (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) =
      (1 / Real.log T : ℂ) * ∑ p ∈ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
          (fun p => Nat.Coprime p (d * m₀ * Dm)),
        (Wf (Real.log p / Real.log T) * H ((j : ℝ) / (S / m₀) * p)) • primeTwist χ p := by
  classical
  have hL : 0 < Real.log T := Real.log_pos hT
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  rw [Finset.mul_sum]
  have hsub : prange T θ₁ h d Dm Z m₀ ⊆ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
      (fun p => Nat.Coprime p (d * m₀ * Dm)) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2.1
    have harg : 1 / S * j * ((m₀ * p : ℕ) : ℝ) = (j : ℝ) / (S / m₀) * p := by
      push_cast; field_simp
    simp only [primeTwist, if_pos hpp, Complex.real_smul, un, harg]
    push_cast
    field_simp
  · intro p hp hnot
    have h := Finset.mem_filter.mp hp
    have hnp : ¬ p.Prime := fun hpr => hnot (Finset.mem_filter.mpr ⟨h.1, hpr, h.2⟩)
    simp [primeTwist, hnp]

theorem bad_part {H : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₀ / (1 + x) ^ 6) {Kd : ℝ}
    (hkd : ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB 2 B a → ∀ X : ℝ, 1 ≤ X →
      ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * 2 + 2) ≤ Kd * B * X * (1 + Real.log X) ^ (2 * 2))
    {κ : ℕ → ℝ} {Bk : ℝ} (hBk : 0 ≤ Bk) (hκ : DB 2 Bk κ) {S : ℝ} (hS : 0 < S) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (Bset : Finset ℕ) (u : ℕ → ℝ) (hB1 : ∀ m ∈ Bset, 1 ≤ m)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) :
    Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) ∧
    ‖∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤
      ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
  have hC₀0 : 0 ≤ C₀ := by
    have := hC₀ 0 le_rfl
    have h1 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans this
    simpa using h1

  have hone : ∀ m ∈ Bset, Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))) ∧
      ∑' j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))‖ ≤
        |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hB1 m hm
    set X := π * S / m with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hX0 : 0 < X := by linarith
    have hs₂ := hκ.summable_decay (c := 1 / X) (by positivity)
    have hs : Summable (fun j : ℕ => |κ j| / (1 + j / X) ^ 6) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
      intro j
      have hbase : 1 ≤ 1 + (j : ℝ) / X := le_add_of_nonneg_right (by positivity)
      rw [show 1 + 1 / X * (j : ℝ) = 1 + j / X by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
    have hmaj : ∀ j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) *
        (H (1 / S * j * m) : ℂ))‖ ≤ (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by
      intro j
      have hj0 : 0 ≤ 1 / S * j * m := by positivity
      have hH := hC₀ _ hj0
      have hcmp : 1 + (j : ℝ) / X ≤ 1 + 1 / S * j * m := by
        have : (j : ℝ) / X ≤ 1 / S * j * m := by
          rw [hX, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          have : (0 : ℝ) ≤ j * m := by positivity
          field_simp
          nlinarith
        linarith
      have hH' : |H (1 / S * j * m)| ≤ C₀ / (1 + j / X) ^ 6 :=
        hH.trans (div_le_div_of_nonneg_left hC₀0 (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 6))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hχ1 := χ.norm_le_one (j : ZMod q)
      have hχ2 := χ.norm_le_one (m : ZMod q)
      calc |κ j| * ‖χ (j : ZMod q)‖ * (|u m| * ‖χ (m : ZMod q)‖ * |H (1 / S * j * m)|)
          ≤ |κ j| * 1 * (|u m| * 1 * (C₀ / (1 + j / X) ^ 6)) := by gcongr
        _ = (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by ring
    have hsn := (hs.mul_left (|u m| * C₀))
    have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmaj hsn
    refine ⟨hn.of_norm, (hn.tsum_le_tsum hmaj hsn).trans ?_⟩
    rw [tsum_mul_left]
    have hb := hkd Bk κ hBk hκ X hX1
    norm_num at hb
    calc |u m| * C₀ * ∑' j : ℕ, |κ j| / (1 + j / X) ^ 6 ≤ |u m| * C₀ * (Kd * Bk * X * (1 + Real.log X) ^ 4) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hsum : Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    have := summable_sum (s := Bset) fun m hm => (hone m hm).1
    convert this using 2 with j
    rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  have heq : ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ m ∈ Bset, ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    rw [← Summable.tsum_finsetSum fun m hm => (hone m hm).1]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact (norm_tsum_le_tsum_norm (hone m hm).1.norm).trans (hone m hm).2

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUParts

section Src_Distinct67_WPD_LongDev_SCUArith

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace LongDev

theorem bad_final {T L S Mb C₀ Kd Bk τ : ℝ} {B : ℕ} {d Z N : ℕ} (u : ℕ → ℝ) (Bset : Finset ℕ)
    (hT1 : 1 < T) (hLdef : L = Real.log T) (hL3 : 3 ≤ L) (hLC : Mb * |C₀| * Kd * (3240 * π) + 3 ≤ L)
    (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hMb : 0 ≤ Mb) (hBk0 : 0 ≤ Bk) (hBk : Bk ≤ (1 + L) ^ 2)
    (hS : 0 < S) (hS2 : S ≤ T ^ 2) (hNT : (N : ℝ) ≤ T) (hBF : Bset ⊆ Finset.Icc 1 N)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) (hu : ∀ m ∈ Bset, |u m| ≤ Mb)
    (hstruct : ∀ m ∈ Bset, u m ≠ 0 → SCU.B1 d Z m ∨ SCU.B2 Z m)
    (hZ1 : 1 ≤ Z) (hτ1 : 1 ≤ τ) (hτZ : τ ≤ (Z : ℝ)) (hτs : τ ≤ Real.sqrt Z)
    (hω : (d.primeFactors.card : ℝ) ≤ 2 * L) (hpow : τ⁻¹ * L ^ (B + 11) ≤ 1) :
    ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      S / L ^ (B + 2) := by
  classical
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  set Q := Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity

  have hstep : ∀ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      if SCU.B1 d Z m ∨ SCU.B2 Z m then Q * S * (1 / m) else 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp (hBF hm)).1
    have hX1 : 1 ≤ π * S / m := by rw [le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hlog0 : 0 ≤ Real.log (π * S / m) := Real.log_nonneg hX1
    have hlogX : 1 + Real.log (π * S / m) ≤ 3 * L := by
      have h1 : Real.log (π * S / m) ≤ Real.log (4 * T ^ 2) :=
        Real.log_le_log (by linarith) ((div_le_self (by positivity) hm1).trans
          (mul_le_mul Real.pi_le_four hS2 hS.le (by norm_num)))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h4 : Real.log 4 < 1.4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      rw [hLdef]; push_cast at h1; linarith
    by_cases hu0 : u m = 0
    · rw [hu0, abs_zero, zero_mul]; split_ifs <;> positivity
    rw [if_pos (hstruct m hm hu0)]
    have hY : (1 + Real.log (π * S / m)) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ (by linarith) hlogX 4
    calc |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4))
        ≤ Mb * (C₀ * (Kd * (1 + L) ^ 2 * (π * S / m) * (3 * L) ^ 4)) := by
          gcongr
          · exact hu m hm
      _ = Q * S * (1 / m) := by rw [hQ]; field_simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_filter]
  have hsub : Bset.filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) ⊆
      (Finset.Icc 1 N).filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) := Finset.filter_subset_filter _ hBF
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (SCU.bad_sum_le hZ1 N) (by positivity)).trans ?_
  have hlogN : 1 + Real.log N ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hNT; rw [hLdef]; linarith
  have hτ0 : 0 < τ := by linarith
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hsq0 : 0 < Real.sqrt Z := by linarith
  have hfrac : (d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z ≤ 3 * L * τ⁻¹ := by
    have h1 : (d.primeFactors.card : ℝ) / Z ≤ 2 * L * τ⁻¹ := by
      rw [div_le_iff₀ hZ0]
      calc (d.primeFactors.card : ℝ) ≤ 2 * L := hω
        _ ≤ 2 * L * τ⁻¹ * Z := by
            rw [mul_assoc]; refine le_mul_of_one_le_right (by positivity) ?_
            rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith [hτZ]
    have h2 : 3 / Real.sqrt Z ≤ 3 * τ⁻¹ := by
      rw [div_le_iff₀ hsq0, mul_assoc]
      refine le_mul_of_one_le_right (by norm_num) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith
    nlinarith [inv_pos.mpr hτ0]
  have hQb : Q ≤ Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by
    have h1 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    rw [hQ]
    have hc : C₀ ≤ |C₀| := le_abs_self _
    calc Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 ≤ Mb * |C₀| * Kd * (4 * L ^ 2) * π * (3 * L) ^ 4 := by
          gcongr
      _ = Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by ring
  set P := Mb * |C₀| * Kd * (324 * π) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPL : 6 * P ≤ L := by rw [hP]; nlinarith [Real.pi_pos]
  calc Q * S * ((1 + Real.log N) * ((d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z))
      ≤ P * L ^ 6 * S * (2 * L * (3 * L * τ⁻¹)) := by
        gcongr
    _ = 6 * P * S * (τ⁻¹ * L ^ 8) := by ring
    _ ≤ 6 * P * S * (L ^ (B + 3))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hk : τ⁻¹ * L ^ 8 * L ^ (B + 3) ≤ 1 := by
          have : τ⁻¹ * L ^ 8 * L ^ (B + 3) = τ⁻¹ * L ^ (B + 11) := by ring
          rw [this]; exact hpow
        have hLp : 0 < L ^ (B + 3) := by positivity
        calc τ⁻¹ * L ^ 8 = (τ⁻¹ * L ^ 8 * L ^ (B + 3)) * (L ^ (B + 3))⁻¹ := by field_simp
          _ ≤ 1 * (L ^ (B + 3))⁻¹ := mul_le_mul_of_nonneg_right hk (by positivity)
          _ = (L ^ (B + 3))⁻¹ := one_mul _
    _ ≤ S / L ^ (B + 2) := by
        rw [show B + 3 = B + 2 + 1 by ring, pow_succ, mul_inv, div_eq_mul_inv]
        have : 6 * P * S * ((L ^ (B + 2))⁻¹ * L⁻¹) = S * (L ^ (B + 2))⁻¹ * (6 * P * L⁻¹) := by ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [mul_inv_le_iff₀ hL0]; linarith

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUArith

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
  rw [Real.rpow_natCast] at hqA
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
      Finset.prod_le_one (fun p h => (hp p h).1) fun p h => (hp p h).2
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
    set Dm := r * (g / d) with hDm
    have hDm1 : 1 ≤ Dm := Nat.mul_pos hr hgd
    have hDmT : (Dm:ℝ) ≤ T := by
      have : Dm ≤ r * g := Nat.mul_le_mul_left r (Nat.div_le_self g d)
      exact (show (Dm:ℝ) ≤ ((r*g:ℕ):ℝ) by exact_mod_cast this).trans hrgT
    have hgdT : ((g / d : ℕ) : ℝ) ≤ T :=
      (show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT
    have hu := D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d Dm
    have hκ := HighPrime.reduced_kap2_DB hgd r
    set F := Finset.Icc 1 N with hFdef
    have hF : ∀ m ∉ F, rd v d Dm m = 0 := by
      intro m hm
      unfold rd
      split_ifs with hcop
      · simp only [hvdef]
        split_ifs with hlow
        · by_contra hne
          obtain ⟨hn1, hnT, -⟩ := hcT.supp _ hne
          apply hm
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0, mul_zero] at hn1; omega
            · exact h0
          · have : ((m:ℕ):ℝ) ≤ ((d*m:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hd1
            exact Nat.le_floor (this.trans (hnT.trans hThT))
        · rfl
      · rfl
    rw [D9.L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ F hF]
    have hψmul : ∀ x y : ℕ, ψ ((x * y : ℕ) : ZMod q) = ψ (x : ZMod q) * ψ (y : ZMod q) := by
      intro x y; rw [Nat.cast_mul, map_mul]
    set Bset := F.filter (fun m => SCU.Qset d Z m = ∅) with hBset

    have hsplit : ∀ j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ F, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j +
        (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := by
      intro j
      have hs := SCU.split_sum (θ₁ := θ₁) hcT hT1 d Dm Z N hd1 hN Wt (fun m hm => (hWt m hm).2.2)
        (fun m => ψ (m : ZMod q)) hψmul (fun m => (H (1 / S * j * m) : ℂ))
      beta_reduce at hs
      have hs' : ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ m₀ ∈ F, (if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
            ∑ p ∈ SCU.prange T θ₁ h d Dm Z m₀, ((un T p * Wt (d * m₀) (un T p) : ℝ) : ℂ) *
              ψ (p : ZMod q) * (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) +
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := hs
      rw [hs', mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
      rw [SCU.prange_sum_eq hT1 hS ψ H (Wt (d * m₀)) d Dm Z m₀ j (Finset.mem_Icc.mp hm₀).1]
      unfold SCU.blk
      ring

    have hwm₀ : ∀ m₀ ∈ F, Summable (SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧
        ‖∑' j, SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1) := by
      intro m₀ hm₀
      obtain ⟨hm₀1, hm₀N⟩ := Finset.mem_Icc.mp hm₀
      have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast hm₀1
      have hm₀1' : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀1
      have hm₀T : (m₀:ℝ) ≤ T := (show (m₀:ℝ) ≤ N by exact_mod_cast hm₀N).trans hNT
      have hdm1 : 1 ≤ d * m₀ := Nat.mul_pos hd1 hm₀1
      obtain ⟨hWb, hWv, -⟩ := hWt (d * m₀) hdm1
      have hdm0 : (0:ℝ) < ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast hdm1
      have hmask1 : 1 ≤ d * m₀ * Dm := Nat.mul_pos hdm1 hDm1
      have hmaskT : ((d * m₀ * Dm : ℕ) : ℝ) ≤ T ^ 3 := by
        push_cast
        have := mul_le_mul (mul_le_mul hdT' hm₀T (by positivity) hT0.le) hDmT (by positivity) (by positivity)
        nlinarith
      have hlo : T ^ c ≤ ((SCU.lo T θ₁ d Z m₀ : ℕ) : ℝ) :=
        hZc.trans (by exact_mod_cast le_max_left _ _)
      have hhi0 : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T ^ h / ((d * m₀ : ℕ) : ℝ) :=
        Nat.floor_le (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)
      have hhiS : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ S / m₀ := by
        refine hhi0.trans ?_
        rw [div_le_div_iff₀ hdm0 hm₀0]
        have : (m₀:ℝ) ≤ ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m₀ hd1
        nlinarith [Real.rpow_nonneg hT0.le h]
      have hhiT : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T := by
        refine hhi0.trans ((div_le_self (Real.rpow_nonneg hT0.le _) ?_).trans hThT)
        exact_mod_cast hdm1
      have hSm : S / m₀ ≤ T ^ 2 := (div_le_self hS.le hm₀1').trans hS₂
      exact hW (Wt (d * m₀)) M hM0 hWb hWv (g / d) r (d * m₀ * Dm) q ψ (S / m₀)
        (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) hgd hgdT hmask1 hmaskT (by omega) hqA hχ hlo
        hhiS hhiT (by positivity) hSm
    have hbad := SCU.bad_part hC₀ hkd (sq_nonneg _) hκ hS ψ Bset (rd v d Dm)
      (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => by
        have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
        have h2 : T ≤ π * S := by
          have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith
        linarith)
    have hsumA : ∀ m₀ ∈ F, Summable (fun j => ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
        (1 / L : ℂ)) * SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j) :=
      fun m₀ hm₀ => (hwm₀ m₀ hm₀).1.mul_left _
    rw [tsum_congr hsplit, Summable.tsum_add (summable_sum hsumA) hbad.1,
      Summable.tsum_finsetSum hsumA]
    refine (norm_add_le _ _).trans ?_

    have hgood : ‖∑ m₀ ∈ F, ∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
        SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ 2 * K * Mb * S / L ^ (B + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m₀ ∈ F, ‖∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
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
      have hH : ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ 2 * L := by
        refine (BHB.Arith.sum_Icc_one_div_le_one_add_log N).trans ?_
        have : Real.log N ≤ L := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
          · exact Real.log_le_log (by exact_mod_cast h0) hNT
        linarith
      have hMM : M ≤ Mb := by rw [hMb]; linarith [le_abs_self M]
      calc K * M * S / L ^ (B + 3) * ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ K * M * S / L ^ (B + 3) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * K * M * S / L ^ (B + 2) := by rw [show B + 3 = B + 2 + 1 by ring, pow_succ]; field_simp
        _ ≤ 2 * K * Mb * S / L ^ (B + 2) := by gcongr

    have hbadb : ‖∑' j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤ S / L ^ (B + 2) := by
      refine hbad.2.trans ?_
      have hC₀0 : 0 ≤ C₀ := by
        have h1 := hC₀ 0 le_rfl
        have h2 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans h1
        simpa using h2
      have hBk : (1 + Real.log (g / d : ℕ)) ^ 2 ≤ (1 + L) ^ 2 := by
        have h0 := Real.log_natCast_nonneg (g / d)
        have h1 : Real.log (g / d : ℕ) ≤ L := Real.log_le_log (by exact_mod_cast hgd) hgdT
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hω : (d.primeFactors.card : ℝ) ≤ 2 * L :=
        (show (d.primeFactors.card : ℝ) ≤ Nat.log 2 d by
          exact_mod_cast D9.L3.card_primeFactors_le_log d).trans (D9.L3.natLog_le hT1.le hdT')
      have hpowT : (T ^ (c / 2))⁻¹ * L ^ (B + 11) ≤ 1 := by
        have := hpow T hTT₁
        rwa [Real.rpow_neg hT0.le] at this
      have hτZ : T ^ (c / 2) ≤ (Z : ℝ) := by
        refine le_trans ?_ hZc
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
      exact bad_final (rd v d Dm) Bset hT1 hLdef hL3 hLC hC₀0 hKd hMb0.le (sq_nonneg _) hBk hS hS₂ hNT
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
        (fun m hm hum => SCU.bad_structure hcT hT1 hRR hR'1 hd1 hdT hZ2 hθ'₁.le
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 hum (Finset.mem_filter.mp hm).2)
        hZ1 hTc2 hτZ hsqZ hω hpowT
    calc _ ≤ 2 * K * Mb * S / L ^ (B + 2) + S / L ^ (B + 2) := add_le_add hgood hbadb
      _ = E := by rw [hE]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
    rw [← dtau_two]
    have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
    have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
    unfold wt
    calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
      _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one (by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hLB : L ^ B ≤ L ^ (B + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  calc (g.divisors.card : ℝ) * E ≤ wt g r * E := mul_le_mul_of_nonneg_right hcard hE0
    _ ≤ wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by unfold wt; positivity)
        rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hS₁ hLB (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * K * Mb + 1 by positivity)]
    _ ≤ 2 * (2 * K * Mb + 1) / L ^ B * wt g r * ((q:ℝ) * r * T) := by
        have hw : 0 ≤ wt g r := by unfold wt; positivity
        have : (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B ≤ 2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [show (0:ℝ) ≤ (2 * K * Mb + 1) * ((q:ℝ)*r*T) by positivity]
        calc wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B)
            ≤ wt g r * (2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := mul_le_mul_of_nonneg_left this hw
          _ = _ := by ring

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond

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

section Src_Distinct67_WPD_Asm_Flat

open Filter
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD

namespace Flat

def g (u : ℕ → ℝ) (p j : ℕ) : ℝ := if j = 0 then 1 else u p / (p : ℝ) ^ j

theorem g_nonneg (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (p j : ℕ) : 0 ≤ g u p j := by
  unfold g; split_ifs
  · exact zero_le_one
  · exact div_nonneg (hu p) (by positivity)

theorem term_eq (u : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    (∏ p ∈ n.primeFactors, u p) / n = ∏ p ∈ P, g u p (n.factorization p) := by
  rw [← Finset.prod_subset hP]
  · have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
      push_cast; rfl
    rw [hn', ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold g
    rw [if_neg]
    exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))).ne'
  · intro p _ hp
    unfold g
    rw [if_pos]
    exact Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)

theorem euler_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ j ∈ Finset.range (N + 1), g u p j := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]
  have hPf : ∀ n ∈ Finset.Icc 1 N, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hn' := Finset.mem_Icc.mp hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hpn.trans hn'.2⟩, hpp⟩
  set φ : ℕ → (P → ℕ) := fun n i => n.factorization i
  have hφ : ∀ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n = ∏ i : P, g u i (φ n i) := by
    intro n hn
    rw [term_eq u (by have := (Finset.mem_Icc.mp hn).1; omega) (hPf n hn), ← Finset.prod_coe_sort P]
  rw [Finset.sum_congr rfl hφ]
  have hinj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ he
    have h₁' := Finset.mem_Icc.mp h₁
    have h₂' := Finset.mem_Icc.mp h₂
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
    by_cases hp : p ∈ P
    · exact congrFun he ⟨p, hp⟩
    · have z : ∀ n ∈ Finset.Icc 1 N, n.factorization p = 0 := by
        intro n hn
        by_contra hz
        have hpf : p ∈ n.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hz
        exact hp (hPf n hn hpf)
      rw [z n₁ h₁, z n₂ h₂]
  have himg : (Finset.Icc 1 N).image φ ⊆ Fintype.piFinset fun _ : P => Finset.range (N + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.factorization_lt _ (by omega)).le.trans hn'.2))
  calc ∑ n ∈ Finset.Icc 1 N, ∏ i : P, g u i (φ n i)
      = ∑ x ∈ (Finset.Icc 1 N).image φ, ∏ i : P, g u i (x i) :=
        (Finset.sum_image (f := fun x : P → ℕ => ∏ i : P, g u i (x i)) hinj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : P => Finset.range (N + 1)), ∏ i : P, g u i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ =>
          Finset.prod_nonneg fun i _ => g_nonneg u hu _ _

theorem sum_g_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), g u p j ≤ 1 + 2 * u p / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set r : ℝ := 1 / p
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one hp0]; linarith
  have hr2 : r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  rw [Finset.sum_range_succ']
  have hshift : ∑ j ∈ Finset.range N, g u p (j + 1) = u p / p * ∑ j ∈ Finset.range N, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [if_neg (Nat.succ_ne_zero j), pow_succ]
    simp only [r, one_div, inv_pow]
    field_simp
  rw [hshift]
  have hgeo : ∑ j ∈ Finset.range N, r ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.range N, r ^ j ≤ ∑' j, r ^ j :=
          Summable.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j) (summable_geometric_of_lt_one hr0 hr1)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
      _ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hu0 : 0 ≤ u p / p := div_nonneg (hu p) hp0.le
  have : u p / p * ∑ j ∈ Finset.range N, r ^ j ≤ u p / p * 2 := mul_le_mul_of_nonneg_left hgeo hu0
  have hg0 : g u p 0 = 1 := by unfold g; rw [if_pos rfl]
  rw [hg0]
  linarith [show u p / p * 2 = 2 * u p / p by ring]

def Cflat : ℝ := Real.exp (2 + 2 * (Real.log 4 + 4) / Real.log 2)

theorem flat_bound {T : ℝ} (hT : 2 ≤ T) (S : Finset ℕ) (c : ℕ → ℝ) (M : ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ T) (hc : ∀ n ∈ S, |c n| ≤ M * ∏ p ∈ n.primeFactors, un T p) :
    ∑ n ∈ S, |c n| / n ≤ |M| * Cflat := by
  have hT1 : 1 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u : ℕ → ℝ := fun p => un T p
  have hu : ∀ p, 0 ≤ u p := fun p => div_nonneg (Real.log_natCast_nonneg p) hL.le
  set N := ⌊T⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hSN : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hprod_nonneg : ∀ n : ℕ, 0 ≤ ∏ p ∈ n.primeFactors, u p := fun n => Finset.prod_nonneg fun p _ => hu p

  have step1 : ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ S, |c n| / n ≤ ∑ n ∈ S, |M| * ((∏ p ∈ n.primeFactors, u p) / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          exact (hc n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hprod_nonneg n))
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |M| * ((∏ p ∈ n.primeFactors, u p) / n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSN fun n _ _ =>
            mul_nonneg (abs_nonneg _) (div_nonneg (hprod_nonneg n) (Nat.cast_nonneg n))

  set P := (Finset.Icc 1 N).filter Nat.Prime
  have step2 : ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      Real.exp (∑ p ∈ P, 2 * u p / p) := by
    refine (euler_le u hu N).trans ?_
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun j _ => g_nonneg u hu p j) fun p hp => ?_
    refine (sum_g_le u hu (Finset.mem_filter.mp hp).2 N).trans ?_
    have := Real.add_one_le_exp (2 * u p / p)
    linarith

  have step3 : ∑ p ∈ P, 2 * u p / p ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
    have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN1)
    rw [Nat.floor_natCast] at hM
    have hM' : ∑ n ∈ Finset.Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
      have := (abs_le.mp hM).2; linarith
    have hlogN : Real.log N ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast hN1) hNT
    have hsub : ∑ p ∈ P, Λ p / p ≤ ∑ n ∈ Finset.Ioc 0 N, Λ n / n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
      · intro p hp
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, (Finset.mem_Icc.mp h.1).2⟩
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    have heq : ∑ p ∈ P, 2 * u p / p = 2 / Real.log T * ∑ p ∈ P, Λ p / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      simp only [u, un]
      field_simp
    rw [heq]
    have h1 : ∑ p ∈ P, Λ p / p ≤ Real.log T + (Real.log 4 + 4) := by linarith
    have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
    calc 2 / Real.log T * ∑ p ∈ P, Λ p / p ≤ 2 / Real.log T * (Real.log T + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 + 2 * (Real.log 4 + 4) / Real.log T := by field_simp
      _ ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
          have := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h4) hl2 hL2
          linarith
  calc ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := step1
    _ ≤ |M| * Real.exp (∑ p ∈ P, 2 * u p / p) := mul_le_mul_of_nonneg_left step2 (abs_nonneg _)
    _ ≤ |M| * Cflat := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr step3) (abs_nonneg _)

theorem card_divisors_le {T : ℝ} (hT : 2 ≤ T) {n R : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T)
    (hR : n.primeFactors.card ≤ R) :
    (n.divisors.card : ℝ) ≤ 2 ^ R * (1 + Real.log T) ^ R := by
  have hn0 : n ≠ 0 := by omega
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Nat.card_divisors hn0]
  push_cast
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log T) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : ((p ^ n.factorization p : ℕ) : ℝ) ≤ T :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd)).trans hnT
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log T := by
      have h1 : (n.factorization p : ℝ) * Real.log 2 ≤ (n.factorization p : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2) (Nat.cast_nonneg _)
      have h2 : (n.factorization p : ℝ) * Real.log p = Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have h3 : Real.log ((p ^ n.factorization p : ℕ) : ℝ) ≤ Real.log T :=
        Real.log_le_log (by have : 0 < p ^ n.factorization p := pow_pos hpp.pos _; exact_mod_cast this) hle
      linarith
    have hv0 : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
    nlinarith
  have hbase : (1 : ℝ) ≤ 2 * (1 + Real.log T) := by linarith
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℕ) + 1 : ℝ)
      ≤ ∏ _p ∈ n.primeFactors, 2 * (1 + Real.log T) :=
        Finset.prod_le_prod (fun p _ => by positivity) hfac
    _ = (2 * (1 + Real.log T)) ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ (2 * (1 + Real.log T)) ^ R := pow_le_pow_right₀ hbase hR
    _ = 2 ^ R * (1 + Real.log T) ^ R := by rw [mul_pow]

end Flat

end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Flat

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
  exact ⟨Finset.prod_nonneg fun p h => (hp p h).1, Finset.prod_le_one (fun p h => (hp p h).1) fun p h => (hp p h).2⟩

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
