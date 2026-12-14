/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Tap
set_option maxHeartbeats 4000000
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
section Src_Distinct67_WPE_Pointwise
open MeasureTheory Filter
open scoped BigOperators Matrix
noncomputable section
namespace Distinct67
theorem re_star_mul (x y : ℂ) : (star x * y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]
theorem re_mul_star (x y : ℂ) : (x * star y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]
theorem re_star_mul_comm (x y : ℂ) : (star x * y).re = (x * star y).re := by
  rw [re_star_mul, re_mul_star]
theorem star_ofReal_mul (r : ℝ) (z : ℂ) : star ((r : ℂ) * z) = (r : ℂ) * star z := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
theorem psd_re_form_nonneg {N : Type*} [Fintype N] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef) (d : N → ℂ) :
    0 ≤ ∑ a, ∑ b, Z a b * (star (d a) * d b).re := by
  have h1 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).re)
  have h2 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).im)
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1 h2
  have : ∑ a, ∑ b, Z a b * (star (d a) * d b).re =
      ∑ a, ∑ b, (d a).re * (Z a b * (d b).re) + ∑ a, ∑ b, (d a).im * (Z a b * (d b).im) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [re_star_mul]; ring
  rw [this]
  exact add_nonneg h1 h2
theorem psd_completed_square {N K : Type*} [Fintype N] [Fintype K] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef)
    (v : N → ℂ) (a : K → ℂ) (B : Matrix K N ℝ) :
    2 * (∑ x, ∑ y, Z x y * ∑ i, B i x * (a i * star (v y)).re) -
        ∑ x, ∑ y, Z x y * ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re ≤
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re := by
  set w : N → ℂ := fun x => ∑ i, (B i x : ℂ) * a i with hw
  have hsym : ∀ x y, Z x y = Z y x := fun x y => by
    have := hZ.isHermitian.apply y x
    simpa only [star_trivial] using this
  have h0 := psd_re_form_nonneg hZ (fun x => v x - w x)
  have e1 : ∀ x y, (star (v x - w x) * (v y - w y)).re =
      (star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re + (star (w x) * w y).re := by
    intro x y
    simp only [star_sub, sub_mul, mul_sub, Complex.sub_re]
    ring
  have e2 : ∀ x y, (star (w x) * v y).re = ∑ i, B i x * (a i * star (v y)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_ofReal_mul, mul_assoc, Complex.re_ofReal_mul, re_star_mul_comm]
  have e3 : ∀ x y, (star (v x) * w y).re = (star (w y) * v x).re := by
    intro x y
    rw [re_star_mul, re_star_mul]; ring
  have e4 : ∀ x y, (star (w x) * w y).re = ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_ofReal_mul]
    have : (B i x : ℂ) * star (a i) * ((B l y : ℂ) * a l) =
        ((B i x * B l y : ℝ) : ℂ) * (star (a i) * a l) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, re_star_mul_comm]
  simp only [e1] at h0
  have hswap : ∑ x, ∑ y, Z x y * (star (v x) * w y).re = ∑ x, ∑ y, Z x y * (star (w x) * v y).re := by
    simp only [e3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym]
  have hexp : ∑ x, ∑ y, Z x y * ((star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re +
      (star (w x) * w y).re) =
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re - ∑ x, ∑ y, Z x y * (star (v x) * w y).re -
        ∑ x, ∑ y, Z x y * (star (w x) * v y).re + ∑ x, ∑ y, Z x y * (star (w x) * w y).re := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hswap] at h0
  simp only [e2, e4] at h0
  linarith
theorem psd_inner_le_frob_trace {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Y : ι → ι → ℝ) :
    ∑ p, ∑ q, H p q * Y p q ≤ Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * H.trace := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hH
  have hHpq : ∀ p q, H p q = ∑ k, v k p * v k q := by
    intro p q
    rw [hv, Matrix.sum_apply]
    simp [Matrix.vecMulVec_apply, star_trivial]
  have htr : H.trace = ∑ k, ∑ p, v k p ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [Matrix.diag, hHpq, sq]
  have hk : ∀ k, ∑ p, ∑ q, v k p * v k q * Y p q ≤ Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * ∑ p, v k p ^ 2 := by
    intro k
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun pq => v k pq.1 * v k pq.2) (fun pq => Y pq.1 pq.2)
    simp only [Finset.univ_product_univ.symm, Finset.sum_product] at hcs
    have hsq : ∑ p, ∑ q, (v k p * v k q) ^ 2 = (∑ p, v k p ^ 2) ^ 2 := by
      rw [sq (∑ p : ι, v k p ^ 2 : ℝ), Finset.sum_mul_sum]
      simp only [mul_pow]
    rw [hsq] at hcs
    have hA : 0 ≤ ∑ p, v k p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hB : 0 ≤ ∑ p, ∑ q, Y p q ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
    have := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA] at this
    calc ∑ p, ∑ q, v k p * v k q * Y p q ≤ |∑ p, ∑ q, v k p * v k q * Y p q| := le_abs_self _
      _ ≤ (∑ p, v k p ^ 2) * Real.sqrt (∑ p, ∑ q, Y p q ^ 2) := this
      _ = _ := mul_comm _ _
  calc ∑ p, ∑ q, H p q * Y p q = ∑ p, ∑ q, ∑ k, v k p * v k q * Y p q := by
        simp only [hHpq, Finset.sum_mul]
    _ = ∑ p, ∑ k, ∑ q, v k p * v k q * Y p q := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ k, ∑ p, ∑ q, v k p * v k q * Y p q := Finset.sum_comm
    _ ≤ ∑ k, Real.sqrt (∑ p, ∑ q, Y p q ^ 2) * ∑ p, v k p ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [htr, Finset.mul_sum]
theorem frob_kron_le {ν : ℕ} {ι : Type*} [Fintype ι] (G : Fin ν → Fin ν → ℂ) (x : ι → ℂ) :
    ∑ p : Fin ν × ι, ∑ q : Fin ν × ι, ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤
      (∑ j, ∑ k, ‖G j k‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ 2 := by
  have h1 : ∀ p q : Fin ν × ι, ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤
      ‖G p.1 q.1‖ ^ 2 * ‖x p.2‖ ^ 2 * ‖x q.2‖ ^ 2 := by
    intro p q
    have := Complex.abs_re_le_norm (G p.1 q.1 * x p.2 * star (x q.2))
    have h2 : ((G p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2 ≤ ‖G p.1 q.1 * x p.2 * star (x q.2)‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow] at h2
    exact h2
  calc _ ≤ ∑ p : Fin ν × ι, ∑ q : Fin ν × ι, ‖G p.1 q.1‖ ^ 2 * ‖x p.2‖ ^ 2 * ‖x q.2‖ ^ 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    _ = ∑ j, ∑ i, ∑ k, ∑ i', ‖G j k‖ ^ 2 * ‖x i‖ ^ 2 * ‖x i'‖ ^ 2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ j, ∑ k, ∑ i, ∑ i', ‖G j k‖ ^ 2 * (‖x i‖ ^ 2 * ‖x i'‖ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = _ := by
        rw [sq (∑ i : ι, ‖x i‖ ^ 2 : ℝ), Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
theorem trace_form_eq {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K] (Z : Matrix N N ℝ)
    (Δ : Matrix K N ℝ) (M : Matrix K K ℝ) (hM : IsUnit M.det) (hMs : Mᵀ = M) :
    2 * (∑ x, ∑ y, Z x y * ∑ i, (M⁻¹ * Δ) i x * Δ i y) -
        ∑ x, ∑ y, Z x y * ∑ i, ∑ l, (M⁻¹ * Δ) i x * (M⁻¹ * Δ) l y * M i l =
      Matrix.trace (Z * (Δᵀ * M⁻¹ * Δ)) := by
  set X := Δᵀ * M⁻¹ * Δ with hX
  have hT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMs]
  have hBt : Δᵀ * M⁻¹ = (M⁻¹ * Δ)ᵀ := by rw [Matrix.transpose_mul, hT]
  have h1 : ∀ x y, ∑ i, (M⁻¹ * Δ) i x * Δ i y = X x y := by
    intro x y
    rw [hX, Matrix.mul_apply, hBt]
    rfl
  have h2 : ∀ x y, ∑ i, ∑ l, (M⁻¹ * Δ) i x * (M⁻¹ * Δ) l y * M i l = X x y := by
    intro x y
    have hX' : X = (M⁻¹ * Δ)ᵀ * M * (M⁻¹ * Δ) := by
      rw [hX, ← hBt, Matrix.mul_assoc (Δᵀ * M⁻¹), ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hM,
        Matrix.one_mul]
    rw [hX', Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hXs : ∀ x y, X y x = X x y := by
    intro x y
    have : Xᵀ = X := by rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, hT, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    exact congrFun (congrFun this x) y
  have h3 : Matrix.trace (Z * X) = ∑ x, ∑ y, Z x y * X x y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hXs]
  simp only [h1, h2, h3]
  ring
end Distinct67
end
end Src_Distinct67_WPE_Pointwise
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
