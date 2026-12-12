/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part52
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
section Src_Distinct67_Limit
open MeasureTheory Filter Complex Topology
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67
structure SPoly (nL : ℕ) where
  n : ℕ
  c : Fin n → ℝ
  A : Fin n → (Fin nL →₀ ℕ)
  B : Fin n → (Fin nL →₀ ℕ)
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
def wordEval (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) : ℂ := (monoWord L m).eval ψ T s
def eval (U : SPoly nL) (ψ T : ℝ) (s : ℂ) : ℂ :=
  ∑ i, (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i))
def Short (U : SPoly nL) : Prop := ∀ i j, monoLen L (U.A i) + monoLen L (U.B j) ≤ 1
def meanSq (U : SPoly nL) (ψ : ℝ) : ℝ :=
  ∑ i, ∑ j, U.c i * U.c j *
    pairing ((monoWord L (U.A i + U.B j)).kern.dilate ψ) ((monoWord L (U.A j + U.B i)).kern.dilate ψ)
end SPoly
def locMeanSq {nL : ℕ} (L : Fin nL → Letter) (x : Loc nL) (ψ : ℝ) : ℝ :=
  pairing ((lpKern L x.p).dilate ψ) ((lpKern L x.p).dilate ψ)
def locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) : ℝ :=
  ∑ p, ∑ q, H p q *
    ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
      x p.2 * star (x q.2)).re
structure DualData where
  nL : ℕ
  L : Fin nL → Letter
  ν : ℕ
  W : Fin ν → Window
  K : ℕ
  taper : Fin K → Polynomial ℝ
  N : ℕ
  v : Fin N → MvPolynomial (Fin nL) ℝ
  Z0 : Matrix (Fin N) (Fin N) ℝ
  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → ℝ → ℝ → ℂ → ℂ
  Zu : (c : Fin 3) → Matrix (Fin (nu c)) (Fin (nu c)) ℝ
  nx : Fin 3 → ℕ
  x : (c : Fin 3) → Fin (nx c) → Loc nL
  H : (c : Fin 3) → Matrix (Fin ν × Fin (nx c)) (Fin ν × Fin (nx c)) ℝ
  nF : ℕ
  sF : Fin nF → ℝ
  MF : Fin nF → (Fin nL →₀ ℕ) × (Fin nL →₀ ℕ)
  nR : Fin 3 → ℕ
  e : (c : Fin 3) → Fin (nR c) → ℝ
  U : (c : Fin 3) → Fin (nR c) → SPoly nL
  V : (c : Fin 3) → Fin (nR c) → SPoly nL
namespace DualData
variable (D : DualData)
structure WellFormed : Prop where
  letters : ∀ i, (D.L i).Regular
  taper0 : ∀ i, (D.taper i).eval 0 = 0
  taperInd : LinearIndependent ℝ D.taper
  vlen : ∀ a, lpLenLE D.L (D.v a) 1
  Flen : ∀ i, monoLen D.L (D.MF i).1 ≤ 1 ∧ monoLen D.L (D.MF i).2 ≤ 1
  Ushort : ∀ c k, (D.U c k).Short D.L
  Vshort : ∀ c k, (D.V c k).Short D.L
  xlen : ∀ c i, lpLenLE D.L (D.x c i).p 1
  Z0psd : D.Z0.PosSemidef
  Zupsd : ∀ c, (D.Zu c).PosSemidef
  Hpsd : ∀ c, (D.H c).PosSemidef
def S0 (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ a, ∑ b, D.Z0 a b * (star (lpEval D.L ψ T s (D.v a)) * lpEval D.L ψ T s (D.v b)).re
def Sc (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  (∑ i, ∑ l, D.Zu c i l * (star (D.u c i ψ T s) * D.u c l ψ T s).re) +
    locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s
def Fval (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ i, D.sF i * (SPoly.wordEval D.L ψ T s (D.MF i).1 * star (SPoly.wordEval D.L ψ T s (D.MF i).2)).re
def Rval (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ∑ k, D.e c k * ((D.U c k).eval D.L ψ T s * star ((D.V c k).eval D.L ψ T s)).re
def Identities : Prop :=
  ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zeta23.zetaZeroConfig.carrier,
    D.S0 ψ T z + D.Sc 0 ψ T z = 1 + D.Fval ψ T z + D.Rval 0 ψ T z ∧
    D.Sc 1 ψ T z = 1 / 2 + D.Fval ψ T z + D.Rval 1 ψ T z ∧
    D.Sc 2 ψ T z = D.Fval ψ T z + D.Rval 2 ψ T z
def DeltaMat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ :=
  Matrix.of fun i a => Delta (D.taper i) θ ψ (lpKern D.L (D.v a))
def DMat (θ : ℝ) : Matrix (Fin D.K) (Fin D.K) ℝ := Matrix.of fun i l => Dgram (D.taper i) (D.taper l) θ
def sigma (ψ : ℝ) : ℝ :=
  ∑ i, D.sF i * pairing ((monoWord D.L (D.MF i).1).kern.dilate ψ) ((monoWord D.L (D.MF i).2).kern.dilate ψ)
def epsR (ψ : ℝ) : ℝ :=
  ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)
def gramNorm : ℝ := Real.sqrt (∑ j, ∑ k, ‖∫ z, (D.W j).g z * star ((D.W k).g z)‖ ^ 2)
def bfun (θ ψ : ℝ) : ℝ :=
  Matrix.trace (D.Z0 * ((D.DeltaMat θ ψ)ᵀ * (D.DMat θ)⁻¹ * D.DeltaMat θ ψ)) - D.sigma ψ - D.epsR ψ -
    (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ
def bound : ℝ := D.bfun (1 / 2) 1
end DualData
theorem classInd_zero_or_one (c : Fin 3) (m : ℕ) : classInd c m = 0 ∨ classInd c m = 1 := by
  fin_cases c <;> simp only [classInd] <;> split_ifs <;> simp
theorem classInd_nonneg (c : Fin 3) (m : ℕ) : 0 ≤ classInd c m := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num
theorem classInd_le_one (c : Fin 3) (m : ℕ) : classInd c m ≤ 1 := by
  rcases classInd_zero_or_one c m with h | h <;> rw [h] <;> norm_num
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
theorem wordEval_add (ψ T : ℝ) (s : ℂ) (m m' : Fin nL →₀ ℕ) :
    wordEval L ψ T s (m + m') = wordEval L ψ T s m * wordEval L ψ T s m' := by
  simp only [wordEval, monoWord_add, Word.eval_add]
theorem norm_eval_sq (U : SPoly nL) (ψ T : ℝ) (s : ℂ) :
    ‖U.eval L ψ T s‖ ^ 2 = ∑ i, ∑ j, U.c i * U.c j *
      (wordEval L ψ T s (U.A i + U.B j) * star (wordEval L ψ T s (U.A j + U.B i))).re := by
  rw [← re_mul_star_self, eval, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wordEval_add, wordEval_add]
  have : (U.c i : ℂ) * wordEval L ψ T s (U.A i) * star (wordEval L ψ T s (U.B i)) *
      star ((U.c j : ℂ) * wordEval L ψ T s (U.A j) * star (wordEval L ψ T s (U.B j))) =
      ((U.c i * U.c j : ℝ) : ℂ) * (wordEval L ψ T s (U.A i) * wordEval L ψ T s (U.B j) *
        star (wordEval L ψ T s (U.A j) * wordEval L ψ T s (U.B i))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]
theorem mean_sq (I : Inputs) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hL : ∀ i, (L i).Regular) (U : SPoly nL) (hU : U.Short L) :
    MomentLimit w (fun T z => ‖U.eval L ψ T z‖ ^ 2) (U.meanSq L ψ) := by
  refine MomentLimit.congr (fun T z => (norm_eval_sq L U ψ T z).symm) ?_
  refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun j _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular L hL _) (monoWord_regular L hL _) ?_ ?_
  · rw [monoWord_len, monoLen_add]; exact hU i j
  · rw [monoWord_len, monoLen_add]; exact hU j i
end SPoly
theorem Loc.norm_eval_sq {nL : ℕ} (L : Fin nL → Letter) (x : Loc nL) (ψ T : ℝ) (s : ℂ) :
    ‖x.eval L ψ T s‖ ^ 2 = (lpEval L ψ T s x.p * star (lpEval L ψ T s x.p)).re := by
  rw [re_mul_star_self]
  unfold Loc.eval
  split <;> simp [norm_star]
theorem star_integral_mul_star (a b : ℝ → ℂ) :
    star (∫ z, a z * star (b z)) = ∫ z, b z * star (a z) := by
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext z
  simp [Complex.star_def, mul_comm]
theorem locForm_eq_locFormQ {ν : ℕ} (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) :
    locForm W ψ T μ H x s = locFormQ W ψ T μ H x s +
      (ψ⁻¹ - 1) * ∑ p, ∑ q, H p q *
        ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)).re := by
  unfold locForm locFormQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hentry : (Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
        (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Mo, Matrix.of_apply, Gmat, phiW, ccStar,
      Matrix.vecMulVec_apply, Qwin, star_sub, star_mul', zero_div, sub_zero, Pi.star_apply, smul_eq_mul,
      star_integral_mul_star]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by
      rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [h12]
    push_cast
    ring
  rw [hentry]
  have : ((-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2) =
      (-Qwin W ψ T p.1 q.1 s - star (Qwin W ψ T q.1 p.1 s) - (μ : ℂ) * (cvec W p.1 * star (cvec W q.1))) *
        x p.2 * star (x q.2) +
      (((ψ⁻¹ - 1 : ℝ)) : ℂ) * ((∫ z, (W p.1).g z * star ((W q.1).g z)) * x p.2 * star (x q.2)) := by ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul]
  ring
namespace DualData
variable (D : DualData)
def gram (j k : Fin D.ν) : ℂ := ∫ z, (D.W j).g z * star ((D.W k).g z)
theorem gramNorm_nonneg : 0 ≤ D.gramNorm := Real.sqrt_nonneg _
theorem gram_term_le {ι : Type*} [Fintype ι] {H : Matrix (Fin D.ν × ι) (Fin D.ν × ι) ℝ} (hH : H.PosSemidef)
    (x : ι → ℂ) :
    ∑ p, ∑ q, H p q * (D.gram p.1 q.1 * x p.2 * star (x q.2)).re ≤
      D.gramNorm * (H.trace * ∑ i, ‖x i‖ ^ 2) := by
  have h1 := psd_inner_le_frob_trace hH (fun p q => (D.gram p.1 q.1 * x p.2 * star (x q.2)).re)
  have h2 := frob_kron_le D.gram x
  have htr := hH.trace_nonneg
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : Real.sqrt (∑ p : Fin D.ν × ι, ∑ q : Fin D.ν × ι, ((D.gram p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2) ≤
      D.gramNorm * ∑ i, ‖x i‖ ^ 2 := by
    calc _ ≤ Real.sqrt ((∑ j, ∑ k, ‖D.gram j k‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _),
          Real.sqrt_sq hx]; rfl
  calc _ ≤ _ := h1
    _ ≤ D.gramNorm * (∑ i, ‖x i‖ ^ 2) * H.trace := mul_le_mul_of_nonneg_right h3 htr
    _ = _ := by ring
def det (θ T : ℝ) (s : ℂ) (i : Fin D.K) : ℂ := detector (D.taper i) θ T s
def vval (ψ T : ℝ) (s : ℂ) (a : Fin D.N) : ℂ := lpEval D.L ψ T s (D.v a)
def Bmat (θ ψ : ℝ) : Matrix (Fin D.K) (Fin D.N) ℝ := (D.DMat θ)⁻¹ * D.DeltaMat θ ψ
def G1 (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * (D.det θ T s i * star (D.vval ψ T s y)).re) -
    ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * (D.det θ T s i * star (D.det θ T s l)).re
def G2 (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ :=
  classInd c (Zeta23.zeroMult s) * locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T s) s
def xsq (c : Fin 3) (ψ T : ℝ) (s : ℂ) : ℝ := ∑ i, ‖(D.x c i).eval D.L ψ T s‖ ^ 2
def UV (c : Fin 3) (k : Fin (D.nR c)) (ψ T : ℝ) (s : ℂ) : ℝ :=
  ‖(D.U c k).eval D.L ψ T s‖ * ‖(D.V c k).eval D.L ψ T s‖
def lower (θ ψ T : ℝ) (s : ℂ) : ℝ :=
  D.G1 θ ψ T s + ∑ c, D.G2 c ψ T s - (ψ⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * D.xsq c ψ T s -
    D.Fval ψ T s - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T s
theorem DMat_transpose (θ : ℝ) : (D.DMat θ)ᵀ = D.DMat θ := by
  ext i l
  simp only [Matrix.transpose_apply, DMat, Matrix.of_apply, Dgram]
  congr 1
  · ring
  · congr 1
    rw [mul_comm (Polynomial.eval 1 (D.taper l))]
    congr 2
    exact intervalIntegral.integral_congr fun x _ => by ring
theorem DMat_isUnit_det (hD : D.WellFormed) {θ : ℝ} (hθ : 0 < θ) : IsUnit (D.DMat θ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Dgram_posDef D.taper hD.taper0 hD.taperInd hθ).isUnit
theorem lower_le (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ}
    (hT : 1 < T) (z : Zc) : D.lower θ ψ T z ≤ 1 / (Zeta23.zeroMult z : ℝ) := by
  set m := Zeta23.zeroMult z with hmdef
  have hm : 1 ≤ m := one_le_zeroMult z
  set κG := (ψ⁻¹ - 1) * D.gramNorm
  have hκG : 0 ≤ κG := mul_nonneg (by rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le) D.gramNorm_nonneg
  have hxsq : ∀ c, 0 ≤ D.xsq c ψ T z := fun c => Finset.sum_nonneg fun i _ => sq_nonneg _
  have htr : ∀ c, 0 ≤ (D.H c).trace := fun c => (hD.Hpsd c).trace_nonneg
  set ee : Fin 3 → ℝ := fun c => κG * ((D.H c).trace * D.xsq c ψ T z) -
    locForm D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
  have hS : ∀ c, classInd c m = 1 → -ee c ≤ D.Sc c ψ T z := by
    intro c _
    have hu := psd_re_form_nonneg (hD.Zupsd c) (fun i => D.u c i ψ T z)
    have hE := D.gram_term_le (hD.Hpsd c) (fun i => (D.x c i).eval D.L ψ T z)
    have hl := locForm_eq_locFormQ D.W ψ T (classMu c) (D.H c) (fun i => (D.x c i).eval D.L ψ T z) z
    have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ ψ⁻¹ - 1 by
      rw [sub_nonneg, one_le_inv₀ hψ]; exact hψ1.le)
    simp only [ee, Sc, κG, xsq]
    unfold gram at hmul
    nlinarith
  have hpt := cert_pointwise hm (D.S0 ψ T z) (D.Fval ψ T z) (fun c => D.Sc c ψ T z)
    (fun c => D.Rval c ψ T z) ee hS (hid ψ hψ hψ1 T hT z)
  have hc : D.G1 θ ψ T z ≤ classInd 0 m * D.S0 ψ T z := by
    by_cases h1 : m = 1
    · have : classInd 0 m = 1 := by simp [classInd, h1]
      rw [this, one_mul]
      exact psd_completed_square hD.Z0psd (D.vval ψ T z) (D.det θ T z) (D.Bmat θ ψ)
    · have : classInd 0 m = 0 := by simp [classInd, h1]
      rw [this, zero_mul]
      have hd : ∀ i, D.det θ T z i = 0 := by
        intro i
        simp only [det, detector, BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z h1, zero_mul, zero_div]
      simp [G1, hd]
  have he : ∀ c, classInd c m * D.Rval c ψ T z ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
    intro c
    have h0 := classInd_nonneg c m
    have h1 := classInd_le_one c m
    have hR : |D.Rval c ψ T z| ≤ ∑ k, |D.e c k| * D.UV c k ψ T z := by
      unfold Rval UV
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    calc classInd c m * D.Rval c ψ T z ≤ classInd c m * |D.Rval c ψ T z| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |D.Rval c ψ T z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hR
  have hee : ∀ c, classInd c m * ee c ≤ κG * ((D.H c).trace * D.xsq c ψ T z) - D.G2 c ψ T z := by
    intro c
    have h1 := classInd_le_one c m
    have hpos : 0 ≤ κG * ((D.H c).trace * D.xsq c ψ T z) := mul_nonneg hκG (mul_nonneg (htr c) (hxsq c))
    simp only [ee, G2, mul_sub]
    rw [← hmdef]
    nlinarith [classInd_nonneg c m]
  simp only [Fin.sum_univ_three] at hpt he hee ⊢
  unfold lower
  simp only [Fin.sum_univ_three, Finset.mul_sum, mul_add]
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have hee0 := hee 0; have hee1 := hee 1; have hee2 := hee 2
  linarith
theorem G1_mean (I : Inputs) (hD : D.WellFormed) {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (w : BHB.Weight) :
    MomentLimit w.toHeightWeight (D.G1 θ ψ)
      (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
        ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) := by
  refine MomentLimit.sub (MomentLimit.const_mul 2 ?_) ?_
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
    exact poly_mixed D.L I w (D.taper i) (hD.taper0 i) hθ hθ' hψ hψ1 hD.letters (D.v y) (hD.vlen y)
  · refine MomentLimit.sum _ fun x _ => MomentLimit.sum _ fun y _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.sum _ fun l _ => MomentLimit.const_mul _ ?_
    exact I.detector_gram w (D.taper i) (D.taper l) (hD.taper0 i) (hD.taper0 l) hθ hθ'
theorem xsq_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight)
    (c : Fin 3) : MomentLimit w (D.xsq c ψ) (∑ i, locMeanSq D.L (D.x c i) ψ) := by
  refine MomentLimit.congr (fun T z => ?_) (MomentLimit.sum _ fun i _ =>
    poly_mean D.L I w hψ hψ1 hD.letters (D.x c i).p (D.x c i).p (hD.xlen c i) (hD.xlen c i))
  simp only [xsq, Loc.norm_eval_sq]
theorem F_mean (I : Inputs) (hD : D.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : TMA.HeightWeight) :
    MomentLimit w (D.Fval ψ) (D.sigma ψ) := by
  refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ ?_
  refine I.word_mean w hψ hψ1 _ _ (monoWord_regular D.L hD.letters _) (monoWord_regular D.L hD.letters _) ?_ ?_
  · rw [monoWord_len]; exact (hD.Flen i).1
  · rw [monoWord_len]; exact (hD.Flen i).2
theorem UV_avg_le {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {T : ℝ} (hT : 1 < T)
    (hf : Smb w (fun T z => f T z ^ 2) T) (hg : Smb w (fun T z => g T z ^ 2) T) :
    Smb w (fun T z => |f T z * g T z|) T ∧
      avg w (fun T z => |f T z * g T z|) T ≤
        Real.sqrt (avg w (fun T z => f T z ^ 2) T * avg w (fun T z => g T z ^ 2) T) := by
  have hD := dsc_pos hT
  obtain ⟨hs, hle⟩ := tsum_weighted_cs (fun z : Zc => cw_nonneg w T z) hf hg
  refine ⟨hs, ?_⟩
  unfold avg
  rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hD.le]
  exact div_le_div_of_nonneg_right hle hD.le
theorem main_estimate (I : Inputs) (hD : D.WellFormed) (hid : D.Identities) {θ ψ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (w : BHB.Weight) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
      w.kap1 * D.bfun θ ψ - η ≤ avg w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
  set W := w.toHeightWeight with hW
  have hL := hD.letters
  have hG1 := D.G1_mean I hD hθ hθ' hψ hψ1 w
  have hG2 : ∀ c, MomentNonneg W (D.G2 c ψ) := fun c =>
    I.loc W D.W hψ hψ1 D.L hL (Fin (D.nx c)) (D.x c) (hD.xlen c) (D.H c) (hD.Hpsd c) (classMu c)
      (classInd c) (fun m => ⟨classInd_nonneg c m, classInd_le_one c m⟩) (fun m hm => classInd_eq_zero_of_lt hm)
  have hx := D.xsq_mean I hD hψ hψ1 W
  have hF := D.F_mean I hD hψ hψ1 W
  have hU : ∀ c k, MomentLimit W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) ((D.U c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I W hψ hψ1 hL _ (hD.Ushort c k)
  have hV : ∀ c k, MomentLimit W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) ((D.V c k).meanSq D.L ψ) :=
    fun c k => SPoly.mean_sq D.L I W hψ hψ1 hL _ (hD.Vshort c k)
  have hmass := I.mass W
  set κG := (ψ⁻¹ - 1) * D.gramNorm
  set Lf : ℝ → ℝ := fun T => avg W (D.G1 θ ψ) T - κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T -
    avg W (D.Fval ψ) T - ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)
  have hLf : Tendsto Lf atTop (𝓝 (W.kap1 * D.bfun θ ψ)) := by
    have t1 := hG1.tendsto
    have t2 : Tendsto (fun T => κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T) atTop
        (𝓝 (κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul (hx c).tendsto)
    have t3 := hF.tendsto
    have t4 : Tendsto (fun T => ∑ c, ∑ k, |D.e c k| *
        Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
          avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T)) atTop
        (𝓝 (∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)))) :=
      tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ =>
        tendsto_const_nhds.mul (((hU c k).tendsto.mul (hV c k).tendsto).sqrt)
    have h := ((t1.sub t2).sub t3).sub t4
    have hk := kap1_pos W
    have hsq : ∀ c k, Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ)) =
        W.kap1 * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
      intro c k
      rw [show W.kap1 * (D.U c k).meanSq D.L ψ * (W.kap1 * (D.V c k).meanSq D.L ψ) =
        W.kap1 ^ 2 * ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    have htrace := trace_form_eq D.Z0 (D.DeltaMat θ ψ) (D.DMat θ) (D.DMat_isUnit_det hD hθ)
      (D.DMat_transpose θ)
    have hval : W.kap1 * D.bfun θ ψ =
        W.kap1 * (2 * (∑ x, ∑ y, D.Z0 x y * ∑ i, D.Bmat θ ψ i x * D.DeltaMat θ ψ i y) -
          ∑ x, ∑ y, D.Z0 x y * ∑ i, ∑ l, D.Bmat θ ψ i x * D.Bmat θ ψ l y * D.DMat θ i l) -
        κG * ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) -
        W.kap1 * D.sigma ψ -
        ∑ c, ∑ k, |D.e c k| * Real.sqrt (W.kap1 * (D.U c k).meanSq D.L ψ *
          (W.kap1 * (D.V c k).meanSq D.L ψ)) := by
      have r1 : ∑ c, (D.H c).trace * (W.kap1 * ∑ i, locMeanSq D.L (D.x c i) ψ) =
          W.kap1 * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) ψ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have r2 : ∑ c, ∑ k, |D.e c k| * (W.kap1 *
          Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ)) =
          W.kap1 * ∑ c, ∑ k, |D.e c k| * Real.sqrt ((D.U c k).meanSq D.L ψ * (D.V c k).meanSq D.L ψ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [hsq]
      rw [r1, r2]
      unfold bfun epsR
      rw [Bmat, htrace]
      simp only [κG]
      ring
    rw [hval]
    exact h
  have hsmb1 : ∀ᶠ T : ℝ in atTop, Smb W (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    filter_upwards [hmass.eventually_summable] with T hT
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg W T z) (by positivity))
      (fun z => ?_) (by simpa using hT)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw W.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw W.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg W T z)
      _ = TMA.cw W.h T z := mul_one _
  have hG2ev : ∀ c, ∀ᶠ T : ℝ in atTop, Smb W (D.G2 c ψ) T ∧ -(η / 6) ≤ avg W (D.G2 c ψ) T := fun c =>
    ((hG2 c).eventually_summable).and ((hG2 c).eventually_ge (by positivity))
  have hUVev : ∀ c k, ∀ᶠ T : ℝ in atTop,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := fun c k =>
    ((hU c k).eventually_summable).and ((hV c k).eventually_summable)
  have hUVall : ∀ᶠ T : ℝ in atTop, ∀ c k,
      Smb W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T ∧
        Smb W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T := by
    exact eventually_all.mpr fun c => eventually_all.mpr (hUVev c)
  have hxall : ∀ᶠ T : ℝ in atTop, ∀ c, Smb W (D.xsq c ψ) T :=
    eventually_all.mpr fun c => (hx c).eventually_summable
  filter_upwards [hLf.eventually (lt_mem_nhds (show W.kap1 * D.bfun θ ψ - η / 2 < W.kap1 * D.bfun θ ψ by
      linarith)), hG2ev 0, hG2ev 1, hG2ev 2, hUVall, hxall, hG1.eventually_summable, hF.eventually_summable,
      hsmb1, eventually_gt_atTop (1 : ℝ)]
    with T hLT h0 h1 h2 hUVT hxT hG1T' hFT' hsT hT
  have hG1T : Smb W (D.G1 θ ψ) T := hG1T'
  have hFT : Smb W (D.Fval ψ) T := hFT'
  have hUVs : ∀ c k, Smb W (D.UV c k ψ) T ∧ avg W (D.UV c k ψ) T ≤
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) := by
    intro c k
    have := UV_avg_le (f := fun T z => ‖(D.U c k).eval D.L ψ T z‖) (g := fun T z => ‖(D.V c k).eval D.L ψ T z‖)
      hT (hUVT c k).1 (hUVT c k).2
    have e : (fun T z => |‖(D.U c k).eval D.L ψ T z‖ * ‖(D.V c k).eval D.L ψ T z‖|) = D.UV c k ψ := by
      funext T z; unfold UV; exact abs_of_nonneg (by positivity)
    rw [e] at this
    exact this
  have hG2s : Smb W (fun T z => ∑ c, D.G2 c ψ T z) T :=
    Smb.sum _ fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]
  have hxs : Smb W (fun T z => κG * ∑ c, (D.H c).trace * D.xsq c ψ T z) T :=
    Smb.const_mul _ (Smb.sum _ fun c _ => Smb.const_mul _ (hxT c))
  have hUVsum : Smb W (fun T z => ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T :=
    Smb.sum _ fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1
  have hlow : Smb W (D.lower θ ψ) T :=
    Smb.sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum
  have hmono := avg_mono hT hlow hsT (fun z => D.lower_le hD hid hψ hψ1 hT z)
  have hsplit : avg W (D.lower θ ψ) T = avg W (D.G1 θ ψ) T + ∑ c, avg W (D.G2 c ψ) T -
      κG * ∑ c, (D.H c).trace * avg W (D.xsq c ψ) T - avg W (D.Fval ψ) T -
      ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := by
    have e1 : avg W (D.lower θ ψ) T = avg W (fun T z => D.G1 θ ψ T z + ∑ c, D.G2 c ψ T z -
        κG * ∑ c, (D.H c).trace * D.xsq c ψ T z - D.Fval ψ T z - ∑ c, ∑ k, |D.e c k| * D.UV c k ψ T z) T := rfl
    rw [e1, avg_sub (Smb.sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT) hUVsum,
      avg_sub (Smb.sub (Smb.add hG1T hG2s) hxs) hFT,
      avg_sub (Smb.add hG1T hG2s) hxs, avg_add hG1T hG2s, avg_const_mul,
      avg_sum _ (fun c _ => by fin_cases c; exacts [h0.1, h1.1, h2.1]),
      avg_sum _ (fun c _ => Smb.const_mul _ (hxT c)),
      avg_sum _ (fun c _ => Smb.sum _ fun k _ => Smb.const_mul _ (hUVs c k).1)]
    have r3 : ∀ c, avg W (fun T z => ∑ k, |D.e c k| * D.UV c k ψ T z) T =
        ∑ k, |D.e c k| * avg W (D.UV c k ψ) T := fun c => by
      rw [avg_sum _ (fun k _ => Smb.const_mul _ (hUVs c k).1)]
      simp only [avg_const_mul]
    simp only [avg_const_mul, r3]
  have hUVle : ∑ c, ∑ k, |D.e c k| * avg W (D.UV c k ψ) T ≤ ∑ c, ∑ k, |D.e c k| *
      Real.sqrt (avg W (fun T z => ‖(D.U c k).eval D.L ψ T z‖ ^ 2) T *
        avg W (fun T z => ‖(D.V c k).eval D.L ψ T z‖ ^ 2) T) :=
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hUVs c k).2 (abs_nonneg _)
  have hLT' : W.kap1 * D.bfun θ ψ - η / 2 < Lf T := hLT
  simp only [Lf] at hLT'
  rw [hsplit] at hmono
  simp only [Fin.sum_univ_three] at hmono hLT' hUVle ⊢
  have := h0.2; have := h1.2; have := h2.2
  show w.kap1 * D.bfun θ ψ - η ≤ _
  have hk : w.kap1 = W.kap1 := rfl
  rw [hk]
  linarith
end DualData
theorem avg_one_sub_inv {w : TMA.HeightWeight} {T : ℝ} (h1 : Smb w (fun _ _ => 1) T)
    (h2 : Smb w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T) :
    avg w (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T =
      avg w (fun _ _ => 1) T - avg w (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T :=
  avg_sub (f := fun _ _ => 1) (g := fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) h1 h2
theorem bfun_continuous (D : DualData) (hD : D.WellFormed) :
    ContinuousWithinAt (fun q : ℝ × ℝ => D.bfun q.1 q.2) (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1) (1 / 2, 1) := by
  refine ContinuousAt.continuousWithinAt ?_
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hψ : (0 : ℝ) < 1 := one_pos
  have hW : ∀ m : Fin D.nL →₀ ℕ, (monoWord D.L m).kern.Regular := fun m =>
    Word.kern_regular fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hD.letters i
  have hpair : ∀ A C : Kern, A.Regular → C.Regular →
      ContinuousAt (fun q : ℝ × ℝ => pairing (A.dilate q.2) (C.dilate q.2)) (1 / 2, 1) := fun A C hA hC =>
    ContinuousAt.comp (g := fun ψ => pairing (A.dilate ψ) (C.dilate ψ)) (f := Prod.snd)
      (pairing_dilate_continuousAt hA hC hψ) continuous_snd.continuousAt
  have hDelta : ContinuousAt (fun q : ℝ × ℝ => D.DeltaMat q.1 q.2) (1 / 2, 1) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun a =>
      Delta_continuousAt (hD.taper0 i) (lpKern_regular D.L hD.letters (D.v a)) hθ hψ
  have hDM : ContinuousAt (fun q : ℝ × ℝ => D.DMat q.1) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun θ => D.DMat θ) (f := Prod.fst)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun l => Dgram_continuousAt _ _ hθ.ne')
      continuous_fst.continuousAt
  have hunit : IsUnit (D.DMat (1 / 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Dgram_posDef D.taper hD.taper0 hD.taperInd hθ).isUnit
  have hinv : ContinuousAt (fun q : ℝ × ℝ => (D.DMat q.1)⁻¹) (1 / 2, 1) :=
    continuousAt_matrix_inv_of_isUnit hDM hunit
  have hΦ : Continuous fun p : Matrix (Fin D.K) (Fin D.N) ℝ × Matrix (Fin D.K) (Fin D.K) ℝ =>
      Matrix.trace (D.Z0 * (p.1ᵀ * p.2 * p.1)) :=
    (continuous_const.matrix_mul
      ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst)).matrix_trace
  have htr : ContinuousAt (fun q : ℝ × ℝ =>
      Matrix.trace (D.Z0 * ((D.DeltaMat q.1 q.2)ᵀ * (D.DMat q.1)⁻¹ * D.DeltaMat q.1 q.2))) (1 / 2, 1) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (D.DeltaMat q.1 q.2, (D.DMat q.1)⁻¹)) hΦ.continuousAt
      (hDelta.prodMk hinv)
  have hsig : ContinuousAt (fun q : ℝ × ℝ => D.sigma q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have hmean : ∀ U : SPoly D.nL, ContinuousAt (fun q : ℝ × ℝ => U.meanSq D.L q.2) (1 / 2, 1) := fun U =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      continuousAt_const.mul (hpair _ _ (hW _) (hW _))
  have heps : ContinuousAt (fun q : ℝ × ℝ => D.epsR q.2) (1 / 2, 1) :=
    tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun k _ => continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp ((hmean _).mul (hmean _)))
  have hinvψ : ContinuousAt (fun q : ℝ × ℝ => q.2⁻¹) (1 / 2, 1) :=
    ContinuousAt.comp (g := fun ψ : ℝ => ψ⁻¹) (f := Prod.snd) (continuousAt_inv₀ one_ne_zero)
      continuous_snd.continuousAt
  have hloc : ContinuousAt (fun q : ℝ × ℝ =>
      (q.2⁻¹ - 1) * D.gramNorm * ∑ c, (D.H c).trace * ∑ i, locMeanSq D.L (D.x c i) q.2) (1 / 2, 1) :=
    ((hinvψ.sub continuousAt_const).mul continuousAt_const).mul
      (tendsto_finsetSum _ fun c _ => continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
        hpair _ _ (lpKern_regular D.L hD.letters _) (lpKern_regular D.L hD.letters _)))
  exact ((htr.sub hsig).sub heps).sub hloc
theorem cor63_fixed (I : Inputs) (D : DualData) (hD : D.WellFormed) (hid : D.Identities)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) :
    DistinctBound (D.bfun θ ψ) := by
  intro η hη
  set b := D.bfun θ ψ
  set ε := η / (4 * (|1 - b| + 1)) with hεdef
  have hεpos : 0 < ε := by positivity
  obtain ⟨w, hw⟩ := I.weight ε hεpos
  refine ⟨w.toHeightWeight, ?_⟩
  have hk1 := kap1_ge_one w.toHeightWeight
  have hmass := I.mass w.toHeightWeight
  have hmain := D.main_estimate I hD hid hθ hθ' hψ hψ1 w (show 0 < η / 4 by positivity)
  have hmt := hmass.tendsto
  filter_upwards [hmain, hmt.eventually (gt_mem_nhds (show w.toHeightWeight.kap1 * 1 <
      w.toHeightWeight.kap1 * 1 + η / 4 by linarith)), hmass.eventually_summable, eventually_gt_atTop (1 : ℝ)]
    with T h1 h2 hs1 hT
  have hs2 : Smb w.toHeightWeight (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg _ T z) (by positivity))
      (fun z => ?_) (by simpa using hs1)
    have h1 : (1 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast one_le_zeroMult z
    calc TMA.cw w.h T z * (1 / (Zeta23.zeroMult z : ℝ)) ≤ TMA.cw w.h T z * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; exact h1) (cw_nonneg _ T z)
      _ = TMA.cw w.h T z := mul_one _
  have hs1' : Smb w.toHeightWeight (fun _ _ => 1) T := hs1
  have hs : Smb w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T := Smb.sub hs1' hs2
  refine ⟨_, hs.hasSum, ?_⟩
  have hD := dsc_pos hT
  have e := avg_mul_dsc (w := w.toHeightWeight) (f := fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) hT
  have e2 := avg_one_sub_inv (w := w.toHeightWeight) (T := T) hs1' hs2
  have hkb : w.kap1 * (1 - b) ≤ (1 - b) + η / 4 := by
    have ha : (w.kap1 - 1) * (1 - b) ≤ (w.kap1 - 1) * |1 - b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    have hb : (w.kap1 - 1) * |1 - b| ≤ ε * |1 - b| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hc : ε * |1 - b| ≤ η / 4 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (1 - b)]
    nlinarith
  have hfin : avg w.toHeightWeight (fun _ _ => 1) T - avg w.toHeightWeight
      (fun _ z => 1 / (Zeta23.zeroMult z : ℝ)) T ≤ 1 - b + η := by
    have : w.kap1 = w.toHeightWeight.kap1 := rfl
    simp only [mul_one] at h2
    nlinarith
  calc _ = avg w.toHeightWeight (fun _ z => 1 - 1 / (Zeta23.zeroMult z : ℝ)) T * TMA.Dsc T := e.symm
    _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_right hfin hD.le
theorem cor63 (I : Inputs) (D : DualData) (hD : D.WellFormed) (hid : D.Identities) :
    DistinctBound D.bound := by
  apply DistinctBound.of_lt
  intro κ' hκ'
  have hc := bfun_continuous D hD
  have hne : (𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo (by norm_num),
      closure_Ioo (by norm_num)]
    exact ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have h1 : ∀ᶠ q in 𝓝[Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 1] ((1 : ℝ) / 2, (1 : ℝ)), κ' < D.bfun q.1 q.2 :=
    hc.eventually (lt_mem_nhds hκ')
  have hev : ∀ᶠ q in 𝓝[Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1] ((1 : ℝ) / 2, (1 : ℝ)),
      κ' < D.bfun q.1 q.2 ∧ q ∈ Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 1 :=
    (h1.filter_mono (nhdsWithin_mono _ (Set.prod_mono Set.Ioo_subset_Ioc_self
      Set.Ioo_subset_Ioc_self))).and self_mem_nhdsWithin
  obtain ⟨q, hq, hq'⟩ := hev.exists
  exact (cor63_fixed I D hD hid hq'.1.1 hq'.1.2 hq'.2.1 hq'.2.2).mono hq.le
end Distinct67
end
end Src_Distinct67_Limit
section Src_Distinct67_WPE_Reduce
open MeasureTheory Filter
open scoped BigOperators Matrix
noncomputable section
namespace Distinct67
theorem pairing_one_one : pairing 1 1 = 1 := by
  unfold pairing
  rw [tsum_eq_single 0]
  · simp only [pairTerm, pairT1, pairT2, Kern.one_f, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, if_true, mul_one, one_ne_zero, if_false,
      zero_mul, add_zero, Nat.zero_add, integral_zero, sub_zero]
    have hIci : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := Set.eq_univ_of_forall fun x => fun i => i.elim0
    rw [hIci, Measure.restrict_univ, integral_const, smul_eq_mul, mul_one]
    have : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_of_empty _ _
    simp [this]
  · intro r hr
    have h1 : ∀ u : Fin r → ℝ, pairT1 1 1 r u = 0 := fun u => by
      simp [pairT1, Kern.one_f, hr]
    have h2 : ∀ w : Fin (r + 1) → ℝ, pairT2 1 1 r w = 0 := fun w => by
      simp [pairT2, Kern.one_f, hr]
    simp only [pairTerm, h1, h2, integral_zero, sub_zero, mul_zero]
section Len
variable {nL : ℕ} (L : Fin nL → Letter)
theorem lpLenLE_zero (a : ℝ) : lpLenLE L 0 a := fun m hm => by simp at hm
theorem lpLenLE_one {a : ℝ} (ha : 0 ≤ a) : lpLenLE L 1 a := by
  intro m hm
  classical
  rw [MvPolynomial.support_one] at hm
  have : m = 0 := by simpa using hm
  rw [this, monoLen_zero]
  exact ha
theorem lpLenLE.add' {p q : MvPolynomial (Fin nL) ℝ} {a : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q a) :
    lpLenLE L (p + q) a := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h
theorem lpLenLE.sum' {ι : Type*} (s : Finset ι) {p : ι → MvPolynomial (Fin nL) ℝ} {a : ℝ}
    (hp : ∀ i ∈ s, lpLenLE L (p i) a) : lpLenLE L (∑ i ∈ s, p i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lpLenLE_zero L a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hp b (Finset.mem_insert_self b s)).add' L (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))
theorem lpLenLE.smul {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (c : ℝ) (hp : lpLenLE L p a) :
    lpLenLE L (c • p) a := by
  intro m hm
  exact hp m (MvPolynomial.support_smul hm)
theorem lpLenLE.pow {p : MvPolynomial (Fin nL) ℝ} {a : ℝ} (ha : 0 ≤ a) (hp : lpLenLE L p a) (k : ℕ) :
    lpLenLE L (p ^ k) (k * a) := by
  induction k with
  | zero => simpa using lpLenLE_one L le_rfl
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul L hp
    refine this.mono L (le_of_eq ?_)
    push_cast; ring
theorem lpLenLE.finsuppProd {ι : Type*} [DecidableEq ι] (G : ι →₀ ℕ) {p : ι → MvPolynomial (Fin nL) ℝ}
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, lpLenLE L (p i) (a i)) :
    lpLenLE L (G.prod fun i k => p i ^ k) (G.sum fun i k => k * a i) := by
  unfold Finsupp.prod Finsupp.sum
  induction G.support using Finset.induction_on with
  | empty => simpa using lpLenLE_one L le_rfl
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact ((hp b).pow L (ha b) (G b)).mul L ih
end Len
theorem sum_equivFin {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    ∑ i : Fin S.card, f (S.equivFin.symm i).1 = ∑ x ∈ S, f x := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl
namespace SPoly
variable {nL : ℕ} (L : Fin nL → Letter)
def ofProd (p q : MvPolynomial (Fin nL) ℝ) : SPoly nL where
  n := (p.support ×ˢ q.support).card
  c i := p.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.1 *
    q.coeff ((p.support ×ˢ q.support).equivFin.symm i).1.2
  A i := ((p.support ×ˢ q.support).equivFin.symm i).1.1
  B i := ((p.support ×ˢ q.support).equivFin.symm i).1.2
theorem ofProd_eval (p q : MvPolynomial (Fin nL) ℝ) (ψ T : ℝ) (s : ℂ) :
    (ofProd p q).eval L ψ T s = lpEval L ψ T s p * star (lpEval L ψ T s q) := by
  unfold eval ofProd
  simp only
  rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ((p.coeff x.1 *
    q.coeff x.2 : ℝ) : ℂ) * wordEval L ψ T s x.1 * star (wordEval L ψ T s x.2)),
    Finset.sum_product, lpEval_eq_sum, lpEval_eq_sum, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [star_ofReal_mul]
  unfold wordEval
  push_cast
  ring
theorem ofProd_short {p q : MvPolynomial (Fin nL) ℝ} {a b : ℝ} (hp : lpLenLE L p a) (hq : lpLenLE L q b)
    (hab : a + b ≤ 1) : (ofProd p q).Short L := by
  intro i j
  have hi := ((p.support ×ˢ q.support).equivFin.symm i).2
  have hj := ((p.support ×ˢ q.support).equivFin.symm j).2
  rw [Finset.mem_product] at hi hj
  exact (add_le_add (hp _ hi.1) (hq _ hj.2)).trans hab
theorem ofProd_meanSq_one (hL : ∀ i, (L i).Regular) (p q : MvPolynomial (Fin nL) ℝ) :
    (ofProd p q).meanSq L 1 = pairing (lpKern L (p * q)) (lpKern L (p * q)) := by
  set K : (Fin nL →₀ ℕ) → Kern := fun m => (monoWord L m).kern with hK
  have hreg : ∀ m, (K m).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  have hkm : ∀ m m', (monoWord L (m + m')).kern = K m * K m' := fun m m' => by
    simp only [hK, monoWord_add, Word.kern_add]
  have hl : (ofProd p q).meanSq L 1 = ∑ m ∈ p.support, ∑ n ∈ q.support, ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n') (K m' * K n) := by
    unfold meanSq ofProd
    simp only [Kern.dilate_one, hkm]
    rw [sum_equivFin (p.support ×ˢ q.support) (fun x => ∑ j : Fin (p.support ×ˢ q.support).card,
      p.coeff x.1 * q.coeff x.2 *
        (p.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.1 *
          q.coeff ((p.support ×ˢ q.support).equivFin.symm j).1.2) *
        pairing (K x.1 * K ((p.support ×ˢ q.support).equivFin.symm j).1.2)
          (K ((p.support ×ˢ q.support).equivFin.symm j).1.1 * K x.2)), Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [sum_equivFin (p.support ×ˢ q.support) (fun y => p.coeff m * q.coeff n *
      (p.coeff y.1 * q.coeff y.2) * pairing (K m * K y.2) (K y.1 * K n)),
      Finset.sum_product]
  have hkern : lpKern L (p * q) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      (p.coeff m * q.coeff n) • (K m * K n) := by
    rw [lpKern_mul, lpKern_eq_sum, lpKern_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [smul_mul_smul_comm]
  have hreg2 : ∀ m n (c : ℝ), (c • (K m * K n)).Regular := fun m n c => ((hreg m).mul (hreg n)).smul c
  have hsumreg : ∀ (S : Finset (Fin nL →₀ ℕ)) (S' : Finset (Fin nL →₀ ℕ)) (f : (Fin nL →₀ ℕ) → (Fin nL →₀ ℕ) → ℝ),
      (∑ m ∈ S, ∑ n ∈ S', f m n • (K m * K n)).Regular := fun S S' f =>
    Kern.Regular.sum _ _ fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _
  have hr : pairing (lpKern L (p * q)) (lpKern L (p * q)) = ∑ m ∈ p.support, ∑ n ∈ q.support,
      ∑ m' ∈ p.support, ∑ n' ∈ q.support,
      p.coeff m * q.coeff n * (p.coeff m' * q.coeff n') *
        pairing (K m * K n) (K m' * K n') := by
    rw [hkern, pairing_sum_left _ _ (fun m _ => Kern.Regular.sum _ _ fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pairing_sum_left _ _ (fun n _ => hreg2 m n _) (hsumreg _ _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun m' _ => Kern.Regular.sum _ _ fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [pairing_sum_right _ _ (hreg2 m n _) (fun n' _ => hreg2 m' n' _)]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [pairing_smul_left, pairing_smul_right]
    ring
  rw [hl, hr]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n'; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b _ => by
    ring
end SPoly
theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
section Blocks
variable {ν : ℕ} {nb : ℕ} {nl : Fin nb → ℕ}
def blockEmb (row : (b : Fin nb) → Fin (nl b) → Fin ν) (b : Fin nb) :
    Matrix (Fin (nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  fun p P => if P = (row b p, finSigmaFinEquiv ⟨b, p⟩) then 1 else 0
def blockMat (row : (b : Fin nb) → Fin (nl b) → Fin ν) (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ) :
    Matrix (Fin ν × Fin (∑ b, nl b)) (Fin ν × Fin (∑ b, nl b)) ℝ :=
  ∑ b, (blockEmb row b)ᵀ * Hb b * blockEmb row b
theorem blockMat_posSemidef (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    {Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ} (hH : ∀ b, (Hb b).PosSemidef) :
    (blockMat row Hb).PosSemidef := by
  unfold blockMat
  refine Matrix.posSemidef_sum _ fun b _ => ?_
  have := (hH b).conjTranspose_mul_mul_same (blockEmb row b)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
theorem blockMat_sum (row : (b : Fin nb) → Fin (nl b) → Fin ν)
    (Hb : (b : Fin nb) → Matrix (Fin (nl b)) (Fin (nl b)) ℝ)
    (f : Fin ν × Fin (∑ b, nl b) → Fin ν × Fin (∑ b, nl b) → ℝ) :
    ∑ P, ∑ Q, blockMat row Hb P Q * f P Q =
      ∑ b, ∑ p, ∑ q, Hb b p q * f (row b p, finSigmaFinEquiv ⟨b, p⟩) (row b q, finSigmaFinEquiv ⟨b, q⟩) := by
  have hentry : ∀ b P Q, ((blockEmb row b)ᵀ * Hb b * blockEmb row b) P Q =
      ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q := by
    intro b P Q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold blockMat
  simp only [Matrix.sum_apply, hentry, Finset.sum_mul]
  calc ∑ P, ∑ Q, ∑ b, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q =
      ∑ b, ∑ P, ∑ Q, ∑ p, ∑ q, blockEmb row b p P * Hb b p q * blockEmb row b q Q * f P Q := by
        conv_lhs => arg 2; ext P; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sum4_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp only [blockEmb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (row b p, finSigmaFinEquiv ⟨b, p⟩)]
        · rw [Finset.sum_eq_single (row b q, finSigmaFinEquiv ⟨b, q⟩)]
          · simp
          · intro Q _ hQ; simp [hQ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro P _ hP
          refine Finset.sum_eq_zero fun Q _ => ?_
          simp [hP]
        · intro h; exact absurd (Finset.mem_univ _) h
end Blocks
end Distinct67
end
end Src_Distinct67_WPE_Reduce
section Src_Distinct67_Programme
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67
abbrev FPoly (nF : ℕ) := MvPolynomial (Fin nF ⊕ Fin nF) ℚ
abbrev Key (nF : ℕ) := Fin nF →₀ ℕ
namespace FPoly
variable {nF : ℕ}
def conj (p : FPoly nF) : FPoly nF := MvPolynomial.rename Sum.swap p
def re (p : FPoly nF) : FPoly nF := (1 / 2 : ℚ) • (p + conj p)
def holo (q : MvPolynomial (Fin nF) ℚ) : FPoly nF := MvPolynomial.rename Sum.inl q
def pairOf (m : (Fin nF ⊕ Fin nF) →₀ ℕ) : Sym2 (Key nF) :=
  s((Finsupp.sumFinsuppEquivProdFinsupp m).1, (Finsupp.sumFinsuppEquivProdFinsupp m).2)
def expand (ι : Sym2 (Key nF) → ℝ) (p : FPoly nF) : ℝ :=
  ∑ m ∈ p.support, ((p.coeff m : ℚ) : ℝ) * ι (pairOf m)
end FPoly
structure Programme where
  nL : ℕ
  L : Fin nL → Letter
  nF : ℕ
  factor : Fin nF → MvPolynomial (Fin nL) ℚ
  flen : Fin nF → ℚ
  ν : ℕ
  W : Fin ν → Window
  cval : Fin ν → ℚ
  Qexp : Fin ν → Fin ν → MvPolynomial (Fin nF) ℚ
  N : ℕ
  key : Fin N → Key nF
  K : ℕ
  taper : Fin K → Polynomial ℚ
  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → FPoly nF
  nlb : Fin 3 → ℕ
  nl : (c : Fin 3) → Fin (nlb c) → ℕ
  locRow : (c : Fin 3) → (b : Fin (nlb c)) → Fin (nl c b) → Fin ν × FPoly nF
namespace Programme
variable (fp : Programme)
def factorPoly (i : Fin fp.nF) : MvPolynomial (Fin fp.nL) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) (fp.factor i)
def factorVal (ψ T : ℝ) (s : ℂ) (i : Fin fp.nF) : ℂ := lpEval fp.L ψ T s (fp.factorPoly i)
def fEval (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : ℂ :=
  MvPolynomial.aeval (Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))) p
def keyKern (G : Key fp.nF) : Kern := G.prod fun i k => lpKern fp.L (fp.factorPoly i) ^ k
def keyPoly (G : Key fp.nF) : MvPolynomial (Fin fp.nL) ℝ := G.prod fun i k => fp.factorPoly i ^ k
theorem keyKern_eq (G : Key fp.nF) : fp.keyKern G = lpKern fp.L (fp.keyPoly G) := by
  unfold keyKern keyPoly lpKern
  rw [map_finsuppProd]
  simp only [map_pow]
def keyLen (G : Key fp.nF) : ℝ := ∑ i, (G i : ℝ) * (fp.flen i : ℝ)
def msq (G : Key fp.nF) : ℝ := pairing (fp.keyKern G) (fp.keyKern G)
def Oval (a b : Fin fp.N) : ℝ := pairing (fp.keyKern (fp.key a)) (fp.keyKern (fp.key b))
def taperR (i : Fin fp.K) : Polynomial ℝ := (fp.taper i).map (algebraMap ℚ ℝ)
def Lmat : Matrix (Fin fp.K) (Fin fp.N) ℝ :=
  Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (fp.keyKern (fp.key a))
def Dmat : Matrix (Fin fp.K) (Fin fp.K) ℝ := Matrix.of fun i l => Dgram (fp.taperR i) (fp.taperR l) (1 / 2)
def Mtap : Matrix (Fin fp.N) (Fin fp.N) ℝ := fp.Lmatᵀ * fp.Dmat⁻¹ * fp.Lmat
def uEntry (c : Fin 3) (i l : Fin (fp.nu c)) : FPoly fp.nF := FPoly.re (fp.u c i * FPoly.conj (fp.u c l))
def locEntry (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) : FPoly fp.nF :=
  FPoly.re ((-FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1) -
      FPoly.conj (FPoly.holo (fp.Qexp (fp.locRow c b q).1 (fp.locRow c b p).1)) -
      MvPolynomial.C ((classMu c : ℚ) * fp.cval (fp.locRow c b p).1 * fp.cval (fp.locRow c b q).1)) *
    (fp.locRow c b p).2 * FPoly.conj (fp.locRow c b q).2)
def objective (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ := ∑ c, classA c * ι c (s((0 : Key fp.nF), 0))
def blockSum (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ :=
  (∑ a, ∑ b, Z0 a b * (ι 0 (s(fp.key a, fp.key b)) - fp.Mtap a b)) +
    (∑ c, ∑ i, ∑ l, Zu c i l * FPoly.expand (ι c) (fp.uEntry c i l)) +
    ∑ c, ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (ι c) (fp.locEntry c b p q)
def SideOK (G : Key fp.nF) (n : ℝ) : Prop :=
  0 ≤ n ∧ fp.keyLen G ≤ 1 ∧
    (fp.msq G ≤ n ∨ ∃ F F' : Key fp.nF, G = F + F' ∧ fp.keyLen F ≤ 1 / 2 ∧ fp.keyLen F' ≤ 1 / 2 ∧
      fp.msq (F + F) * fp.msq (F' + F') ≤ n ^ 2)
def BoundOK (t : Sym2 (Key fp.nF)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ (A C G₁ G₂ : Key fp.nF) (n₁ n₂ : ℝ),
    t = s(A, C) ∧ A + C = G₁ + G₂ ∧ fp.SideOK G₁ n₁ ∧ fp.SideOK G₂ n₂ ∧ n₁ * n₂ ≤ B ^ 2
structure WellFormed : Prop where
  letters : ∀ i, (fp.L i).Regular
  flen_nonneg : ∀ i, 0 ≤ fp.flen i
  factorLen : ∀ i, lpLenLE fp.L (fp.factorPoly i) (fp.flen i)
  keyLen : ∀ a, fp.keyLen (fp.key a) ≤ 1
  locLen : ∀ c b p, ∃ q : MvPolynomial (Fin fp.nF) ℚ, (∀ m ∈ q.support, fp.keyLen m ≤ 1) ∧
    ((fp.locRow c b p).2 = FPoly.holo q ∨ (fp.locRow c b p).2 = FPoly.conj (FPoly.holo q))
  cval : ∀ j, ((fp.cval j : ℚ) : ℂ) = cvec fp.W j
  Qexp : ∀ c b p q, ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ s : ℂ,
    Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s =
      fp.fEval ψ T s (FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1))
  taper0 : ∀ i, (fp.taperR i).eval 0 = 0
  taperInd : LinearIndependent ℝ fp.taperR
def Verified (κ : ℝ) : Prop :=
  ∃ (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (β : ℝ) (s : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ),
    Z0.PosSemidef ∧ (∀ c, (Zu c).PosSemidef) ∧ (∀ c b, (H c b).PosSemidef) ∧
    (∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then s a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t) ∧
    (∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) ∧
    κ ≤ β - ∑ c, (kap c).sum fun t k => |k| * B c t
end Programme
namespace Programme
variable (fp : Programme)
def keyVal (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) : ℂ := ∏ i, fp.factorVal ψ T s i ^ G i
theorem lpEval_keyPoly (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) :
    lpEval fp.L ψ T s (fp.keyPoly G) = fp.keyVal ψ T s G := by
  unfold keyPoly keyVal factorVal lpEval
  rw [map_finsuppProd]
  simp only [map_pow]
  exact Finsupp.prod_fintype _ _ fun i => pow_zero _
theorem keyVal_add (ψ T : ℝ) (s : ℂ) (G G' : Key fp.nF) :
    fp.keyVal ψ T s (G + G') = fp.keyVal ψ T s G * fp.keyVal ψ T s G' := by
  unfold keyVal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, pow_add]
theorem keyVal_zero (ψ T : ℝ) (s : ℂ) : fp.keyVal ψ T s 0 = 1 := by simp [keyVal]
theorem keyPoly_add (G G' : Key fp.nF) : fp.keyPoly (G + G') = fp.keyPoly G * fp.keyPoly G' := by
  unfold keyPoly
  exact Finsupp.prod_add_index' (fun i => pow_zero _) fun i a b => pow_add _ a b
def pairVal (ψ T : ℝ) (s : ℂ) : Sym2 (Key fp.nF) → ℝ :=
  Sym2.lift ⟨fun A C => (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re, fun A C => by
    dsimp only; rw [re_mul_star, re_mul_star]; ring⟩
theorem pairVal_mk (ψ T : ℝ) (s : ℂ) (A C : Key fp.nF) :
    fp.pairVal ψ T s s(A, C) = (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re := rfl
theorem pairVal_zero (ψ T : ℝ) (s : ℂ) : fp.pairVal ψ T s s((0 : Key fp.nF), 0) = 1 := by
  simp [pairVal_mk, keyVal_zero]
def fvars (ψ T : ℝ) (s : ℂ) : Fin fp.nF ⊕ Fin fp.nF → ℂ :=
  Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))
theorem fEval_eq (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s p = MvPolynomial.aeval (fp.fvars ψ T s) p := rfl
theorem aeval_star_comp {σ : Type*} (F : σ → ℂ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun x => star (F x)) p = star (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    rw [eq_ratCast, Complex.star_def, map_ratCast]
  | add p q hp hq => simp only [map_add, hp, hq, star_add]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, star_mul']
theorem fEval_conj (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.conj p) = star (fp.fEval ψ T s p) := by
  rw [fEval_eq, fEval_eq, FPoly.conj, MvPolynomial.aeval_rename, ← aeval_star_comp]
  have : fp.fvars ψ T s ∘ Sum.swap = fun x => star (fp.fvars ψ T s x) := by
    funext x; cases x <;> simp [fvars]
  rw [this]
theorem fEval_holo (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    fp.fEval ψ T s (FPoly.holo q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  rw [fEval_eq, FPoly.holo, MvPolynomial.aeval_rename]
  rfl
theorem fEval_re (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.re p) = ((fp.fEval ψ T s p).re : ℂ) := by
  rw [FPoly.re, fEval_eq, map_smul, map_add, ← fEval_eq, ← fEval_eq, fEval_conj]
  rw [Rat.smul_def, Complex.star_def, Complex.add_conj]
  push_cast
  ring
theorem expand_pairVal (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    FPoly.expand (fp.pairVal ψ T s) p = (fp.fEval ψ T s p).re := by
  conv_rhs => rw [fEval_eq, p.as_sum, map_sum, Complex.re_sum]
  unfold FPoly.expand
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun x => pow_zero _, Fintype.prod_sum_type]
  rw [FPoly.pairOf, pairVal_mk]
  have h1 : fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).1 =
      ∏ i, fp.fvars ψ T s (Sum.inl i) ^ m (Sum.inl i) := by
    unfold keyVal; rfl
  have h2 : star (fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).2) =
      ∏ i, fp.fvars ψ T s (Sum.inr i) ^ m (Sum.inr i) := by
    unfold keyVal
    rw [star_prod]
    simp only [star_pow]
    rfl
  rw [h1, h2, eq_ratCast, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
theorem keyLen_add (G G' : Key fp.nF) : fp.keyLen (G + G') = fp.keyLen G + fp.keyLen G' := by
  simp [keyLen, add_mul, Finset.sum_add_distrib]
theorem keyPoly_len (hfp : fp.WellFormed) (G : Key fp.nF) : lpLenLE fp.L (fp.keyPoly G) (fp.keyLen G) := by
  classical
  have h := lpLenLE.finsuppProd fp.L G (a := fun i => (fp.flen i : ℝ))
    (fun i => by exact_mod_cast hfp.flen_nonneg i) hfp.factorLen
  have he : (G.sum fun i k => (k : ℝ) * (fp.flen i : ℝ)) = fp.keyLen G := by
    unfold keyLen
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  rw [he] at h
  exact h
def qPoly (q : MvPolynomial (Fin fp.nF) ℚ) : MvPolynomial (Fin fp.nL) ℝ :=
  MvPolynomial.aeval fp.factorPoly q
theorem lpEval_qPoly (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    lpEval fp.L ψ T s (fp.qPoly q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  have := MvPolynomial.comp_aeval (R := ℚ) (f := fp.factorPoly)
    ((MvPolynomial.aeval (fun i => (fp.L i).eval ψ T s)).restrictScalars ℚ)
  exact DFunLike.congr_fun this q
theorem qPoly_len (hfp : fp.WellFormed) (q : MvPolynomial (Fin fp.nF) ℚ)
    (hq : ∀ m ∈ q.support, fp.keyLen m ≤ 1) : lpLenLE fp.L (fp.qPoly q) 1 := by
  unfold qPoly
  conv => arg 2; rw [q.as_sum]
  rw [map_sum]
  refine lpLenLE.sum' fp.L _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.C_mul']
  refine lpLenLE.smul fp.L _ ?_
  have := fp.keyPoly_len hfp m
  exact this.mono fp.L (hq m hm)
end Programme
theorem fourth_moment (I : Inputs) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (p q : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p (1 / 2)) (hq : lpLenLE L q (1 / 2)) :
    pairing (lpKern L (p * q)) (lpKern L (p * q)) ≤
      Real.sqrt (pairing (lpKern L (p * p)) (lpKern L (p * p)) *
        pairing (lpKern L (q * q)) (lpKern L (q * q))) :=
  fourth_moment' L I hL p q hp hq
namespace Programme
variable (fp : Programme)
theorem msq_nonneg (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} (hG : fp.keyLen G ≤ 1) :
    0 ≤ fp.msq G := by
  unfold msq
  rw [keyKern_eq]
  exact pairing_self_nonneg fp.L I hfp.letters _ ((fp.keyPoly_len hfp G).mono fp.L hG)
theorem SideOK.msq_le (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} {n : ℝ} (h : fp.SideOK G n) :
    0 ≤ fp.msq G ∧ fp.msq G ≤ n := by
  obtain ⟨hn, hlen, h | ⟨F, F', rfl, hF, hF', hle⟩⟩ := h
  · exact ⟨fp.msq_nonneg I hfp hlen, h⟩
  · refine ⟨fp.msq_nonneg I hfp hlen, ?_⟩
    have h4 := fourth_moment I fp.L hfp.letters (fp.keyPoly F) (fp.keyPoly F')
      ((fp.keyPoly_len hfp F).mono fp.L hF) ((fp.keyPoly_len hfp F').mono fp.L hF')
    have e1 : fp.msq (F + F') = pairing (lpKern fp.L (fp.keyPoly F * fp.keyPoly F'))
        (lpKern fp.L (fp.keyPoly F * fp.keyPoly F')) := by
      unfold msq; rw [keyKern_eq, keyPoly_add]
    have e2 : ∀ G : Key fp.nF, fp.msq (G + G) = pairing (lpKern fp.L (fp.keyPoly G * fp.keyPoly G))
        (lpKern fp.L (fp.keyPoly G * fp.keyPoly G)) := by
      intro G; unfold msq; rw [keyKern_eq, keyPoly_add]
    rw [e1]
    refine h4.trans ?_
    rw [← e2, ← e2]
    calc Real.sqrt (fp.msq (F + F) * fp.msq (F' + F')) ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt hle
      _ = n := Real.sqrt_sq hn
theorem exists_split {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ q : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF, ∃ n₁ n₂ : ℝ,
      t = s(q.1 + q.2.2.1, q.2.1 + q.2.2.2) ∧ fp.SideOK (q.1 + q.2.1) n₁ ∧
        fp.SideOK (q.2.2.1 + q.2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  obtain ⟨-, A, C, G₁, G₂, n₁, n₂, ht, hsum, h1, h2, hn⟩ := h
  have hi : ∀ i, A i + C i = G₁ i + G₂ i := fun i => by
    have := congrArg (fun f : Key fp.nF => f i) hsum
    simpa using this
  refine ⟨(A ⊓ G₁, G₁ - A ⊓ G₁, A - A ⊓ G₁, C - (G₁ - A ⊓ G₁)), n₁, n₂, ?_, ?_, ?_, hn⟩
  · rw [ht]
    congr 1
    · ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    · ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
  · have e : A ⊓ G₁ + (G₁ - A ⊓ G₁) = G₁ := by
      ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    simpa only [e] using h1
  · have e : A - A ⊓ G₁ + (C - (G₁ - A ⊓ G₁)) = G₂ := by
      ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
    simpa only [e] using h2
open Classical in
def splitOf (t : Sym2 (Key fp.nF)) (b : ℝ) : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF :=
  if h : fp.BoundOK t b then Classical.choose (fp.exists_split h) else (0, 0, 0, 0)
theorem splitOf_spec {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ n₁ n₂ : ℝ, t = s((fp.splitOf t b).1 + (fp.splitOf t b).2.2.1, (fp.splitOf t b).2.1 + (fp.splitOf t b).2.2.2) ∧
      fp.SideOK ((fp.splitOf t b).1 + (fp.splitOf t b).2.1) n₁ ∧
        fp.SideOK ((fp.splitOf t b).2.2.1 + (fp.splitOf t b).2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  have hs : fp.splitOf t b = Classical.choose (fp.exists_split h) := by
    unfold splitOf; rw [dif_pos h]
  rw [hs]
  exact Classical.choose_spec (fp.exists_split h)
open Classical in
def locOf (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) : Bool × MvPolynomial (Fin fp.nF) ℚ :=
  if h : ∃ q : MvPolynomial (Fin fp.nF) ℚ, (∀ m ∈ q.support, fp.keyLen m ≤ 1) ∧
      ((fp.locRow c b p).2 = FPoly.holo q ∨ (fp.locRow c b p).2 = FPoly.conj (FPoly.holo q)) then
    (decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)), Classical.choose h)
  else (false, 0)
theorem locOf_spec (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) :
    (∀ m ∈ (fp.locOf c b p).2.support, fp.keyLen m ≤ 1) ∧
      (fp.locRow c b p).2 = if (fp.locOf c b p).1 then FPoly.conj (FPoly.holo (fp.locOf c b p).2)
        else FPoly.holo (fp.locOf c b p).2 := by
  classical
  have h := hfp.locLen c b p
  have hs : fp.locOf c b p = (decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)),
      Classical.choose h) := by
    unfold locOf; rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  rw [hs]
  refine ⟨h1, ?_⟩
  dsimp only
  by_cases he : (fp.locRow c b p).2 = FPoly.holo (Classical.choose h)
  · have hd : decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)) = false :=
      decide_eq_false (not_not.mpr he)
    rw [hd, if_neg Bool.false_ne_true]
    exact he
  · have hd : decide ((fp.locRow c b p).2 ≠ FPoly.holo (Classical.choose h)) = true := decide_eq_true he
    rw [hd, if_pos rfl]
    exact h2.resolve_left he
def SF : Finset ((_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) :=
  (Finset.univ.filter fun ab : Fin fp.N × Fin fp.N => ab.1 ≤ ab.2).sigma fun ab =>
    (fp.keyPoly (fp.key ab.1)).support ×ˢ (fp.keyPoly (fp.key ab.2)).support
def SFcoef (sc : Fin fp.N → Fin fp.N → ℝ)
    (x : (_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) : ℝ :=
  -(sc x.1.1 x.1.2) * (fp.keyPoly (fp.key x.1.1)).coeff x.2.1 *
    (fp.keyPoly (fp.key x.1.2)).coeff x.2.2
def sFfun (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) : Fin (fp.SF.card + 1) → ℝ :=
  Fin.cons cF fun k => fp.SFcoef sc (fp.SF.equivFin.symm k).1
def MFfun : Fin (fp.SF.card + 1) → (Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ) :=
  Fin.cons ((0 : Fin fp.nL →₀ ℕ), (0 : Fin fp.nL →₀ ℕ)) fun k => (fp.SF.equivFin.symm k).1.2
def xLoc (c : Fin 3) (i : Fin (∑ b, fp.nl c b)) : Loc fp.nL :=
  ⟨(fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).1,
    fp.qPoly (fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).2⟩
def tOf (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (c : Fin 3) (k : Fin (kap c).support.card) :
    Sym2 (Key fp.nF) := ((kap c).support.equivFin.symm k).1
def Uof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1)
def Vof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1)
def toDual (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) : DualData where
  nL := fp.nL
  L := fp.L
  ν := fp.ν
  W := fp.W
  K := fp.K
  taper := fp.taperR
  N := fp.N
  v a := fp.keyPoly (fp.key a)
  Z0 := Z0
  nu := fp.nu
  u c i := fun ψ T s => fp.fEval ψ T s (fp.u c i)
  Zu := Zu
  nx c := ∑ b, fp.nl c b
  x := fp.xLoc
  H c := blockMat (fun b p => (fp.locRow c b p).1) (H c)
  nF := fp.SF.card + 1
  sF := fp.sFfun cF sc
  MF := fp.MFfun
  nR c := (kap c).support.card
  e c k := -(kap c (fp.tOf kap c k))
  U := fp.Uof kap B
  V := fp.Vof kap B
end Programme
namespace Programme
variable (fp : Programme)
theorem FPoly_expand_zero (p : FPoly fp.nF) : FPoly.expand (fun _ => (0 : ℝ)) p = 0 := by
  simp [FPoly.expand]
theorem fEval_mul (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p * q) = fp.fEval ψ T s p * fp.fEval ψ T s q := by
  simp only [fEval_eq, map_mul]
theorem fEval_sub (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p - q) = fp.fEval ψ T s p - fp.fEval ψ T s q := by
  simp only [fEval_eq, map_sub]
theorem fEval_neg (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : fp.fEval ψ T s (-p) = -fp.fEval ψ T s p := by
  simp only [fEval_eq, map_neg]
theorem fEval_C (ψ T : ℝ) (s : ℂ) (r : ℚ) : fp.fEval ψ T s (MvPolynomial.C r) = (r : ℂ) := by
  rw [fEval_eq, MvPolynomial.aeval_C, eq_ratCast]
theorem xLoc_eval (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b))
    (ψ T : ℝ) (s : ℂ) :
    (fp.xLoc c (finSigmaFinEquiv ⟨b, p⟩)).eval fp.L ψ T s = fp.fEval ψ T s (fp.locRow c b p).2 := by
  unfold xLoc
  rw [Equiv.symm_apply_apply]
  have hs := (fp.locOf_spec hfp c b p).2
  rw [hs]
  unfold Loc.eval
  dsimp only
  rcases Bool.eq_false_or_eq_true (fp.locOf c b p).1 with h | h
  · rw [if_pos h, if_pos h, fEval_conj, fEval_holo, lpEval_qPoly]
  · rw [if_neg (by simp [h]), if_neg (by simp [h]), fEval_holo, lpEval_qPoly]
section Dual
variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)
theorem toDual_wellFormed (hfp : fp.WellFormed) (hZ0 : Z0.PosSemidef) (hZu : ∀ c, (Zu c).PosSemidef)
    (hH : ∀ c b, (H c b).PosSemidef) (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).WellFormed where
  letters := hfp.letters
  taper0 := hfp.taper0
  taperInd := hfp.taperInd
  vlen a := (fp.keyPoly_len hfp _).mono fp.L (hfp.keyLen a)
  Flen i := by
    show monoLen fp.L (fp.MFfun i).1 ≤ 1 ∧ monoLen fp.L (fp.MFfun i).2 ≤ 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [MFfun, monoLen_zero]
    · simp only [MFfun, Fin.cons_succ]
      have hx := (fp.SF.equivFin.symm k).2
      simp only [SF, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨((fp.keyPoly_len hfp _) _ hx.2.1).trans (hfp.keyLen _),
        ((fp.keyPoly_len hfp _) _ hx.2.2).trans (hfp.keyLen _)⟩
  Ushort c k := by
    show (fp.Uof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, h1, -, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add]
    exact h1.2.1
  Vshort c k := by
    show (fp.Vof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, -, h2, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add, add_comm]
    exact h2.2.1
  xlen c i := fp.qPoly_len hfp _ (fp.locOf_spec hfp _ _ _).1
  Z0psd := hZ0
  Zupsd := hZu
  Hpsd c := blockMat_posSemidef _ (hH c)
theorem toDual_S0 (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).S0 ψ T s = ∑ a, ∑ b, Z0 a b * fp.pairVal ψ T s s(fp.key a, fp.key b) := by
  show ∑ a : Fin fp.N, ∑ b : Fin fp.N, Z0 a b *
    (star (lpEval fp.L ψ T s (fp.keyPoly (fp.key a))) * lpEval fp.L ψ T s (fp.keyPoly (fp.key b))).re = _
  simp only [lpEval_keyPoly, pairVal_mk, re_star_mul_comm]
theorem uEntry_expand (ψ T : ℝ) (s : ℂ) (c : Fin 3) (i l : Fin (fp.nu c)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l) =
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re := by
  rw [expand_pairVal, uEntry, fEval_re, Complex.ofReal_re, fEval_mul, fEval_conj, re_star_mul_comm]
theorem locEntry_expand (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) =
      ((-Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s -
          star (Qwin fp.W ψ T (fp.locRow c b q).1 (fp.locRow c b p).1 s) -
          (classMu c : ℂ) * (cvec fp.W (fp.locRow c b p).1 * star (cvec fp.W (fp.locRow c b q).1))) *
        fp.fEval ψ T s (fp.locRow c b p).2 * star (fp.fEval ψ T s (fp.locRow c b q).2)).re := by
  rw [expand_pairVal, locEntry, fEval_re, Complex.ofReal_re]
  rw [fEval_mul, fEval_mul, fEval_sub, fEval_sub, fEval_neg, fEval_conj, fEval_conj, fEval_C,
    ← hfp.Qexp c b p q ψ hψ hψ1 T hT s, ← hfp.Qexp c b q p ψ hψ hψ1 T hT s, ← hfp.cval, ← hfp.cval]
  have hst : star ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) = ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) := by
    rw [Complex.star_def, map_ratCast]
  rw [hst]
  push_cast
  ring_nf
theorem toDual_Sc (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Sc c ψ T s =
      (∑ i, ∑ l, Zu c i l * FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) := by
  show (∑ i : Fin (fp.nu c), ∑ l : Fin (fp.nu c), Zu c i l *
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re) +
    (∑ P : Fin fp.ν × Fin (∑ b, fp.nl c b), ∑ Q : Fin fp.ν × Fin (∑ b, fp.nl c b),
      blockMat (fun b p => (fp.locRow c b p).1) (H c) P Q *
        ((-Qwin fp.W ψ T P.1 Q.1 s - star (Qwin fp.W ψ T Q.1 P.1 s) -
            (classMu c : ℂ) * (cvec fp.W P.1 * star (cvec fp.W Q.1))) *
          (fp.xLoc c P.2).eval fp.L ψ T s * star ((fp.xLoc c Q.2).eval fp.L ψ T s)).re) = _
  congr 1
  · simp only [uEntry_expand]
  · rw [blockMat_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [fp.locEntry_expand hfp hψ hψ1 hT, fp.xLoc_eval hfp, fp.xLoc_eval hfp]
theorem toDual_Fval (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).Fval ψ T s =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.pairVal ψ T s s(fp.key a, fp.key b) else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    (SPoly.wordEval fp.L ψ T s (fp.MFfun i).1 * star (SPoly.wordEval fp.L ψ T s (fp.MFfun i).2)).re = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, SPoly.wordEval, monoWord_zero, Word.eval_zero, star_one,
    mul_one, Complex.one_re]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    ((monoWord fp.L x.2.1).eval ψ T s * star ((monoWord fp.L x.2.2).eval ψ T s)).re)]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, pairVal_mk, ← lpEval_keyPoly, ← lpEval_keyPoly, re_lpEval_mul_star,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp
theorem toDual_sigma_one (hfp : fp.WellFormed) :
    (fp.toDual Z0 Zu H cF sc kap B).sigma 1 =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    pairing ((monoWord fp.L (fp.MFfun i).1).kern.dilate 1) ((monoWord fp.L (fp.MFfun i).2).kern.dilate 1) = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, monoWord_zero, Word.kern_zero, Kern.dilate_one,
    pairing_one_one, mul_one]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    pairing ((monoWord fp.L x.2.1).kern) ((monoWord fp.L x.2.2).kern))]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, Oval, keyKern_eq, keyKern_eq]
    have := pairing_lpKern_dilate fp.L hfp.letters one_pos (fp.keyPoly (fp.key a)) (fp.keyPoly (fp.key b))
    simp only [Kern.dilate_one] at this
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp
end Dual
end Programme
namespace Programme
variable (fp : Programme)
section Dual2
variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)
theorem toDual_Rval (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) (ψ T : ℝ) (s : ℂ) (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Rval c ψ T s = -((kap c).sum fun t k => k * fp.pairVal ψ T s t) := by
  show ∑ k : Fin (kap c).support.card, -(kap c (fp.tOf kap c k)) *
    ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re = _
  have hterm : ∀ k : Fin (kap c).support.card,
      ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s (fp.tOf kap c k) := by
    intro k
    obtain ⟨n₁, n₂, ht, -, -, -⟩ := fp.splitOf_spec (t := fp.tOf kap c k) (b := B c (fp.tOf kap c k))
      (hB c _ ((kap c).support.equivFin.symm k).2)
    have e : ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s s((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1,
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
      unfold Uof Vof
      rw [SPoly.ofProd_eval, SPoly.ofProd_eval]
      simp only [lpEval_keyPoly]
      rw [pairVal_mk, keyVal_add, keyVal_add]
      congr 1
      simp only [star_mul', star_star]
      ring
    rw [e, ← ht]
  simp only [hterm]
  rw [Finsupp.sum, ← Finset.sum_neg_distrib, ← sum_equivFin (kap c).support (fun t => -(kap c t * fp.pairVal ψ T s t))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tOf
  ring
theorem toDual_epsR_le (I : Inputs) (hfp : fp.WellFormed)
    (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).epsR 1 ≤ ∑ c, (kap c).sum fun t k => |k| * B c t := by
  show ∑ c, ∑ k : Fin (kap c).support.card, |-(kap c (fp.tOf kap c k))| *
    Real.sqrt ((fp.Uof kap B c k).meanSq fp.L 1 * (fp.Vof kap B c k).meanSq fp.L 1) ≤ _
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finsupp.sum, ← sum_equivFin (kap c).support (fun t => |kap c t| * B c t)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb := hB c _ ((kap c).support.equivFin.symm k).2
  obtain ⟨n₁, n₂, -, h1, h2, hn⟩ := fp.splitOf_spec hb
  rw [abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hU : (fp.Uof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1) := by
    unfold Uof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add]
  have hV : (fp.Vof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
    unfold Vof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add, mul_comm]
  unfold tOf at hU hV
  rw [hU, hV]
  obtain ⟨g1, g1'⟩ := h1.msq_le fp I hfp
  obtain ⟨g2, g2'⟩ := h2.msq_le fp I hfp
  have hB0 : 0 ≤ B c ((kap c).support.equivFin.symm k).1 := hb.1
  calc Real.sqrt (_ * _) ≤ Real.sqrt (n₁ * n₂) :=
        Real.sqrt_le_sqrt (mul_le_mul g1' g2' g2 (g1.trans g1'))
    _ ≤ Real.sqrt (B c ((kap c).support.equivFin.symm k).1 ^ 2) := Real.sqrt_le_sqrt hn
    _ = _ := Real.sqrt_sq hB0
theorem toDual_trace (hZ0 : Z0.PosSemidef) :
    Matrix.trace ((fp.toDual Z0 Zu H cF sc kap B).Z0 * (((fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)ᵀ *
      ((fp.toDual Z0 Zu H cF sc kap B).DMat (1 / 2))⁻¹ * (fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)) =
      ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
  have hL : (Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (lpKern fp.L (fp.keyPoly (fp.key a)))) =
      fp.Lmat := by
    ext i a; simp [Lmat, keyKern_eq]
  show Matrix.trace (Z0 * ((Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1
    (lpKern fp.L (fp.keyPoly (fp.key a))))ᵀ * fp.Dmat⁻¹ *
      Matrix.of fun i a => Delta (fp.taperR i) (1 / 2) 1 (lpKern fp.L (fp.keyPoly (fp.key a))))) = _
  rw [hL]
  have hsym : ∀ a b, Z0 b a = Z0 a b := fun a b => by
    have := hZ0.isHermitian.apply a b
    simpa only [star_trivial] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  change ∑ a, ∑ b, Z0 a b * fp.Mtap b a = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym]
end Dual2
theorem verified_class {Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ}
    {Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ}
    {H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ}
    {β : ℝ} {sc : Fin fp.N → Fin fp.N → ℝ} {kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ}
    (hid : ∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then sc a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t)
    (val : Sym2 (Key fp.nF) → ℝ) (c : Fin 3) :
    classA c * val s((0 : Key fp.nF), 0) -
        ((if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
          (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
          ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q)) =
      β + (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        (∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0) + (kap c).sum fun t k => k * val t := by
  classical
  have h := hid fun c' t => if c' = c then val t else 0
  have hobj : fp.objective (fun c' t => if c' = c then val t else 0) = classA c * val s((0 : Key fp.nF), 0) := by
    unfold objective
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hblock : fp.blockSum Z0 Zu H (fun c' t => if c' = c then val t else 0) =
      (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
        (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
    unfold blockSum
    have h1 : ∑ a, ∑ b, Z0 a b * ((if (0 : Fin 3) = c then val s(fp.key a, fp.key b) else 0) - fp.Mtap a b) =
        (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) -
          ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
      by_cases hc : c = 0
      · subst hc
        simp only [if_true, mul_sub, Finset.sum_sub_distrib]
      · have : ¬ (0 : Fin 3) = c := fun h => hc h.symm
        simp only [this, hc, if_false, zero_sub, mul_neg, Finset.sum_neg_distrib]
    have h2 : ∑ c', ∑ i, ∑ l, Zu c' i l * FPoly.expand (fun t => if c' = c then val t else 0) (fp.uEntry c' i l) =
        ∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ c', ∑ b, ∑ p, ∑ q, H c' b p q *
        FPoly.expand (fun t => if c' = c then val t else 0) (fp.locEntry c' b p q) =
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, h3]
  have hsumc : ∀ a b, (∑ c' : Fin 3, (fun c' t => if c' = c then val t else 0) c' (s(fp.key a, fp.key b))) =
      val s(fp.key a, fp.key b) := by
    intro a b
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hkap : (∑ c', (kap c').sum fun t k => k * (fun c' t => if c' = c then val t else 0) c' t) =
      (kap c).sum fun t k => k * val t := by
    rw [Fintype.sum_eq_single c]
    · simp only [if_true]
    · intro c' hc'
      simp [hc', Finsupp.sum]
  rw [hobj, hblock, hkap] at h
  simp only [hsumc] at h
  rw [h]
  have hsplit : (∑ a, ∑ b, if a ≤ b then sc a b * (val s(fp.key a, fp.key b) - fp.Oval a b) else 0) =
      (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  ring
end Programme
theorem verification_lemma (I : Inputs) (fp : Programme) (hfp : fp.WellFormed) {κ : ℝ} (h : fp.Verified κ) :
    DistinctBound κ := by
  obtain ⟨Z0, Zu, H, β, sc, kap, B, hZ0, hZu, hH, hid, hB, hκ⟩ := h
  set cF : ℝ := (∑ a, ∑ b, Z0 a b * fp.Mtap a b) - β +
    ∑ a, ∑ b, (if a ≤ b then sc a b * fp.Oval a b else 0) with hcF
  set D := fp.toDual Z0 Zu H cF sc kap B with hDdef
  have hWF : D.WellFormed := fp.toDual_wellFormed Z0 Zu H cF sc kap B hfp hZ0 hZu hH hB
  have hId : D.Identities := by
    intro ψ hψ hψ1 T hT z
    have hc := fun c => fp.verified_class hid (fp.pairVal ψ T z) c
    have hS0 := fp.toDual_S0 Z0 Zu H cF sc kap B ψ T z
    have hSc := fun c => fp.toDual_Sc Z0 Zu H cF sc kap B hfp hψ hψ1 hT z c
    have hF := fp.toDual_Fval Z0 Zu H cF sc kap B ψ T z
    have hR := fun c => fp.toDual_Rval Z0 Zu H cF sc kap B hB ψ T z c
    have hv0 := fp.pairVal_zero ψ T z
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h10 : ((1 : Fin 3) = 0) = False := by
      have hne : ¬ ((1 : Fin 3) = 0) := by intro hh; have := congrArg Fin.val hh; simp at this
      exact propext ⟨hne, fun h => by simp at h⟩
    have h20 : ((2 : Fin 3) = 0) = False := by
      have hne : ¬ ((2 : Fin 3) = 0) := by intro hh; have := congrArg Fin.val hh; simp at this
      exact propext ⟨hne, fun h => by simp at h⟩
    simp only [hv0, mul_one, if_true, h10, h20, if_false] at h0 h1 h2
    simp only [classA] at h0 h1 h2
    rw [hS0, hSc 0, hSc 1, hSc 2, hF, hR 0, hR 1, hR 2]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hb : κ ≤ D.bound := by
    have htr := fp.toDual_trace Z0 Zu H cF sc kap B hZ0
    have hsig := fp.toDual_sigma_one Z0 Zu H cF sc kap B hfp
    have heps := fp.toDual_epsR_le Z0 Zu H cF sc kap B I hfp hB
    show κ ≤ D.bfun (1 / 2) 1
    unfold DualData.bfun
    rw [htr, hsig]
    simp only [inv_one, sub_self, zero_mul]
    linarith
  exact (cor63 I D hWF hId).mono hb
end Distinct67
end
end Src_Distinct67_Programme
section Src_Distinct67_WPF_Digits
open Finset
namespace Distinct67.WPF
def dg (B x k : ℕ) : ℕ := x / B ^ k % B
theorem sum_digits_lt {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (j : ℕ) (hc : ∀ i < j, c i < B) :
    ∑ i ∈ range j, c i * B ^ i < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 : c j + 1 ≤ B := hc j (by omega)
    have h3 : (c j + 1) * B ^ j ≤ B * B ^ j := Nat.mul_le_mul_right _ h2
    nlinarith [h3]
theorem dg_sum {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (L j : ℕ) (hj : j < L) (hc : ∀ i < L, c i < B) :
    dg B (∑ i ∈ range L, c i * B ^ i) j = c j := by
  unfold dg
  obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
  rw [sum_range_add, sum_range_succ']
  have hlow := sum_digits_lt hB c j (fun i hi => hc i (by omega))
  have e : ∑ x ∈ range m, c (j + (x + 1)) * B ^ (j + (x + 1)) + c (j + 0) * B ^ (j + 0) =
      B ^ j * (c j + B * ∑ x ∈ range m, c (j + (x + 1)) * B ^ x) := by
    rw [mul_add, mul_sum, mul_sum, add_comm]
    simp only [add_zero]
    congr 1
    · ring
    · refine sum_congr rfl fun x _ => ?_
      rw [pow_add, pow_succ]; ring
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j (by omega))]
theorem eq_sum_dg {B : ℕ} (hB : 0 < B) (n x : ℕ) (hx : x < B ^ n) :
    x = ∑ k ∈ range n, dg B x k * B ^ k := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx]
  | succ n ih =>
    rw [sum_range_succ']
    have hq : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at hx
    have h := ih (x / B) hq
    have e : ∀ k, dg B x (k + 1) = dg B (x / B) k := by
      intro k; unfold dg; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e, pow_succ]
    have : ∑ k ∈ range n, dg B (x / B) k * (B ^ k * B) = B * ∑ k ∈ range n, dg B (x / B) k * B ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this, ← h]
    simp only [dg, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x B
    linarith
theorem dg_eq_zero {B : ℕ} (hB : 0 < B) {n x : ℕ} (hx : x < B ^ n) {k : ℕ} (hk : n ≤ k) : dg B x k = 0 := by
  unfold dg
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hB hk)), Nat.zero_mod]
theorem mul_rev_eq (B n : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k)) =
      ∑ d ∈ range (2 * n), (∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d),
        a p.1 * b p.2) * B ^ d := by
  rw [sum_mul_sum, ← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + (n - 1 - p.2)) (t := range (2 * n))]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [← hp.2, pow_add]; ring
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_range]; omega
theorem kron_dot {B : ℕ} (hB : 0 < B) (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ)
    (hc : ∀ d < 2 * n, ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B) :
    dg B ((∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k))) (n - 1) =
      ∑ i ∈ range n, a i * b i := by
  rw [mul_rev_eq, dg_sum hB _ _ _ (by omega) hc, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_eq_single i]
  · rw [if_pos (by omega)]
  · intro k hk hki
    rw [mem_range] at hk
    rw [if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr hi) h
theorem conv_lt {B n M : ℕ} (a b : ℕ → ℕ) (ha : ∀ i < n, a i ≤ M) (hb : ∀ k < n, b k ≤ M) (h : n * (M * M) < B)
    (d : ℕ) : ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B := by
  refine lt_of_le_of_lt ?_ h
  have hcard : ((range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d)).card ≤ n := by
    calc _ ≤ (range n).card := by
          refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
          · rw [coe_filter] at hp
            exact (mem_product.mp hp.1).2
          · rw [coe_filter] at hp hq
            obtain ⟨hp1, hp2⟩ := hp
            obtain ⟨hq1, hq2⟩ := hq
            rw [mem_product, mem_range, mem_range] at hp1 hq1
            simp only at h
            ext <;> omega
      _ = n := card_range n
  calc _ ≤ ∑ _p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), M * M := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_filter, mem_product, mem_range, mem_range] at hp
        exact Nat.mul_le_mul (ha _ hp.1.1) (hb _ hp.1.2)
    _ ≤ n * (M * M) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
end Distinct67.WPF
end Src_Distinct67_WPF_Digits
section Src_Distinct67_WPF_SoundList
namespace Distinct67.WPF
def iv (x : Item) : ℤ := (x.2 : ℤ) - (OV : ℤ)
def lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) : R := (l.map fun x => ((iv x : ℤ) : R) * f x.1).sum
def mass (l : List Item) : ℕ := (l.map fun x => (iv x).natAbs).sum
section Basic
variable {R : Type*} [CommRing R] (f : ℕ → R)
@[simp] theorem lf_nil : lf f [] = 0 := rfl
@[simp] theorem lf_cons (x : Item) (l : List Item) : lf f (x :: l) = ((iv x : ℤ) : R) * f x.1 + lf f l := by
  simp [lf]
@[simp] theorem lf_append (l l' : List Item) : lf f (l ++ l') = lf f l + lf f l' := by
  simp [lf]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (x : Item) (l : List Item) : mass (x :: l) = (iv x).natAbs + mass l := by
  simp [mass]
@[simp] theorem mass_append (l l' : List Item) : mass (l ++ l') = mass l + mass l' := by
  simp [mass]
theorem natAbs_le_mass {x : Item} {l : List Item} (h : x ∈ l) : (iv x).natAbs ≤ mass l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega
end Basic
theorem merge_nil (ys : List Item) : merge [] ys = ys := rfl
theorem merge_cons_nil (x : Item) (xs : List Item) : merge (x :: xs) [] = x :: xs := rfl
theorem merge_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    merge (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) OV) :: merge xs ys) (x :: merge xs (y :: ys)))
      (y :: merge (x :: xs) ys) := rfl
theorem iv_comb (c a b : ℕ) (h : (iv (0, a)).natAbs + (iv (0, b)).natAbs ≤ OV) :
    iv (c, Nat.sub (Nat.add a b) OV) = iv (0, a) + iv (0, b) := by
  unfold iv at *
  dsimp only at *
  have e : Nat.sub (Nat.add a b) OV = a + b - OV := rfl
  rw [e]
  generalize OV = O at *
  omega
theorem merge_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (xs ys : List Item), mass xs + mass ys ≤ OV →
      lf f (merge xs ys) = lf f xs + lf f ys ∧ mass (merge xs ys) ≤ mass xs + mass ys
  | [], ys, _ => by simp [merge_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [merge_cons_nil]
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx := natAbs_le_mass (List.mem_cons_self (a := x) (l := xs))
      have hy := natAbs_le_mass (List.mem_cons_self (a := y) (l := ys))
      simp only [mass_cons] at h hx hy
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2⟩ := merge_lf f xs ys (by omega)
          have hc : iv (x.1, Nat.sub (Nat.add x.2 y.2) OV) = iv x + iv y := iv_comb x.1 x.2 y.2 (by
            unfold iv at *; dsimp only at *; omega)
          refine ⟨?_, ?_⟩
          · rw [lf_cons, hc, h1]; simp only [lf_cons, heq]; push_cast; ring
          · rw [mass_cons, hc, mass_cons, mass_cons]
            have := Int.natAbs_add_le (iv x) (iv y)
            omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2⟩ := merge_lf f xs (y :: ys) (by rw [mass_cons]; omega)
          refine ⟨?_, ?_⟩
          · simp only [lf_cons, h1]; ring
          · simp only [mass_cons] at h2 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2⟩ := ihy (by rw [mass_cons]; omega)
        refine ⟨?_, ?_⟩
        · simp only [lf_cons] at h1 ⊢; rw [h1]; ring
        · simp only [mass_cons] at h2 ⊢; omega
theorem merge_codes (P : ℕ → Prop) :
    ∀ (xs ys : List Item), (∀ x ∈ xs, P x.1) → (∀ y ∈ ys, P y.1) → ∀ z ∈ merge xs ys, P z.1
  | [], ys, _, hy => by simpa [merge_nil] using hy
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => simpa [merge_cons_nil] using hx
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx0 : P x.1 := hx x (List.mem_cons_self)
      have hy0 : P y.1 := hy y (List.mem_cons_self)
      have hxs : ∀ z ∈ xs, P z.1 := fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hys : ∀ z ∈ ys, P z.1 := fun z hz => hy z (List.mem_cons_of_mem _ hz)
      have ih1 := merge_codes P xs ys hxs hys
      have ih2 := merge_codes P xs (y :: ys) hxs hy
      have ih3 := ihy hys
      cases Nat.ble x.1 y.1 <;> cases Nat.beq x.1 y.1 <;>
        simp only [cond_true, cond_false, List.forall_mem_cons] <;>
        first
        | exact ⟨hy0, ih3⟩
        | exact ⟨hx0, ih2⟩
        | exact ⟨hx0, ih1⟩
def lfs {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) : R := (ls.map (lf f)).sum
def masss (ls : List (List Item)) : ℕ := (ls.map mass).sum
@[simp] theorem lfs_nil {R : Type*} [CommRing R] (f : ℕ → R) : lfs f [] = 0 := rfl
@[simp] theorem lfs_cons {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (ls : List (List Item)) :
    lfs f (l :: ls) = lf f l + lfs f ls := by simp [lfs]
@[simp] theorem masss_nil : masss [] = 0 := rfl
@[simp] theorem masss_cons (l : List Item) (ls : List (List Item)) : masss (l :: ls) = mass l + masss ls := by
  simp [masss]
noncomputable def mpAux (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => merge a l :: ih none) o) ls
theorem mergePairs_eq (ls : List (List Item)) : mergePairs ls = mpAux ls none := rfl
def optL (o : Option (List Item)) : List (List Item) := o.elim [] fun a => [a]
theorem mpAux_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masss (optL o) + masss ls ≤ OV →
      lfs f (mpAux ls o) = lfs f (optL o) + lfs f ls ∧ masss (mpAux ls o) ≤ masss (optL o) + masss ls
  | [], none, _ => by simp [mpAux, optL]
  | [], some a, _ => by simp [mpAux, optL]
  | l :: ls, none, h => by
    have := mpAux_lf f ls (some l) (by simpa [optL] using h)
    simpa [mpAux, optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masss_cons, masss_nil, add_zero] at h
    obtain ⟨h1, h2⟩ := merge_lf f a l (by omega)
    obtain ⟨h3, h4⟩ := mpAux_lf f ls none (by simp [optL]; omega)
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfs_cons, lfs_nil, masss_cons, masss_nil, zero_add, add_zero] at h3 h4 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; ring
    · omega
theorem mergePairs_lf {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) (h : masss ls ≤ OV) :
    lfs f (mergePairs ls) = lfs f ls ∧ masss (mergePairs ls) ≤ masss ls := by
  have := mpAux_lf f ls none (by simpa [optL] using h)
  simpa [mergePairs_eq, optL] using this
theorem sortR_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (k : ℕ) (ls : List (List Item)), masss ls ≤ OV →
      lfs f (sortR k ls) = lfs f ls ∧ masss (sortR k ls) ≤ masss ls
  | 0, ls, _ => ⟨rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2⟩ := mergePairs_lf f ls h
    obtain ⟨h3, h4⟩ := sortR_lf f k (mergePairs ls) (h2.trans h)
    exact ⟨(show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h3.trans h1,
      (show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h4.trans h2⟩
theorem singles_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lfs f (singles l) = lf f l ∧ masss (singles l) = mass l
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2⟩ := singles_lf f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfs_cons, masss_cons, h1, h2]
    simp
theorem flat_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ ls : List (List Item), lf f (flat ls) = lfs f ls ∧ mass (flat ls) = masss ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := flat_lf f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lf_append, mass_append, h1, h2]
    simp
theorem dropZero_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lf f (dropZero l) = lf f l ∧ mass (dropZero l) = mass l
  | [] => by simp [dropZero]
  | x :: l => by
    obtain ⟨h1, h2⟩ := dropZero_lf f l
    have e : dropZero (x :: l) = cond (Nat.beq x.2 OV) (dropZero l) (x :: dropZero l) := rfl
    rw [e]
    by_cases hx : x.2 = OV
    · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true, h1, h2]
      have : iv x = 0 := by unfold iv; rw [hx]; ring
      simp [this]
    · rw [show Nat.beq x.2 OV = false from by
        rcases h' : Nat.beq x.2 OV with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hx, cond_false]
      simp [h1, h2]
theorem msort_lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (h : mass l ≤ OV) :
    lf f (msort l) = lf f l ∧ mass (msort l) ≤ mass l := by
  obtain ⟨s1, s2⟩ := singles_lf f l
  obtain ⟨r1, r2⟩ := sortR_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2⟩ := flat_lf f (sortR 20 (singles l))
  obtain ⟨d1, d2⟩ := dropZero_lf f (flat (sortR 20 (singles l)))
  unfold msort
  refine ⟨?_, ?_⟩
  · rw [d1, f1, r1, s1]
  · rw [d2, f2]; omega
theorem mpAux_codes (P : ℕ → Prop) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), (∀ l ∈ optL o, ∀ x ∈ l, P x.1) →
      (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ mpAux ls o, ∀ x ∈ l, P x.1
  | [], none, _, _ => by simp [mpAux]
  | [], some a, ho, _ => by simpa [mpAux, optL] using ho
  | l :: ls, none, _, hl => by
    have := mpAux_codes P ls (some l) (by simpa [optL] using hl l List.mem_cons_self)
      (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    simpa [mpAux] using this
  | l :: ls, some a, ho, hl => by
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact merge_codes P a l (by simpa [optL] using ho) (hl l List.mem_cons_self)
    · exact mpAux_codes P ls none (by simp [optL]) (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) l' hl'
theorem sortR_codes (P : ℕ → Prop) :
    ∀ (k : ℕ) (ls : List (List Item)), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ sortR k ls, ∀ x ∈ l, P x.1
  | 0, _, h => h
  | k + 1, ls, h => sortR_codes P k (mergePairs ls) (mpAux_codes P ls none (by simp [optL]) h)
theorem singles_codes (P : ℕ → Prop) :
    ∀ l : List Item, (∀ x ∈ l, P x.1) → ∀ l' ∈ singles l, ∀ x ∈ l', P x.1
  | [], _ => by simp [singles]
  | x :: l, h => by
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · simpa using h x List.mem_cons_self
    · exact singles_codes P l (fun y hy => h y (List.mem_cons_of_mem _ hy)) l' hl'
theorem flat_codes (P : ℕ → Prop) :
    ∀ ls : List (List Item), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ x ∈ flat ls, P x.1
  | [], _ => by simp [flat]
  | l :: ls, h => by
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h l List.mem_cons_self x hx
    · exact flat_codes P ls (fun l' h' => h l' (List.mem_cons_of_mem _ h')) x hx
theorem dropZero_sub : ∀ l : List Item, ∀ x ∈ dropZero l, x ∈ l
  | [] => by simp [dropZero]
  | y :: l => by
    have e : dropZero (y :: l) = cond (Nat.beq y.2 OV) (dropZero l) (y :: dropZero l) := rfl
    rw [e]
    intro x hx
    cases h : Nat.beq y.2 OV
    · rw [h, cond_false] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropZero_sub l x hx)
    · rw [h, cond_true] at hx
      exact List.mem_cons_of_mem _ (dropZero_sub l x hx)
theorem msort_codes (P : ℕ → Prop) (l : List Item) (h : ∀ x ∈ l, P x.1) : ∀ x ∈ msort l, P x.1 := by
  intro x hx
  unfold msort at hx
  exact flat_codes P _ (sortR_codes P 20 _ (singles_codes P l h)) x (dropZero_sub _ x hx)
noncomputable def selB (c : Nat) (l : Bool) (b : Block) : Bool :=
  Nat.beq b.cls c && Kind.rec (motive := fun _ => Bool) (!l) l b.kind
noncomputable def selOuts (c : Nat) (l : Bool) : List Block → List (List Item) → List (List Item)
  | b :: bs, o :: os => if selB c l b then o :: selOuts c l bs os else selOuts c l bs os
  | _, _ => []
theorem classList_nil_left (c : Nat) (l : Bool) (outs : List (List Item)) : classList c l [] outs = [] := rfl
theorem classList_cons_nil (c : Nat) (l : Bool) (b : Block) (bs : List Block) :
    classList c l (b :: bs) [] = [] := rfl
theorem classList_cons_cons (c : Nat) (l : Bool) (b : Block) (bs : List Block) (o : List Item)
    (os : List (List Item)) :
    classList c l (b :: bs) (o :: os) = cond (selB c l b) (merge o (classList c l bs os)) (classList c l bs os) :=
  rfl
theorem classList_lf {R : Type*} [CommRing R] (f : ℕ → R) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), masss outs ≤ OV →
      lf f (classList c l bs outs) = lfs f (selOuts c l bs outs) ∧
        mass (classList c l bs outs) ≤ masss (selOuts c l bs outs)
  | [], outs, _ => by cases outs <;> simp [classList_nil_left, selOuts]
  | b :: bs, [], _ => by simp [classList_cons_nil, selOuts]
  | b :: bs, o :: os, h => by
    rw [masss_cons] at h
    obtain ⟨h1, h2⟩ := classList_lf f c l bs os (by omega)
    have hsel : masss (selOuts c l bs os) ≤ masss os := by
      clear h1 h2 h
      induction bs generalizing os with
      | nil => simp [selOuts]
      | cons b' bs ih =>
        cases os with
        | nil => simp [selOuts]
        | cons o' os =>
          simp only [selOuts]
          split_ifs
          · simp only [masss_cons]; have := ih os; omega
          · simp only [masss_cons]; have := ih os; omega
    rw [classList_cons_cons]
    simp only [selOuts]
    cases hb : selB c l b
    · simp only [cond_false, Bool.false_eq_true, if_false]
      exact ⟨h1, h2⟩
    · simp only [cond_true, if_true]
      obtain ⟨h3, h4⟩ := merge_lf f o (classList c l bs os) (by omega)
      refine ⟨?_, ?_⟩
      · rw [h3, h1, lfs_cons]
      · rw [masss_cons]; omega
theorem classList_codes (P : ℕ → Prop) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), (∀ o ∈ outs, ∀ x ∈ o, P x.1) →
      ∀ x ∈ classList c l bs outs, P x.1
  | [], outs, _ => by cases outs <;> simp [classList_nil_left]
  | b :: bs, [], _ => by simp [classList_cons_nil]
  | b :: bs, o :: os, h => by
    rw [classList_cons_cons]
    have ih := classList_codes P c l bs os (fun o' h' => h o' (List.mem_cons_of_mem _ h'))
    cases selB c l b
    · exact ih
    · exact merge_codes P o _ (h o List.mem_cons_self) ih
end Distinct67.WPF
end Src_Distinct67_WPF_SoundList
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
