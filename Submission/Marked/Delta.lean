/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.MM
import Submission.Marked.Plain
set_option maxHeartbeats 4000000
section Src_MarkedDelta

open MeasureTheory Filter Topology
open scoped BigOperators Real Pointwise
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.WPD Distinct67.WPD.DeltaAux Distinct67.BCont
theorem marked_const_limit (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (K : (Fin 0 → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (Distinct67.WPD.kernCoef 0 K T) z)).re)
      (((0 : ℕ).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin 0 → ℝ), K u * DdG P κ θ 0 u) := by
  refine marked_momentLimit_of_condN hRH w P κ hP hκ hθ hθ' (h := 1 / 2) (by norm_num) (by norm_num)
    0 |K 0| (fun T => Distinct67.WPD.kernCoef 0 K T) ?_ (marked_mm_mertens P κ hP hθ 0 K hK hKs)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact condN_const K (by norm_num) hT
theorem marked_mixed_limit (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (markedDetector P κ θ T z)).re) D_GG)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (markedDetector P κ θ T z * star (A.eval ψ T z)).re)
      (DeltaG P κ θ ψ A.kern) := by
  set R := WPB.wordDeg A
  have hreg := WPB.word_kern_dilate_regular ψ hψ A hA
  have hterm : ∀ r ∈ Finset.range (R + 1), MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (Distinct67.WPD.kernCoef r ((A.kern.dilate ψ).f r) T) z)).re)
      ((r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * DdG P κ θ r u) := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact marked_const_limit hRH w P κ hP hκ hθ hθ' _ (hreg.reg 0) (hreg.symm 0)
    · refine marked_xu_mixed hRH w P κ hP hκ hθ hθ' hψ hψ1 D_GG hGram r hr _ (hreg.reg r) (hreg.symm r)
        fun u hu => ?_
      have h1 := WPB.word_kern_lenLE ψ hψ A hA r u hu
      have h2 : ψ * A.len ≤ ψ := by nlinarith
      linarith
  have hk := sharp_hasKernel hψ hψ1.le A hA hlA
  have hlen : (sharpPoly ψ A).len < 1 := by
    show ψ * A.len < 1
    nlinarith
  have hsq := mean_value_b hRH w.toHeightWeight (sharpPoly ψ A) (sharpPoly ψ A) 0 0 R R hk hk
    Kern.regular_zero Kern.regular_zero hlen hlen
  rw [pairing_zero_left] at hsq
  have hsharp := cross_zero w.toHeightWeight hGram hsq
  have hsum := (MomentLimit.sum (Finset.range (R + 1)) hterm).add hsharp
  have hDelta : DeltaG P κ θ ψ A.kern = (∑ r ∈ Finset.range (R + 1),
      (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * DdG P κ θ r u) + 0 := by
    rw [add_zero]
    unfold DeltaG
    refine tsum_eq_sum fun r hr => ?_
    have hr' : R < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [WPB.word_kern_deg ψ A r hr']
  rw [hDelta]
  refine momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [eval_decomp hT hψ A hA z, star_add, star_sum, mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum]
  try rfl
theorem marked_mixed_limit_of_normSq (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight (fun T z => ‖markedDetector P κ θ T z‖ ^ 2) D_GG)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (markedDetector P κ θ T z * star (A.eval ψ T z)).re)
      (DeltaG P κ θ ψ A.kern) :=
  marked_mixed_limit hRH w P κ hP hκ hθ hθ' hψ hψ1 D_GG
    (momentLimit_re_mul_star_iff_normSq.mpr hGram) A hA hlA
theorem marked_mixed_limit_mono (hRH : RiemannHypothesis) (w : BHB.Weight)
    {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight
      (fun T z => (markedDetectorMono j c θ T z * star (markedDetectorMono j c θ T z)).re) D_GG)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (markedDetectorMono j c θ T z * star (A.eval ψ T z)).re)
      (DeltaG (monoTapPoly j θ) (Polynomial.X ^ c) θ ψ A.kern) :=
  marked_mixed_limit hRH w (monoTapPoly j θ) (Polynomial.X ^ c)
    (monoTapPoly_eval_zero hj θ) (by simp [zero_pow (show c ≠ 0 by omega)])
    hθ hθ' hψ hψ1 D_GG hGram A hA hlA
theorem marked_mixed_limit_mono_of_normSq (hRH : RiemannHypothesis) (w : BHB.Weight)
    {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight (fun T z => ‖markedDetectorMono j c θ T z‖ ^ 2) D_GG)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (markedDetectorMono j c θ T z * star (A.eval ψ T z)).re)
      (DeltaG (monoTapPoly j θ) (Polynomial.X ^ c) θ ψ A.kern) :=
  marked_mixed_limit_mono hRH w hj hc hθ hθ' hψ hψ1 D_GG
    (momentLimit_re_mul_star_iff_normSq.mpr hGram) A hA hlA
private theorem continuousAt_integral_zero_one {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : α → ℝ → ℝ} {a₀ : α} {K : Set α} (hK : IsCompact K) (hKmem : K ∈ 𝓝 a₀)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Set.Icc (0 : ℝ) 1))
    (hF_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousAt (fun a => F a y) a₀) :
    ContinuousAt (fun a => ∫ y in (0 : ℝ)..1, F a y) a₀ := by
  have heq : (fun a => ∫ y in (0 : ℝ)..1, F a y) = fun a => ∫ y in Set.Ioc (0 : ℝ) 1, F a y := by
    funext a; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hM0 : 0 ≤ M := by
    have haK : a₀ ∈ K := mem_of_mem_nhds hKmem
    exact (norm_nonneg _).trans (hM (a₀, 0) ⟨haK, ⟨le_rfl, zero_le_one⟩⟩)
  refine continuousAt_of_dominated (bound := fun _ : ℝ => M) ?_ ?_ ?_ ?_
  · filter_upwards [hKmem] with a ha
    have hcont : ContinuousOn (F a) (Set.Icc 0 1) := fun y hy =>
      (hF (a, y) ⟨ha, hy⟩).comp (g := Function.uncurry F) (f := fun z => (a, z))
        ((continuousOn_const.prodMk continuousOn_id) y hy) (fun z hz => ⟨ha, hz⟩)
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hKmem] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hM (a, y) ⟨ha, Set.Ioc_subset_Icc_self hy⟩
  · exact integrableOn_const (C := M) measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hF_cont y (Set.Ioc_subset_Icc_self hy)
def f1GC (P κ : Polynomial ℝ) (θ t : ℝ) : ℝ :=
  θ * ∫ y in (0 : ℝ)..1, κ.eval (θ * y) * PtC P θ (t + θ * y)
def f2GC (P κ : Polynomial ℝ) (θ t : ℝ) : ℝ :=
  θ * ∫ y in (0 : ℝ)..1, (θ * y) * κ.eval (θ * y) * PtC P θ (t + θ * y)
def If1GC (P κ : Polynomial ℝ) (θ t : ℝ) : ℝ :=
  θ * ∫ x in (0 : ℝ)..1, f1GC P κ θ (t + θ * x)
def DdGC (P κ : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (-(∑ i ∈ S, κ.eval (u i)) *
        (PtC P θ (∑ i ∈ S, u i) *
            (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
          (1 - ∑ i ∈ Sᶜ, u i) * PtInt P θ (∑ i ∈ S, u i)) +
      (∑ i ∈ Sᶜ, u i - 1) * f1GC P κ θ (∑ i ∈ S, u i) +
      (1 / 2) * f2GC P κ θ (∑ i ∈ S, u i) -
      If1GC P κ θ (∑ i ∈ S, u i))
theorem f1G_eq_f1GC {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    f1G P κ θ t = f1GC P κ θ t := by
  rw [f1G_eq_interval hP hθ ht, f1GC]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun v => κ.eval v * WPD.MMAux.Pc P θ (t + v))
    (c := θ) (a := 0) (b := 1) hθ.ne'
  rw [mul_zero, mul_one] at hcomp
  have hcongr : ∫ y in (0 : ℝ)..1, κ.eval (θ * y) * PtC P θ (t + θ * y) =
      ∫ y in (0 : ℝ)..1, κ.eval (θ * y) * WPD.MMAux.Pc P θ (t + θ * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hnn : 0 ≤ t + θ * y := by nlinarith [hy.1]
    simp only [PtC, WPD.MMAux.Pc, max_eq_left hnn]
  rw [hcongr, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
theorem f2G_eq_f2GC {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    f2G P κ θ t = f2GC P κ θ t := by
  rw [f2G_eq_interval hP hθ ht, f2GC]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun v => v * κ.eval v * WPD.MMAux.Pc P θ (t + v))
    (c := θ) (a := 0) (b := 1) hθ.ne'
  rw [mul_zero, mul_one] at hcomp
  have hcongr : ∫ y in (0 : ℝ)..1, (θ * y) * κ.eval (θ * y) * PtC P θ (t + θ * y) =
      ∫ y in (0 : ℝ)..1, (θ * y) * κ.eval (θ * y) * WPD.MMAux.Pc P θ (t + θ * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hnn : 0 ≤ t + θ * y := by nlinarith [hy.1]
    simp only [PtC, WPD.MMAux.Pc, max_eq_left hnn]
  rw [hcongr, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
theorem If1G_eq_If1GC {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    If1G P κ θ t = If1GC P κ θ t := by
  rw [If1G_eq_interval hP hθ ht, If1GC]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s => ∫ v in (0 : ℝ)..θ, κ.eval v * WPD.MMAux.Pc P θ (t + s + v)) (c := θ) (a := 0) (b := 1) hθ.ne'
  rw [mul_zero, mul_one] at hcomp
  have hcongr : ∫ x in (0 : ℝ)..1, f1GC P κ θ (t + θ * x) =
      ∫ x in (0 : ℝ)..1, ∫ v in (0 : ℝ)..θ, κ.eval v * WPD.MMAux.Pc P θ (t + θ * x + v) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hnn : 0 ≤ t + θ * x := by nlinarith [hx.1]
    rw [← f1G_eq_f1GC hP hθ hnn, f1G_eq_interval hP hθ hnn]
  rw [hcongr, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
theorem DdG_eq_DdGC {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) : DdG P κ θ d u = DdGC P κ θ d u := by
  unfold DdG DdGC
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [XS, Ptilde_eqOn hP hθ (Set.mem_Ici.mpr hs), Ptilde_integral_Ioi P hθ hs,
    f1G_eq_f1GC hP hθ hs, f2G_eq_f2GC hP hθ hs, If1G_eq_If1GC hP hθ hs]
  rfl
theorem f1GC_continuousAt (P κ : Polynomial ℝ) {θ₀ t₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousAt (fun p : ℝ × ℝ => f1GC P κ p.1 p.2) (θ₀, t₀) := by
  unfold f1GC
  refine continuous_fst.continuousAt.mul ?_
  set K : Set (ℝ × ℝ) := Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKmem : K ∈ 𝓝 (θ₀, t₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  have hpt : ∀ p : ℝ × ℝ, p.1 ≠ 0 → ∀ y : ℝ,
      ContinuousAt (fun q : (ℝ × ℝ) × ℝ => κ.eval (q.1.1 * q.2) * PtC P q.1.1 (q.1.2 + q.1.1 * q.2)) (p, y) := by
    intro p hp y
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => κ.eval (q.1.1 * q.2)) (p, y) :=
      ((Polynomial.continuous κ).comp ((continuous_fst.comp continuous_fst).mul continuous_snd)).continuousAt
    have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => PtC P q.1.1 (q.1.2 + q.1.1 * q.2)) (p, y) :=
      ContinuousAt.comp (g := fun r : ℝ × ℝ => PtC P r.1 r.2)
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 + q.1.1 * q.2))
        (PtC_continuousAt P hp)
        (((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add ((continuous_fst.comp continuous_fst).mul continuous_snd))).continuousAt)
    exact h1.mul h2
  refine continuousAt_integral_zero_one hK hKmem ?_ fun y _ => ?_
  · intro q hq
    exact (hpt q.1 (ne_of_gt (lt_of_lt_of_le (by linarith) hq.1.1.1)) q.2).continuousWithinAt
  · exact ContinuousAt.comp
      (g := fun q : (ℝ × ℝ) × ℝ => κ.eval (q.1.1 * q.2) * PtC P q.1.1 (q.1.2 + q.1.1 * q.2))
      (f := fun p : ℝ × ℝ => (p, y))
      (hpt (θ₀, t₀) hθ₀.ne' y) (continuous_id.prodMk continuous_const).continuousAt
theorem f2GC_continuousAt (P κ : Polynomial ℝ) {θ₀ t₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousAt (fun p : ℝ × ℝ => f2GC P κ p.1 p.2) (θ₀, t₀) := by
  unfold f2GC
  refine continuous_fst.continuousAt.mul ?_
  set K : Set (ℝ × ℝ) := Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKmem : K ∈ 𝓝 (θ₀, t₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  have hpt : ∀ p : ℝ × ℝ, p.1 ≠ 0 → ∀ y : ℝ,
      ContinuousAt (fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.2) * κ.eval (q.1.1 * q.2) * PtC P q.1.1 (q.1.2 + q.1.1 * q.2))
        (p, y) := by
    intro p hp y
    have h0 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.1 * q.2) (p, y) :=
      ((continuous_fst.comp continuous_fst).mul continuous_snd).continuousAt
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => κ.eval (q.1.1 * q.2)) (p, y) :=
      ((Polynomial.continuous κ).comp ((continuous_fst.comp continuous_fst).mul continuous_snd)).continuousAt
    have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => PtC P q.1.1 (q.1.2 + q.1.1 * q.2)) (p, y) :=
      ContinuousAt.comp (g := fun r : ℝ × ℝ => PtC P r.1 r.2)
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 + q.1.1 * q.2))
        (PtC_continuousAt P hp)
        (((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add ((continuous_fst.comp continuous_fst).mul continuous_snd))).continuousAt)
    exact (h0.mul h1).mul h2
  refine continuousAt_integral_zero_one hK hKmem ?_ fun y _ => ?_
  · intro q hq
    exact (hpt q.1 (ne_of_gt (lt_of_lt_of_le (by linarith) hq.1.1.1)) q.2).continuousWithinAt
  · exact ContinuousAt.comp
      (g := fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.2) * κ.eval (q.1.1 * q.2) * PtC P q.1.1 (q.1.2 + q.1.1 * q.2))
      (f := fun p : ℝ × ℝ => (p, y))
      (hpt (θ₀, t₀) hθ₀.ne' y) (continuous_id.prodMk continuous_const).continuousAt
theorem If1GC_continuousAt (P κ : Polynomial ℝ) {θ₀ t₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousAt (fun p : ℝ × ℝ => If1GC P κ p.1 p.2) (θ₀, t₀) := by
  unfold If1GC
  refine continuous_fst.continuousAt.mul ?_
  set K : Set (ℝ × ℝ) := Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKmem : K ∈ 𝓝 (θ₀, t₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  have hpt : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ x : ℝ,
      ContinuousAt (fun q : (ℝ × ℝ) × ℝ => f1GC P κ q.1.1 (q.1.2 + q.1.1 * q.2)) (p, x) := fun p hp x =>
    ContinuousAt.comp (g := fun r : ℝ × ℝ => f1GC P κ r.1 r.2)
      (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 + q.1.1 * q.2))
      (f1GC_continuousAt P κ hp)
      (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add ((continuous_fst.comp continuous_fst).mul continuous_snd))).continuousAt)
  refine continuousAt_integral_zero_one hK hKmem ?_ fun x _ => ?_
  · intro q hq
    exact (hpt q.1 (lt_of_lt_of_le (by linarith) hq.1.1.1) q.2).continuousWithinAt
  · exact ContinuousAt.comp
      (g := fun q : (ℝ × ℝ) × ℝ => f1GC P κ q.1.1 (q.1.2 + q.1.1 * q.2))
      (f := fun p : ℝ × ℝ => (p, x))
      (hpt (θ₀, t₀) hθ₀ x) (continuous_id.prodMk continuous_const).continuousAt
theorem DdGC_continuousAt (P κ : Polynomial ℝ) (d : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u₀ : Fin d → ℝ) :
    ContinuousAt (fun p : ℝ × (Fin d → ℝ) => DdGC P κ p.1 d p.2) (θ₀, u₀) := by
  unfold DdGC
  refine tendsto_finsetSum _ fun S _ => ?_
  have hs : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ S, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc2 : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
  have hκS : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ S, κ.eval (p.2 i) :=
    continuous_finsetSum _ fun i _ => (Polynomial.continuous κ).comp ((continuous_apply i).comp continuous_snd)
  have hpair : Continuous (fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i)) := continuous_fst.prodMk hs
  have h1 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => PtC P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => PtC P r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (PtC_continuousAt P hθ₀.ne') hpair.continuousAt
  have h2 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => PtInt P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => PtInt P r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (PtInt_continuousAt P hθ₀.ne') hpair.continuousAt
  have h3 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => f1GC P κ p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => f1GC P κ r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (f1GC_continuousAt P κ hθ₀) hpair.continuousAt
  have h4 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => f2GC P κ p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => f2GC P κ r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (f2GC_continuousAt P κ hθ₀) hpair.continuousAt
  have h5 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => If1GC P κ p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => If1GC P κ r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (If1GC_continuousAt P κ hθ₀) hpair.continuousAt
  have hX : ContinuousAt (fun p : ℝ × (Fin d → ℝ) =>
      PtC P p.1 (∑ i ∈ S, p.2 i) *
          (1 / 2 - ∑ i ∈ Sᶜ, p.2 i + (∑ i ∈ Sᶜ, p.2 i) ^ 2 / 2 - ∑ i ∈ Sᶜ, p.2 i ^ 2) +
        (1 - ∑ i ∈ Sᶜ, p.2 i) * PtInt P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    (h1.mul (((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2).continuousAt).add
      ((continuous_const.sub hc).continuousAt.mul h2)
  exact continuousAt_const.mul
    ((((hκS.neg.continuousAt.mul hX).add ((hc.sub continuous_const).continuousAt.mul h3)).add
      (continuousAt_const.mul h4)).sub h5)
theorem DdGC_continuous (P κ : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) : Continuous (DdGC P κ θ d) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact ContinuousAt.comp (g := fun p : ℝ × (Fin d → ℝ) => DdGC P κ p.1 d p.2)
    (f := fun v : Fin d → ℝ => (θ, v))
    (DdGC_continuousAt P κ d hθ u) (continuous_const.prodMk continuous_id).continuousAt
theorem integral_DdGC_continuousAt (P κ : Polynomial ℝ) {K : Kern} (hK : K.Regular) (r : ℕ)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * DdGC P κ q.1 r (q.2 • w))
      (θ₀, ψ₀) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  set R' := max R 0
  set B : Set (Fin r → ℝ) := Set.Icc 0 (fun _ => R')
  have hcomp : IsCompact (Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R')) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun p : ℝ × (Fin r → ℝ) => DdGC P κ p.1 r p.2)
    (fun p hp => (DdGC_continuousAt P κ r (lt_of_lt_of_le (by linarith) hp.1.1) p.2).continuousWithinAt)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM0 : 0 ≤ M := by
    have hmem : ((θ₀, 0) : ℝ × (Fin r → ℝ)) ∈
        Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R') :=
      ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, fun _ => by positivity⟩⟩
    exact (norm_nonneg _).trans (hM _ hmem)
  have hnhds : Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (ψ₀ / 2) (2 * ψ₀) ∈ 𝓝 (θ₀, ψ₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  refine continuousAt_of_dominated (bound := B.indicator fun _ => C * M) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with q hq
    have hq1 : 0 < q.1 := lt_of_lt_of_le (by linarith) hq.1.1
    exact ((hK.reg r).meas.mul ((DdGC_continuous P κ hq1 r).comp (continuous_const_smul q.2)).measurable).aestronglyMeasurable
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
        exact mul_le_mul hq.2.2 h1 (hwR i).1 (by linarith [hq.2.1])
  · exact ((integrableOn_const (μ := volume) (s := B) (C := C * M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc).restrict
  · refine Eventually.of_forall fun w => continuousAt_const.mul ?_
    exact ContinuousAt.comp (g := fun p : ℝ × (Fin r → ℝ) => DdGC P κ p.1 r p.2)
      (f := fun q : ℝ × ℝ => (q.1, q.2 • w)) (DdGC_continuousAt P κ r hθ₀ (ψ₀ • w))
      (continuous_fst.prodMk (continuous_snd.smul continuous_const)).continuousAt
theorem DeltaG_continuousAt {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {K : Kern} (hK : K.Regular)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => DeltaG P κ q.1 q.2 K) (θ₀, ψ₀) := by
  obtain ⟨N, hN⟩ := hK.deg
  have hopen : {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∈ 𝓝 (θ₀, ψ₀) :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds
      ⟨hθ₀, hψ₀⟩
  have heq : (fun q : ℝ × ℝ => ∑ r ∈ Finset.range (N + 1), (r.factorial : ℝ)⁻¹ *
        ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * DdGC P κ q.1 r (q.2 • w)) =ᶠ[𝓝 (θ₀, ψ₀)]
      fun q : ℝ × ℝ => DeltaG P κ q.1 q.2 K := by
    filter_upwards [hopen] with q hq
    unfold DeltaG
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_dilate_Ici K hq.2 r]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun w hw => ?_
      have hw' : ∀ i, 0 ≤ (q.2 • w) i := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hq.2.le (hw i)
      rw [DdG_eq_DdGC hP0 hq.1 hw']
    · intro r hr
      have hr' : N < r := by simp at hr; omega
      have : ∀ u, (K.dilate q.2).f r u = 0 := fun u => by simp [Kern.dilate, hN r hr']
      simp [this]
  refine ContinuousAt.congr ?_ heq
  exact tendsto_finsetSum _ fun r _ => continuousAt_const.mul (integral_DdGC_continuousAt P κ hK r hθ₀ hψ₀)
theorem DeltaG_mono_continuousAt {j c : ℕ} (hj : 1 ≤ j) {K : Kern} (hK : K.Regular)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => DeltaG (monoTapPoly j q.1) (Polynomial.X ^ c) q.1 q.2 K) (θ₀, ψ₀) := by
  have heq : (fun q : ℝ × ℝ => DeltaG (monoTapPoly j q.1) (Polynomial.X ^ c) q.1 q.2 K) =
      fun q : ℝ × ℝ => q.1 ^ j * DeltaG (Polynomial.X ^ j) (Polynomial.X ^ c) q.1 q.2 K := by
    funext q; exact DeltaG_smul (Polynomial.X ^ j) (Polynomial.X ^ c) (q.1 ^ j) q.1 q.2 K
  rw [heq]
  exact ((continuous_fst.pow j).continuousAt).mul
    (DeltaG_continuousAt (by simp [zero_pow (show j ≠ 0 by omega)]) hK hθ₀ hψ₀)
theorem DeltaSpec_continuousAt (spec : DetectorSpec)
    (hpos : match spec with | .std j => 1 ≤ j | .mk1 j _ => 1 ≤ j)
    {K : Kern} (hK : K.Regular) {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => DeltaSpec spec q.1 q.2 K) (θ₀, ψ₀) := by
  cases spec with
  | std j =>
    exact Delta_continuousAt (by simp [zero_pow (show j ≠ 0 by omega)]) hK hθ₀ hψ₀
  | mk1 j c =>
    exact DeltaG_mono_continuousAt hpos hK hθ₀ hψ₀
end Distinct67.MarkedMixed
end
end Src_MarkedDelta
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
