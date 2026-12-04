import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart017


/-!
# P1 analytic helpers

The initial helper proves absolute convergence of the transformed ideal series. The contour and
Mellin continuation arguments are added below as they are established.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open Asymptotics
open Set
open Filter Topology
open scoped FourierTransform
open scoped Interval

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
theorem qsP1Aux_qs_p1_dual_mellin_line_to_sum [IsTotallyComplex K]
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (hsq : χ ^ 2 = 1)
    (h : ℝ → ℂ) (hh : IsQSWeight h) (Y : ℝ) (hY : 0 < Y)
    (Lc : ℂ → ℂ)
    (hAgree : ∀ s : ℂ, 1 < s.re → Lc s = heckeLSeries χ s) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      ∫ t : ℝ,
        (Y : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
          Lc ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (qsTransform K h) ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
        χ.idealValue a.1 * qsTransform K h (Y * (Ideal.absNorm a.1 : ℝ)) := by
  classical
  let σ : ℝ := 3 / 2
  let sline : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  let y : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ :=
    fun a => Y * (Ideal.absNorm a.1 : ℝ)
  let F : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ → ℂ := fun a t =>
    χ.idealValue a.1 * ((y a : ℂ) ^ (-sline t) *
      mellin (qsTransform K h) (sline t))
  have hy (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < y a := by
    dsimp [y]
    apply mul_pos hY
    apply Nat.cast_pos.mpr
    have hn0 : Ideal.absNorm a.1 ≠ 0 := by
      intro hn
      exact a.2 (Ideal.absNorm_eq_zero_iff.mp hn)
    exact Nat.pos_iff_ne_zero.mpr hn0
  have hchar (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
      ‖χ.idealValue a.1‖ ≤ 1 := qsP1Aux_qs_p1_idealValue_norm_le_one χ hsq a.1
  have hM : Integrable (fun t : ℝ =>
      mellin (qsTransform K h) (sline t)) := by
    have hV := qsP1Aux_qs_p1_transform_mellin_vertical_integrable (K := K) h hh
      σ (by norm_num [σ])
    simpa only [Complex.VerticalIntegrable, sline] using hV
  let J : ℝ := ∫ t : ℝ, ‖mellin (qsTransform K h) (sline t)‖
  have hJ : 0 ≤ J := by
    dsimp [J]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hJint : Integrable (fun t : ℝ =>
      ‖mellin (qsTransform K h) (sline t)‖) := hM.norm
  have hcoeff : Summable (fun a : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
      ‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ))) := by
    have hnormsum : Summable (fun I : Ideal (𝓞 K) =>
        ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) (3 / 2) I) :=
      ArtinPrimitiveRoots.Hecke.summable_idealNormRpow (K := K) (by norm_num)
    have hbase : Summable (fun a : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        Y ^ (-(3 / 2 : ℝ)) *
          ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) (3 / 2) a.1) :=
      (hnormsum.subtype (fun I : Ideal (𝓞 K) => I ≠ ⊥)).mul_left
        (Y ^ (-(3 / 2 : ℝ)))
    apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun a => ?_) hbase
    have hn0 : Ideal.absNorm a.1 ≠ 0 := by
      intro hn
      exact a.2 (Ideal.absNorm_eq_zero_iff.mp hn)
    have hn : 0 < (Ideal.absNorm a.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hn0)
    have hscale : (y a) ^ (-(3 / 2 : ℝ)) =
        Y ^ (-(3 / 2 : ℝ)) *
          (Ideal.absNorm a.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp [y]
      rw [Real.mul_rpow hY.le (Nat.cast_nonneg _)]
    have hterm : ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K)
        (3 / 2) a.1 = (Ideal.absNorm a.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      simp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm, hn0]
    calc
      ‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ)) =
          ‖χ.idealValue a.1‖ *
            (Y ^ (-(3 / 2 : ℝ)) *
              (Ideal.absNorm a.1 : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hscale]
      _ ≤ 1 * (Y ^ (-(3 / 2 : ℝ)) *
            (Ideal.absNorm a.1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_right (hchar a) (by positivity)
      _ = Y ^ (-(3 / 2 : ℝ)) *
            ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) (3 / 2) a.1 := by
          rw [hterm]
          ring
  have hphaseNorm (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) (t : ℝ) :
      ‖(y a : ℂ) ^ (-sline t)‖ = (y a) ^ (-(3 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy a)]
    norm_num [sline, σ]
  have hFint (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) : Integrable (F a) := by
    letI : NeZero (y a : ℂ) := ⟨Complex.ofReal_ne_zero.mpr (hy a).ne'⟩
    have hphaseCont : Continuous (fun t : ℝ => (y a : ℂ) ^ (-sline t)) := by
      exact (continuous_const_cpow (y a : ℂ)).comp (by fun_prop)
    have hprod : Integrable (fun t : ℝ =>
        ((y a : ℂ) ^ (-sline t)) * mellin (qsTransform K h) (sline t)) :=
      hM.bdd_mul hphaseCont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by rw [hphaseNorm])
    simpa [F] using hprod.const_mul (χ.idealValue a.1)
  have hFnorm (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) (t : ℝ) :
      ‖F a t‖ = (‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ))) *
        ‖mellin (qsTransform K h) (sline t)‖ := by
    simp only [F, norm_mul, hphaseNorm]
    ring
  have hFsum : Summable (fun a : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
      ∫ t : ℝ, ‖F a t‖) := by
    have hmajor := hcoeff.mul_left J
    refine hmajor.congr ?_
    intro a
    calc
      J * (‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ))) =
          (‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ))) * J := by ring
      _ = ∫ t : ℝ,
          (‖χ.idealValue a.1‖ * (y a) ^ (-(3 / 2 : ℝ))) *
            ‖mellin (qsTransform K h) (sline t)‖ := by
              rw [integral_const_mul]
      _ = ∫ t : ℝ, ‖F a t‖ := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun t => (hFnorm a t).symm
  haveI : Countable {I : Ideal (𝓞 K) // I ≠ ⊥} := by
    let F₀ : ℕ → Type := fun n =>
      {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ n}
    haveI : ∀ n, Finite (F₀ n) := by
      intro n
      apply (Ideal.finite_setOfPred_absNorm_le n).subset
      intro I hI
      exact hI.2
    let f : (Σ n : ℕ, F₀ n) → {I : Ideal (𝓞 K) // I ≠ ⊥} := fun p =>
      ⟨p.2.1, p.2.2.1⟩
    have hsurj : Function.Surjective f := by
      intro a
      exact ⟨⟨Ideal.absNorm a.1, ⟨a.1, a.2, le_rfl⟩⟩, rfl⟩
    have hrange : Set.range f = Set.univ := Set.range_eq_univ.mpr hsurj
    rw [← Set.countable_univ_iff]
    rw [← hrange]
    exact Set.countable_range f
  have hsumInt := integral_tsum_of_summable_integral_norm hFint hFsum
  have hpow (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) (t : ℝ) :
      (y a : ℂ) ^ (-sline t) =
        (Y : ℂ) ^ (-sline t) *
          ((Ideal.absNorm a.1 : ℕ) : ℂ) ^ (-sline t) := by
    dsimp [y]
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hY.le (Nat.cast_nonneg _)]
    congr 1
  have hpointSeries (t : ℝ) :
      ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, F a t =
        (Y : ℂ) ^ (-sline t) *
          heckeLSeries χ (sline t) * mellin (qsTransform K h) (sline t) := by
    calc
      ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, F a t =
          ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
            (Y : ℂ) ^ (-sline t) *
              ((χ.idealValue a.1 *
                ((Ideal.absNorm a.1 : ℕ) : ℂ) ^ (-sline t)) *
                mellin (qsTransform K h) (sline t)) := by
                  apply tsum_congr
                  intro a
                  simp only [F]
                  rw [hpow]
                  ring
      _ = (Y : ℂ) ^ (-sline t) *
            ((∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
              χ.idealValue a.1 *
                ((Ideal.absNorm a.1 : ℕ) : ℂ) ^ (-sline t)) *
              mellin (qsTransform K h) (sline t)) := by
                rw [tsum_mul_left, tsum_mul_right]
      _ = (Y : ℂ) ^ (-sline t) *
            heckeLSeries χ (sline t) * mellin (qsTransform K h) (sline t) := by
              rw [heckeLSeries]
              ring
  have hpoint (t : ℝ) :
      ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, F a t =
        (Y : ℂ) ^ (-sline t) * Lc (sline t) *
          mellin (qsTransform K h) (sline t) := by
    rw [hpointSeries, hAgree (sline t) (by simp [sline]; norm_num)]
  have hconv := qsP1Aux_qs_p1_transform_mellin_differentiableAt (K := K) h hh
    (s := (σ : ℂ)) (by norm_num [σ])
  have hvertical := qsP1Aux_qs_p1_transform_mellin_vertical_integrable (K := K) h hh
    σ (by norm_num [σ])
  obtain ⟨hTdiff, _⟩ :=
    qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
  have hTcont (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
      ContinuousAt (qsTransform K h) (y a) :=
    (hTdiff.contDiffAt (isOpen_Ioi.mem_nhds (hy a))).continuousAt
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hterm (a : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
      χ.idealValue a.1 * qsTransform K h (y a) =
        c • ∫ t : ℝ, F a t := by
    have hInv := mellinInv_mellin_eq σ (qsTransform K h) (hy a)
      hconv.1 hvertical (hTcont a)
    rw [← hInv]
    simp only [mellinInv, c, RCLike.real_smul_eq_coe_mul (K := ℂ), smul_eq_mul]
    calc
      χ.idealValue a.1 *
          (c * ∫ t : ℝ,
            (y a : ℂ) ^ (-sline t) •
              mellin (qsTransform K h) (sline t)) =
        c * (χ.idealValue a.1 * ∫ t : ℝ,
          (y a : ℂ) ^ (-sline t) •
            mellin (qsTransform K h) (sline t)) := by ring
      _ = c * ∫ t : ℝ, χ.idealValue a.1 *
          ((y a : ℂ) ^ (-sline t) •
            mellin (qsTransform K h) (sline t)) := by
              rw [← integral_const_mul]
      _ = c • ∫ t : ℝ, F a t := by
              change c * ∫ t : ℝ, χ.idealValue a.1 *
                ((y a : ℂ) ^ (-sline t) *
                  mellin (qsTransform K h) (sline t)) =
                c * ∫ t : ℝ, F a t
              rfl
  calc
    ((1 / (2 * Real.pi) : ℝ) : ℂ) •
        ∫ t : ℝ,
          (Y : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
            Lc ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            mellin (qsTransform K h)
              ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      c • ∫ t : ℝ, ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, F a t := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          simpa [sline, σ] using (hpoint t).symm
    _ = c • ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, ∫ t : ℝ, F a t := by
          rw [← hsumInt]
    _ = ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, c • ∫ t : ℝ, F a t := by
          symm
          exact tsum_const_smul'' c
    _ = ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
          χ.idealValue a.1 * qsTransform K h (y a) := by
            apply tsum_congr
            intro a
            exact (hterm a).symm
    _ = ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
          χ.idealValue a.1 * qsTransform K h
            (Y * (Ideal.absNorm a.1 : ℝ)) := by
          simp [y]



end ArtinPrimitiveRoots.A2

end
