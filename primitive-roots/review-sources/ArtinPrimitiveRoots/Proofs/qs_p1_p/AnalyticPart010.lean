import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart009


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

theorem qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_uniform_majorant
    [IsTotallyComplex K] (h : ℝ → ℂ) (hh : IsQSWeight h)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (j A : ℕ)
    (hAc : b + (j : ℝ) < (A : ℝ)) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
      ‖iteratedDeriv j (qsP1Aux_qsP1LogKernelLine (K := K) c h) u‖ ≤ G u := by
  classical
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  let H : ℝ → ℂ := fun v => T (φ v)
  let E : ℝ → ℝ → ℂ := fun c v => ((Real.exp (-c * v) : ℝ) : ℂ)
  have hTtop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (Set.Ioi 0) := by
    obtain ⟨hT, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
    simpa [T] using hT
  have hHtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H := by
    apply contDiff_iff_contDiffAt.2
    intro u
    have hT : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (φ u) :=
      hTtop.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
    exact hT.comp u (by fun_prop)
  have hEtop (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (E c) := by
    apply contDiff_iff_contDiffAt.2
    intro u
    dsimp [E]
    have hlin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v : ℝ => -c * v) u := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      (Real.contDiff_exp.contDiffAt.comp u hlin)
  have hEderiv (c : ℝ) (i : ℕ) (u : ℝ) :
      iteratedDeriv i (E c) u =
        ((((-c : ℝ) ^ i * Real.exp (-c * u) : ℝ) : ℂ)) := by
    have hcast := congrFun
      (qsP1Aux_qs_p1_iteratedDeriv_ofReal_comp (fun v : ℝ => Real.exp (-c * v))
        (by fun_prop) i) u
    have hreal := congrFun (iteratedDeriv_exp_const_mul i (-c : ℝ)) u
    simpa [E, neg_mul] using hcast.trans (congrArg (fun x : ℝ => (x : ℂ)) hreal)
  have hformula (c u : ℝ) :
      iteratedDeriv j (E c * H) u =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (E c) u *
            iteratedDeriv (j - i) H u := by
    have hE : ContDiffAt ℝ (j : ℕ∞) (E c) u :=
      ((contDiff_iff_contDiffAt.1 (hEtop c)) u).of_le (by simp)
    have hH : ContDiffAt ℝ (j : ℕ∞) H u :=
      ((contDiff_iff_contDiffAt.1 hHtop u).of_le (by simp))
    exact iteratedDeriv_mul hE hH
  have hEx (k : ℕ) (hk : k ≤ j) :
      ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
        ‖E c u * iteratedDeriv k H u‖ ≤ G u := by
    have hk' : b + (k : ℝ) < (A : ℝ) := by
      have hk'' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk
      linarith
    simpa [E, H, T, φ] using
      qsP1Aux_qs_p1_weighted_logComp_uniform_majorant (K := K) h hh a b ha hab k A hk'
  let Gk : ℕ → (ℝ → ℝ) := fun k =>
    if hk : k ≤ j then Classical.choose (hEx k hk) else 0
  have hGk_int (k : ℕ) : Integrable (Gk k) := by
    by_cases hk : k ≤ j
    · simpa [Gk, hk] using (Classical.choose_spec (hEx k hk)).1
    · simp [Gk, hk]
  have hGk_bound (k : ℕ) (hk : k ≤ j) (c : ℝ) (hc : c ∈ Set.Icc a b)
      (u : ℝ) : ‖E c u * iteratedDeriv k H u‖ ≤ Gk k u := by
    have hGkeq : Gk k = Classical.choose (hEx k hk) := by simp [Gk, hk]
    rw [hGkeq]
    exact (Classical.choose_spec (hEx k hk)).2 c hc u
  let M : ℝ := max 1 b
  let D : ℕ → ℝ := fun i => (j.choose i : ℝ) * M ^ i
  let G : ℝ → ℝ := fun u =>
    ∑ i ∈ Finset.range (j + 1), D i * Gk (j - i) u
  have hD_nonneg (i : ℕ) : 0 ≤ D i := by
    dsimp [D]
    positivity
  have hG : Integrable G := by
    have hterm (i : ℕ) : Integrable (fun u : ℝ => D i * Gk (j - i) u) := by
      simpa [mul_comm] using (hGk_int (j - i)).const_mul (D i)
    have hall : ∀ s : Finset ℕ,
        Integrable (fun u : ℝ => ∑ i ∈ s, D i * Gk (j - i) u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          have hsumEq :
              (fun u : ℝ => ∑ k ∈ insert i s, D k * Gk (j - k) u) =
                (fun u : ℝ => D i * Gk (j - i) u) +
                  (fun u : ℝ => ∑ k ∈ s, D k * Gk (j - k) u) := by
            funext u
            simp [Finset.sum_insert, hi]
          rw [hsumEq]
          exact (hterm i).add ih
    simpa [G] using hall (Finset.range (j + 1))
  have hterm_bound (i : ℕ) (hi : i ∈ Finset.range (j + 1))
      (c u : ℝ) (hc : c ∈ Set.Icc a b) :
      ‖(j.choose i : ℂ) * iteratedDeriv i (E c) u *
          iteratedDeriv (j - i) H u‖ ≤ D i * Gk (j - i) u := by
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcpos : 0 < c := lt_of_lt_of_le ha hc.1
    have hcM : c ≤ M := le_trans hc.2 (le_max_right _ _)
    have hcoef : ‖(((j.choose i : ℝ) * (-c) ^ i : ℝ) : ℂ)‖ ≤ D i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_of_pos hcpos]
      dsimp [D]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hcpos) hcM i) (Nat.cast_nonneg _)
    have heq :
        (j.choose i : ℂ) * iteratedDeriv i (E c) u * iteratedDeriv (j - i) H u =
          (((j.choose i : ℝ) * (-c) ^ i : ℝ) : ℂ) *
            (E c u * iteratedDeriv (j - i) H u) := by
      rw [hEderiv]
      simp [E, Complex.ofReal_mul]
      ring
    have hbase := hGk_bound (j - i) (Nat.sub_le _ _) c hc u
    rw [heq, norm_mul]
    calc
      ‖(((j.choose i : ℝ) * (-c) ^ i : ℝ) : ℂ)‖ *
          ‖E c u * iteratedDeriv (j - i) H u‖ ≤
          D i * ‖E c u * iteratedDeriv (j - i) H u‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ ≤ D i * Gk (j - i) u :=
        mul_le_mul_of_nonneg_left hbase (hD_nonneg i)
  refine ⟨G, hG, ?_⟩
  intro c hc u
  have hsumBound :
      ‖∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (E c) u *
            iteratedDeriv (j - i) H u‖ ≤ G u := by
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          ‖(j.choose i : ℂ) * iteratedDeriv i (E c) u *
            iteratedDeriv (j - i) H u‖ := norm_sum_le _ _
      _ ≤ G u := by
        apply Finset.sum_le_sum
        intro i hi
        exact hterm_bound i hi c u hc
  have hline : qsP1Aux_qsP1LogKernelLine (K := K) c h = E c * H := by
    funext v
    rfl
  calc
    ‖iteratedDeriv j (qsP1Aux_qsP1LogKernelLine (K := K) c h) u‖ =
        ‖∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (E c) u *
            iteratedDeriv (j - i) H u‖ := by
      rw [hline, hformula]
    _ ≤ G u := hsumBound

theorem qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_integrable_all [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c)
    (j A : ℕ) (hAc : c + (j : ℝ) < (A : ℝ)) :
    Integrable (fun u : ℝ =>
      iteratedDeriv j (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) := by
  classical
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  let H : ℝ → ℂ := fun v => T (φ v)
  let E : ℝ → ℂ := fun v => ((Real.exp (-c * v) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun v => E v * H v
  have hTtop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (Set.Ioi 0) := by
    obtain ⟨hT, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
    simpa [T] using hT
  have hEtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E := by
    apply contDiff_iff_contDiffAt.2
    intro u
    dsimp [E]
    have hlin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v : ℝ => -c * v) u := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      (Real.contDiff_exp.contDiffAt.comp u hlin)
  have hφtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    dsimp [φ]
    fun_prop
  have hHtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H := by
    apply contDiff_iff_contDiffAt.2
    intro u
    have hT : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (φ u) :=
      hTtop.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
    exact hT.comp u ((contDiff_iff_contDiffAt.1 hφtop) u)
  have hGtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    exact hEtop.mul hHtop
  have hEderiv (i : ℕ) (u : ℝ) :
      iteratedDeriv i E u =
        (((-c : ℝ) ^ i * Real.exp (-c * u) : ℝ) : ℂ) := by
    have hcast := congrFun
      (qsP1Aux_qs_p1_iteratedDeriv_ofReal_comp (fun v : ℝ => Real.exp (-c * v)) (by fun_prop) i) u
    have hreal := congrFun (iteratedDeriv_exp_const_mul i (-c : ℝ)) u
    simpa [E, neg_mul] using hcast.trans (congrArg (fun x : ℝ => (x : ℂ)) hreal)
  have htermInt (i : ℕ) :
      Integrable (fun u : ℝ =>
        (j.choose i : ℂ) * iteratedDeriv i E u * iteratedDeriv (j - i) H u) := by
    have hki : j - i ≤ j := Nat.sub_le _ _
    have hAc' : c + ((j - i : ℕ) : ℝ) < (A : ℝ) := by
      have hki' : ((j - i : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hki
      exact lt_of_le_of_lt (by nlinarith [hki']) hAc
    have hbase := qsP1Aux_qs_p1_weighted_logComp_integrable (K := K) h hh c hc
      (j - i) A hAc'
    have heq :
        (fun u : ℝ =>
          (j.choose i : ℂ) * iteratedDeriv i E u * iteratedDeriv (j - i) H u) =
          fun u : ℝ =>
            ((j.choose i : ℂ) * ((-c : ℝ) ^ i : ℂ)) *
              (E u * iteratedDeriv (j - i)
                (fun v : ℝ => qsTransform K h (Real.exp (-v))) u) := by
      funext u
      rw [hEderiv]
      simp [E, H, T, φ, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [heq]
    exact hbase.const_mul ((j.choose i : ℂ) * ((-c : ℝ) ^ i : ℂ))
  have hformula (u : ℝ) :
      iteratedDeriv j G u =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i E u * iteratedDeriv (j - i) H u := by
    have hE : ContDiffAt ℝ (j : ℕ∞) E u := by
      exact ((contDiff_iff_contDiffAt.1 hEtop) u).of_le (by simp)
    have hH : ContDiffAt ℝ (j : ℕ∞) H u := by
      exact ((contDiff_iff_contDiffAt.1 hHtop) u).of_le (by simp)
    change iteratedDeriv j (E * H) u = _
    exact iteratedDeriv_mul hE hH
  have hsum : Integrable (fun u : ℝ =>
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℂ) * iteratedDeriv i E u * iteratedDeriv (j - i) H u) := by
    have hall : ∀ s : Finset ℕ, Integrable (fun u : ℝ =>
        ∑ i ∈ s, (j.choose i : ℂ) * iteratedDeriv i E u *
          iteratedDeriv (j - i) H u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          have hsumEq :
              (fun u : ℝ => ∑ k ∈ insert i s,
                (j.choose k : ℂ) * iteratedDeriv k E u *
                  iteratedDeriv (j - k) H u) =
                (fun u : ℝ => (j.choose i : ℂ) * iteratedDeriv i E u *
                    iteratedDeriv (j - i) H u) +
                  (fun u : ℝ => ∑ k ∈ s,
                    (j.choose k : ℂ) * iteratedDeriv k E u *
                      iteratedDeriv (j - k) H u) := by
            funext u
            simp [Finset.sum_insert, hi]
          rw [hsumEq]
          exact (htermInt i).add ih
    exact hall _
  have heq :
      (fun u : ℝ => iteratedDeriv j (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) =
        fun u => ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i E u * iteratedDeriv (j - i) H u := by
    funext u
    change iteratedDeriv j G u = _
    exact hformula u
  rw [heq]
  exact hsum



end ArtinPrimitiveRoots.A2

end
