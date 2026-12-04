import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart008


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

def qsP1Aux_qsP1LogCompTerm (c : ℝ) (h : ℝ → ℂ) {j : ℕ}
    (p : OrderedFinpartition j) (u : ℝ) : ℂ :=
  ((Real.exp (-c * u) : ℝ) : ℂ) *
    ((∏ i : Fin p.length,
      iteratedDeriv (p.partSize i) (fun v : ℝ => Real.exp (-v)) u) •
      iteratedDeriv p.length (qsTransform K h) (Real.exp (-u)))

theorem qsP1Aux_qs_p1_weighted_logComp_integrable [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c)
    (j A : ℕ) (hAc : c + (j : ℝ) < (A : ℝ)) :
    Integrable (fun u : ℝ => ((Real.exp (-c * u) : ℝ) : ℂ) *
      iteratedDeriv j (fun v : ℝ => qsTransform K h (Real.exp (-v))) u) := by
  classical
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  let H : ℝ → ℂ := fun v => T (φ v)
  let E : ℝ → ℂ := fun v => ((Real.exp (-c * v) : ℝ) : ℂ)
  have hTtop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (Set.Ioi 0) := by
    obtain ⟨hT, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
    simpa [T] using hT
  have hparts (p : OrderedFinpartition j) :
      ∑ i : Fin p.length, p.partSize i = j := by
    have hcard := Fintype.card_congr p.equivSigma
    calc
      ∑ i : Fin p.length, p.partSize i =
          Fintype.card (Σ i : Fin p.length, Fin (p.partSize i)) := by simp
      _ = Fintype.card (Fin j) := hcard
      _ = j := by simp
  have hformula (u : ℝ) :
      iteratedDeriv j H u =
        ∑ p : OrderedFinpartition j,
          (∏ i : Fin p.length, iteratedDeriv (p.partSize i) φ u) •
            iteratedDeriv p.length T (φ u) := by
    have hT : ContDiffAt ℝ (j : ℕ∞) T (φ u) := by
      have h := hTtop.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
      exact h.of_le (by simp)
    have hφ : ContDiffAt ℝ (j : ℕ∞) φ u := by
      change ContDiffAt ℝ (j : ℕ∞) (fun v : ℝ => Real.exp (-v)) u
      fun_prop
    simpa [H, T, φ, Function.comp_def] using
      (iteratedDeriv_scomp_eq_sum_orderedFinpartition hT hφ (by simp))
  have hprod (p : OrderedFinpartition j) (u : ℝ) :
      (∏ i : Fin p.length,
        iteratedDeriv (p.partSize i) (fun v : ℝ => Real.exp (-v)) u) =
        (-1 : ℝ) ^ j * (Real.exp (-u)) ^ p.length := by
    calc
      _ = ∏ i : Fin p.length,
          ((-1 : ℝ) ^ p.partSize i * Real.exp (-u)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have h := congrFun (iteratedDeriv_exp_const_mul (p.partSize i) (-1 : ℝ)) u
        simpa [neg_one_mul] using h
      _ = (∏ i : Fin p.length, (-1 : ℝ) ^ p.partSize i) *
          (∏ _i : Fin p.length, Real.exp (-u)) := by
        rw [← Finset.prod_mul_distrib]
      _ = (-1 : ℝ) ^ j * (Real.exp (-u)) ^ p.length := by
        rw [Finset.prod_pow_eq_pow_sum, hparts p]
        simp
  have hpartInt (p : OrderedFinpartition j) :
      Integrable (qsP1Aux_qsP1LogCompTerm (K := K) c h p) := by
    have hlen : (p.length : ℝ) ≤ (j : ℝ) := by exact_mod_cast p.length_le
    have hAc' : c + (p.length : ℝ) < (A : ℝ) := by linarith
    have hbase := qsP1Aux_qs_p1_logTerm_integrable (K := K) h hh c hc p.length A hAc'
    have heq : qsP1Aux_qsP1LogCompTerm (K := K) c h p =
        fun u => ((-1 : ℂ) ^ j) * qsP1Aux_qsP1LogTerm (K := K) c p.length h u := by
      funext u
      simp only [qsP1Aux_qsP1LogCompTerm]
      rw [hprod]
      simp [qsP1Aux_qsP1LogTerm, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [heq]
    exact hbase.const_mul ((-1 : ℂ) ^ j)
  have hsum : Integrable (fun u : ℝ =>
      ∑ p : OrderedFinpartition j, qsP1Aux_qsP1LogCompTerm (K := K) c h p u) := by
    have hall : ∀ s : Finset (OrderedFinpartition j),
        Integrable (fun u : ℝ => ∑ p ∈ s, qsP1Aux_qsP1LogCompTerm (K := K) c h p u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
          have hsumEq :
              (fun u : ℝ => ∑ q ∈ insert p s, qsP1Aux_qsP1LogCompTerm (K := K) c h q u) =
                qsP1Aux_qsP1LogCompTerm (K := K) c h p +
                  (fun u : ℝ => ∑ q ∈ s, qsP1Aux_qsP1LogCompTerm (K := K) c h q u) := by
            funext u
            simp [Finset.sum_insert, hp]
          rw [hsumEq]
          exact (hpartInt p).add ih
    simpa using hall Finset.univ
  have heq : (fun u : ℝ => E u * iteratedDeriv j H u) =
      fun u => ∑ p : OrderedFinpartition j, qsP1Aux_qsP1LogCompTerm (K := K) c h p u := by
    funext u
    rw [hformula u]
    simp [E, qsP1Aux_qsP1LogCompTerm, T, H, φ, Finset.mul_sum, smul_eq_mul]
  rw [show (fun u : ℝ => ((Real.exp (-c * u) : ℝ) : ℂ) *
      iteratedDeriv j (fun v : ℝ => qsTransform K h (Real.exp (-v))) u) =
      fun u => E u * iteratedDeriv j H u by rfl]
  rw [heq]
  exact hsum

theorem qsP1Aux_qs_p1_weighted_logComp_uniform_majorant [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (j A : ℕ) (hAc : b + (j : ℝ) < (A : ℝ)) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
      ‖((Real.exp (-c * u) : ℝ) : ℂ) *
        iteratedDeriv j (fun v : ℝ => qsTransform K h (Real.exp (-v))) u‖ ≤ G u := by
  classical
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  let H : ℝ → ℂ := fun v => T (φ v)
  have hTtop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T (Set.Ioi 0) := by
    obtain ⟨hT, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
    simpa [T] using hT
  have hparts (p : OrderedFinpartition j) :
      ∑ i : Fin p.length, p.partSize i = j := by
    have hcard := Fintype.card_congr p.equivSigma
    calc
      ∑ i : Fin p.length, p.partSize i =
          Fintype.card (Σ i : Fin p.length, Fin (p.partSize i)) := by simp
      _ = Fintype.card (Fin j) := hcard
      _ = j := by simp
  have hformula (u : ℝ) :
      iteratedDeriv j H u =
        ∑ p : OrderedFinpartition j,
          (∏ i : Fin p.length, iteratedDeriv (p.partSize i) φ u) •
            iteratedDeriv p.length T (φ u) := by
    have hT : ContDiffAt ℝ (j : ℕ∞) T (φ u) := by
      have h := hTtop.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
      exact h.of_le (by simp)
    have hφ : ContDiffAt ℝ (j : ℕ∞) φ u := by
      change ContDiffAt ℝ (j : ℕ∞) (fun v : ℝ => Real.exp (-v)) u
      fun_prop
    simpa [H, T, φ, Function.comp_def] using
      (iteratedDeriv_scomp_eq_sum_orderedFinpartition hT hφ (by simp))
  have hprod (p : OrderedFinpartition j) (u : ℝ) :
      (∏ i : Fin p.length,
        iteratedDeriv (p.partSize i) (fun v : ℝ => Real.exp (-v)) u) =
        (-1 : ℝ) ^ j * (Real.exp (-u)) ^ p.length := by
    calc
      _ = ∏ i : Fin p.length,
          ((-1 : ℝ) ^ p.partSize i * Real.exp (-u)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have h := congrFun (iteratedDeriv_exp_const_mul (p.partSize i) (-1 : ℝ)) u
        simpa [neg_one_mul] using h
      _ = (∏ i : Fin p.length, (-1 : ℝ) ^ p.partSize i) *
          (∏ _i : Fin p.length, Real.exp (-u)) := by
        rw [← Finset.prod_mul_distrib]
      _ = (-1 : ℝ) ^ j * (Real.exp (-u)) ^ p.length := by
        rw [Finset.prod_pow_eq_pow_sum, hparts p]
        simp
  have hEx (p : OrderedFinpartition j) :
      ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
        ‖qsP1Aux_qsP1LogTerm (K := K) c p.length h u‖ ≤ G u := by
    have hlen : (p.length : ℝ) ≤ (j : ℝ) := by exact_mod_cast p.length_le
    apply qsP1Aux_qs_p1_logTerm_uniform_majorant (K := K) h hh a b ha hab p.length A
    linarith
  let Gp : OrderedFinpartition j → (ℝ → ℝ) := fun p => Classical.choose (hEx p)
  have hGp : ∀ p : OrderedFinpartition j, Integrable (Gp p) := by
    intro p
    exact (Classical.choose_spec (hEx p)).1
  have hGp_bound (p : OrderedFinpartition j) (c : ℝ) (hc : c ∈ Set.Icc a b)
      (u : ℝ) : ‖qsP1Aux_qsP1LogTerm (K := K) c p.length h u‖ ≤ Gp p u :=
    (Classical.choose_spec (hEx p)).2 c hc u
  let G : ℝ → ℝ := fun u => ∑ p : OrderedFinpartition j, Gp p u
  have hG : Integrable G := by
    have hall : ∀ s : Finset (OrderedFinpartition j),
        Integrable (fun u : ℝ => ∑ p ∈ s, Gp p u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
          have hsumEq :
              (fun u : ℝ => ∑ q ∈ insert p s, Gp q u) =
                Gp p + (fun u : ℝ => ∑ q ∈ s, Gp q u) := by
            funext u
            simp [Finset.sum_insert, hp]
          rw [hsumEq]
          exact (hGp p).add ih
    simpa [G] using hall Finset.univ
  have hcompEq (p : OrderedFinpartition j) (c u : ℝ) :
      qsP1Aux_qsP1LogCompTerm (K := K) c h p u =
        ((-1 : ℂ) ^ j) * qsP1Aux_qsP1LogTerm (K := K) c p.length h u := by
    simp only [qsP1Aux_qsP1LogCompTerm]
    rw [hprod]
    simp [qsP1Aux_qsP1LogTerm, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hsumEq (c u : ℝ) :
      ((Real.exp (-c * u) : ℝ) : ℂ) * iteratedDeriv j H u =
        ∑ p : OrderedFinpartition j, qsP1Aux_qsP1LogCompTerm (K := K) c h p u := by
    rw [hformula u]
    simp [qsP1Aux_qsP1LogCompTerm, T, H, φ, Finset.mul_sum, smul_eq_mul]
  refine ⟨G, hG, ?_⟩
  intro c hc u
  have hsumBound :
      ‖∑ p : OrderedFinpartition j, qsP1Aux_qsP1LogCompTerm (K := K) c h p u‖ ≤
        ∑ p : OrderedFinpartition j, Gp p u := by
    calc
      _ ≤ ∑ p : OrderedFinpartition j,
          ‖qsP1Aux_qsP1LogCompTerm (K := K) c h p u‖ := norm_sum_le _ _
      _ ≤ ∑ p : OrderedFinpartition j, Gp p u := by
        apply Finset.sum_le_sum
        intro p hp
        calc
          ‖qsP1Aux_qsP1LogCompTerm (K := K) c h p u‖ =
              ‖(-1 : ℂ) ^ j‖ * ‖qsP1Aux_qsP1LogTerm (K := K) c p.length h u‖ := by
            rw [hcompEq, norm_mul]
          _ = ‖qsP1Aux_qsP1LogTerm (K := K) c p.length h u‖ := by simp
          _ ≤ Gp p u := hGp_bound p c hc u
  calc
    _ = ‖∑ p : OrderedFinpartition j, qsP1Aux_qsP1LogCompTerm (K := K) c h p u‖ := by
      rw [hsumEq c u]
    _ ≤ G u := by simpa [G] using hsumBound



end ArtinPrimitiveRoots.A2

end
