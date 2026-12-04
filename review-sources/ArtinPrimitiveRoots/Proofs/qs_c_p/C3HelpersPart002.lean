import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart001


/-!
Local cutoff facts for the C3 remainder estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain
open ClassFieldTheory

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.qs_c_p

open ArtinPrimitiveRoots.A2

/-- Reindex the divisors of three pairwise-coprime ideals by their three factors. -/
theorem qs_c3_divisor_sum_reindex₃ {K : Type} [Field K] [NumberField K]
    {I J L : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hL : L ≠ ⊥)
    (hIJ : IsCoprime I J) (hIL : IsCoprime I L) (hJL : IsCoprime J L)
    {A : Type*} [AddCommMonoid A] (f : Ideal (𝓞 K) → A) :
    (∑ e ∈ qsDivisors (I * (J * L)), f e) =
      ∑ eI ∈ qsDivisors I, ∑ eJ ∈ qsDivisors J, ∑ eL ∈ qsDivisors L,
        f (eI * (eJ * eL)) := by
  calc
    _ = ∑ eI ∈ qsDivisors I, ∑ eJL ∈ qsDivisors (J * L), f (eI * eJL) :=
      qs_c3_divisor_sum_reindex hI (mul_ne_zero hJ hL)
        (IsCoprime.mul_right hIJ hIL)
        (fun e => f e)
    _ = ∑ eI ∈ qsDivisors I, ∑ eJ ∈ qsDivisors J, ∑ eL ∈ qsDivisors L,
          f (eI * (eJ * eL)) := by
      apply Finset.sum_congr rfl
      intro eI heI
      exact qs_c3_divisor_sum_reindex hJ hL hJL (fun e => f (eI * e))

/-- The ideal Möbius weight splits across the three coprime squarefree factors. -/
theorem qs_c3_qsMu_factor_three {K : Type} [Field K] [NumberField K]
    {q c d eq ec ed : Ideal (𝓞 K)}
    (hq : Squarefree q) (hc : Squarefree c) (hd : Squarefree d)
    (hqc : IsCoprime q c) (hqd : IsCoprime q d) (hcd : IsCoprime c d)
    (heq : eq ∈ qsDivisors q) (hec : ec ∈ qsDivisors c) (hed : ed ∈ qsDivisors d) :
    qsMu (eq * (ec * ed)) = qsMu eq * qsMu (ec * ed) := by
  have heqDvd := (QSC2.mem_qsDivisors hq.ne_zero).1 heq
  have hecDvd := (QSC2.mem_qsDivisors hc.ne_zero).1 hec
  have hedDvd := (QSC2.mem_qsDivisors hd.ne_zero).1 hed
  have heqSq : Squarefree eq := Squarefree.squarefree_of_dvd heqDvd hq
  have hecSq : Squarefree ec := Squarefree.squarefree_of_dvd hecDvd hc
  have hedSq : Squarefree ed := Squarefree.squarefree_of_dvd hedDvd hd
  have heqec : IsCoprime eq ec := qs_c3_isCoprime_of_dvd hqc heqDvd hecDvd
  have heqed : IsCoprime eq ed := qs_c3_isCoprime_of_dvd hqd heqDvd hedDvd
  have heced : IsCoprime ec ed := qs_c3_isCoprime_of_dvd hcd hecDvd hedDvd
  have hec_ed_sq : Squarefree (ec * ed) :=
    squarefree_mul_iff.mpr ⟨heced.isRelPrime, hecSq, hedSq⟩
  have heq_eced : IsCoprime eq (ec * ed) := IsCoprime.mul_right heqec heqed
  exact qs_c3_qsMu_mul_of_squarefree heqSq hec_ed_sq heq_eced

/-- Expand one original zero-residue kernel across the coprime q/c/d divisor factors. -/
theorem qs_c3_orig_res_expand {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] {m : ClassFieldTheory.RayClassModulus K}
    {qS : Ideal (𝓞 K)} (F : QSFamily m qS) (W : ℝ → ℝ)
    (M κ Λ : ℝ) (q c d : Ideal (𝓞 K))
    (hq : Squarefree q) (hc : QSAdm m qS c) (hd : QSAdm m qS d)
    (hqc : IsCoprime c q) (hqd : IsCoprime d q) (hcd : IsCoprime c d)
    (hΛ : 0 < Λ) (hM : 0 < M) :
    qsOrigKernel (qsInnerRes K) F W M κ Λ q c d =
      qsResidueZero K (fun y => (W (y ^ 2) : ℂ)) *
        ∑ a ∈ qsSqfUpTo κ q,
          (qsPairChar F c d).idealValue a *
            ∑ eq ∈ qsDivisors q,
              ∑ ec ∈ qsDivisors c,
                ∑ ed ∈ qsDivisors d,
                  ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
                    (if qsN eq * qsN (ec * ed) ≤
                        Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
  classical
  let Wsq : ℝ → ℂ := fun y => (W (y ^ 2) : ℂ)
  let ψ := qsPairChar F c d
  have hqc' : IsCoprime q c := hqc.symm
  have hq0 : q ≠ ⊥ := hq.ne_zero
  have hc0 : c ≠ ⊥ := QSC2.ne_bot_of_QSAdm hc
  have hd0 : d ≠ ⊥ := QSC2.ne_bot_of_QSAdm hd
  have hcd0 : c * d ≠ ⊥ := mul_ne_zero hc0 hd0
  have hqcd : IsCoprime q (c * d) := IsCoprime.mul_right hqc' hqd.symm
  have hcd' : IsCoprime c d := hcd
  unfold qsOrigKernel
  simp only [qsInnerRes, Wsq]
  have hdivReindex (a : Ideal (𝓞 K)) :
      (∑ e ∈ (qsDivisors (q * (c * d))).filter
          (fun e => qsN e ≤ Λ * Real.sqrt (M / qsN a)), (qsMu e : ℂ)) =
        ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
          ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
            (if qsN eq * qsN (ec * ed) ≤
                Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
    rw [Finset.sum_filter]
    rw [qs_c3_divisor_sum_reindex₃ hq0 hc0 hd0 hqc' hqd.symm hcd'
      (fun e => if qsN e ≤ Λ * Real.sqrt (M / qsN a) then (qsMu e : ℂ) else 0)]
    simp_rw [QSC2.qsN_mul]
    apply Finset.sum_congr rfl
    intro eq heq
    apply Finset.sum_congr rfl
    intro ec hec
    apply Finset.sum_congr rfl
    intro ed hed
    have hmu := qs_c3_qsMu_factor_three hq hc.1 hd.1 hqc' hqd.symm hcd' heq hec hed
    simp only [hmu, Int.cast_mul]
    by_cases hcut : qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) <;>
      simp [hcut]
  have hrows :
      (∑ a ∈ qsSqfUpTo κ q,
        ψ.idealValue a *
          ∑ e ∈ (qsDivisors (q * (c * d))).filter
            (fun e => qsN e ≤ Λ * Real.sqrt (M / qsN a)), (qsMu e : ℂ)) =
      ∑ a ∈ qsSqfUpTo κ q,
        ψ.idealValue a *
          ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
            ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
              (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hdivReindex a]
  calc
    _ = ∑ a ∈ qsSqfUpTo κ q,
          (qsResidueZero K Wsq) *
            (ψ.idealValue a *
              ∑ e ∈ (qsDivisors (q * (c * d))).filter
                (fun e => qsN e ≤ Λ * Real.sqrt (M / qsN a)), (qsMu e : ℂ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = (qsResidueZero K Wsq) *
          ∑ a ∈ qsSqfUpTo κ q,
            ψ.idealValue a *
              ∑ e ∈ (qsDivisors (q * (c * d))).filter
                (fun e => qsN e ≤ Λ * Real.sqrt (M / qsN a)), (qsMu e : ℂ) :=
      (Finset.mul_sum _ _ _).symm
    _ = (qsResidueZero K Wsq) *
          ∑ a ∈ qsSqfUpTo κ q,
            ψ.idealValue a *
              ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
                ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
                  (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
      rw [hrows]
    _ = _ := by rfl

/-- Expand the original residue kernel and partition its rows and both column divisors
into dyads. -/

def qsC3RowTwist {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (a : Ideal (𝓞 K)) : ℂ :=
  (F.character ⊤).idealValue a * conj ((F.character ⊤).idealValue a)

/-- On admissible rows, the pair character is the product of the two column characters
multiplied by a bounded diagonal row twist. -/
theorem qs_c3_pairValue_row {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    {a c d : Ideal (𝓞 K)} (ha : QSAdm m qS a) (hc : QSAdm m qS c)
    (hd : QSAdm m qS d) (hcd : IsCoprime c d) :
    (qsPairChar F c d).idealValue a =
      qsC3RowTwist F a * (F.character c).idealValue a * (F.character d).idealValue a := by
  have htop := qs_c2b_top_admissible (m := m) (qS := qS)
  have htc : IsCoprime (⊤ : Ideal (𝓞 K)) c := by
    rw [Ideal.isCoprime_iff_sup_eq]
    simp
  have htd : IsCoprime (⊤ : Ideal (𝓞 K)) d := by
    rw [Ideal.isCoprime_iff_sup_eq]
    simp
  have hmulC := qs_family_mul_S0 F hrf ⊤ c htop hc htc a ha.2.1 ha.2.2
  have hmulD := qs_family_mul_S0 F hrf ⊤ d htop hd htd a ha.2.1 ha.2.2
  have hpair := qs_gcd_pair_identity_S0 F hrf ⊤ c d htop hc hd htc htd hcd a ha.2.1 ha.2.2
  have hacTop : IsCoprime a (⊤ : Ideal (𝓞 K)) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    simp
  have hpair' : (F.character (⊤ * c)).idealValue a *
      conj ((F.character (⊤ * d)).idealValue a) = (qsPairChar F c d).idealValue a := by
    simpa [hacTop] using hpair
  rw [hmulC, hmulD] at hpair'
  dsimp [qsC3RowTwist]
  calc
    (qsPairChar F c d).idealValue a =
        (F.character ⊤).idealValue a * conj ((F.character ⊤).idealValue a) *
          (F.character c).idealValue a * (F.character d).idealValue a := by
          rw [← hpair']
          simp only [map_mul]
          rw [qs_c2b_char_conj_eq F hd a]
          ring
    _ = _ := by ring

theorem qs_c3_rowTwist_norm_le {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) : ∀ a, ‖qsC3RowTwist F a‖ ≤ 1 := by
  intro a
  rw [qsC3RowTwist, norm_mul, Complex.norm_conj]
  have hnorm := QSC2.norm_idealValue_le_one F (qs_c2b_top_admissible (m := m) (qS := qS)) a
  simpa using mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one



end ArtinPrimitiveRoots.Proofs.qs_c_p
