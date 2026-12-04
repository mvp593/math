import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart003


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

theorem qs_c3_orig_res_shell_expand {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] {m : ClassFieldTheory.RayClassModulus K}
    {qS : Ideal (𝓞 K)} (F : QSFamily m qS) (W : ℝ → ℝ)
    (M κ Λ n : ℝ) (q c d : Ideal (𝓞 K))
    (hq : Squarefree q) (hc : QSAdm m qS c) (hd : QSAdm m qS d)
    (hqc : IsCoprime c q) (hqd : IsCoprime d q) (hcd : IsCoprime c d)
    (hcn : qsN c ≤ 2 * n) (hdn : qsN d ≤ 2 * n)
    (hΛ : 0 < Λ) (hM : 0 < M) :
    qsOrigKernel (qsInnerRes K) F W M κ Λ q c d =
      qsResidueZero K (fun y => (W (y ^ 2) : ℂ)) *
        ∑ eq ∈ qsDivisors q,
          (qsMu eq : ℂ) *
            ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
              ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  ∑ ec ∈ (qsDivisors c).filter (fun ec =>
                    (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
                    ∑ ed ∈ (qsDivisors d).filter (fun ed =>
                      (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
                      ∑ a ∈ (qsSqfUpTo κ q).filter (fun a =>
                        (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
                        (qsPairChar F c d).idealValue a * (qsMu (ec * ed) : ℂ) *
                          (if qsN eq * qsN (ec * ed) ≤
                              Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
  classical
  let ψ := qsPairChar F c d
  let rows := qsSqfUpTo κ q
  have hq0 : q ≠ ⊥ := hq.ne_zero
  have hc0 : c ≠ ⊥ := QSC2.ne_bot_of_QSAdm hc
  have hd0 : d ≠ ⊥ := QSC2.ne_bot_of_QSAdm hd
  have hrowSize : ∀ a ∈ rows,
      1 ≤ Ideal.absNorm a ∧ Ideal.absNorm a ≤ ⌊κ⌋₊ := by
    intro a ha
    change a ∈ qsSqfUpTo κ q at ha
    have hnorm : Ideal.absNorm a ≠ 0 := by
      intro hz
      have ha' := ha
      simp only [qsSqfUpTo, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at ha'
      rcases ha' with ⟨_, ⟨ha0, _, _, _⟩⟩
      exact ha0 (Ideal.absNorm_eq_zero_iff.mp hz)
    exact ⟨Nat.one_le_iff_ne_zero.mpr hnorm,
      qs_c3_sqfUpTo_norm_le_nat ha⟩
  have hdivC : ∀ e ∈ qsDivisors c,
      1 ≤ Ideal.absNorm e ∧ Ideal.absNorm e ≤ ⌊2 * n⌋₊ := by
    intro e he
    have he0 : e ≠ ⊥ := by
      intro hz
      subst e
      have hdiv := (QSC2.mem_qsDivisors hc0).1 he
      exact hc0 (bot_unique (Ideal.le_of_dvd hdiv))
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (by
        intro hz
        exact he0 (Ideal.absNorm_eq_zero_iff.mp hz))
    · apply Nat.le_floor
      exact (qs_c3_divisor_norm_le_of_col hc he).trans hcn
  have hdivD : ∀ e ∈ qsDivisors d,
      1 ≤ Ideal.absNorm e ∧ Ideal.absNorm e ≤ ⌊2 * n⌋₊ := by
    intro e he
    have he0 : e ≠ ⊥ := by
      intro hz
      subst e
      have hdiv := (QSC2.mem_qsDivisors hd0).1 he
      exact hd0 (bot_unique (Ideal.le_of_dvd hdiv))
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (by
        intro hz
        exact he0 (Ideal.absNorm_eq_zero_iff.mp hz))
    · apply Nat.le_floor
      exact (qs_c3_divisor_norm_le_of_col hd he).trans hdn
  have hexp := qs_c3_orig_res_expand F W M κ Λ q c d hq hc hd hqc hqd hcd hΛ hM
  have hcomm :
      (∑ a ∈ rows, ψ.idealValue a *
        ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
          ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) =
      ∑ eq ∈ qsDivisors q, ∑ a ∈ rows, ψ.idealValue a *
        ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
          ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hfixed (eq : Ideal (𝓞 K)) :
      (∑ a ∈ rows, ψ.idealValue a *
        ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
          ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) =
        (qsMu eq : ℂ) *
          ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
            ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
              ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ ec ∈ (qsDivisors c).filter (fun ec =>
                  (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
                  ∑ ed ∈ (qsDivisors d).filter (fun ed =>
                    (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
                    ∑ a ∈ rows.filter (fun a =>
                      (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
                      ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                        (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
    have hbase :
        (∑ a ∈ rows, ψ.idealValue a *
          ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
            ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
              (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) =
          (qsMu eq : ℂ) *
            ∑ a ∈ rows, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
              ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
      calc
        _ = ∑ a ∈ rows, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
              ψ.idealValue a *
                ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ) *
                  (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) := by
              simp_rw [Finset.mul_sum]
        _ = ∑ a ∈ rows, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
              (qsMu eq : ℂ) *
                (ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                  (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro ec hec
              apply Finset.sum_congr rfl
              intro ed hed
              ring
        _ = ∑ a ∈ rows, ∑ ec ∈ qsDivisors c,
              (qsMu eq : ℂ) *
                ∑ ed ∈ qsDivisors d,
                  ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                    (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro ec hec
              exact (Finset.mul_sum _ _ _).symm
        _ = ∑ a ∈ rows,
              (qsMu eq : ℂ) *
                ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
                  ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                    (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro a ha
              exact (Finset.mul_sum _ _ _).symm
        _ = (qsMu eq : ℂ) *
              ∑ a ∈ rows, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
                ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                  (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) :=
              (Finset.mul_sum _ _ _).symm
    calc
      _ = (qsMu eq : ℂ) *
            ∑ a ∈ rows, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
              ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := hbase
      _ = (qsMu eq : ℂ) *
            ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
              ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  ∑ ec ∈ (qsDivisors c).filter (fun ec =>
                    (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
                    ∑ ed ∈ (qsDivisors d).filter (fun ed =>
                      (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
                      ∑ a ∈ rows.filter (fun a =>
                        (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
                        ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                          (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
            congr 1
            simpa [qsN] using qs_c3_shell_sum₃ rows Ideal.absNorm ⌊κ⌋₊ hrowSize
              (qsDivisors c) Ideal.absNorm ⌊2 * n⌋₊ hdivC
              (qsDivisors d) Ideal.absNorm ⌊2 * n⌋₊ hdivD
              (fun a ec ed => ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0))
  rw [hexp]
  congr 1
  calc
    _ = ∑ eq ∈ qsDivisors q, ∑ a ∈ rows, ψ.idealValue a *
          ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
            ((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) *
              (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := hcomm
    _ = ∑ eq ∈ qsDivisors q, (qsMu eq : ℂ) *
          ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
            ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
              ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ ec ∈ (qsDivisors c).filter (fun ec =>
                  (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
                  ∑ ed ∈ (qsDivisors d).filter (fun ed =>
                    (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
                    ∑ a ∈ rows.filter (fun a =>
                      (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
                      ψ.idealValue a * (qsMu (ec * ed) : ℂ) *
                        (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro eq heq
      exact hfixed eq



end ArtinPrimitiveRoots.Proofs.qs_c_p
