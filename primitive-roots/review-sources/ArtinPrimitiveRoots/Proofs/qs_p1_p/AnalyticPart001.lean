import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-POISSON».RootNumber
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-POISSON».P0
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-MATRIX».M1
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.CauchyIntegral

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

theorem qsP1Aux_qs_p1_norm_multiset_map_prod_le_one {α : Type} (s : Multiset α)
    (f : α → ℂ) (hf : ∀ x, x ∈ s → ‖f x‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _) <|
        ih (fun x hx => hf x (Multiset.mem_cons_of_mem hx))

theorem qsP1Aux_qs_p1_idealValue_norm_le_one
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (hsq : χ ^ 2 = 1)
    (I : Ideal (𝓞 K)) : ‖χ.idealValue I‖ ≤ 1 := by
  classical
  have hχ : ∀ x : IdeleClassGroup (𝓞 K) K,
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
    intro x
    have hpow : (χ x : ℂˣ) ^ 2 = 1 := by
      have h := congrArg (fun ψ : ArtinPrimitiveRoots.A1.HeckeChar K => ψ x) hsq
      simpa using h
    have hval : (((χ x : ℂˣ) : ℂ) ^ 2) = 1 := congrArg Units.val hpow
    have hnorm : ‖((χ x : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, hval]
      norm_num
    nlinarith [norm_nonneg (((χ x : ℂˣ) : ℂ))]
  have hprime (v : ArtinPrimitiveRoots.A1.FinPlace K) :
      ‖χ.primeValue v‖ ≤ 1 := by
    unfold ArtinPrimitiveRoots.A1.HeckeChar.primeValue
    split_ifs with hv
    · have hχ' := hχ (IdeleClassGroup.ofAdicCompletion
        (𝓞 K) K v (ArtinPrimitiveRoots.A1.toLoc v
          (Units.mk0 (ArtinPrimitiveRoots.A1.unif v)
            (ArtinPrimitiveRoots.A1.unif_ne_zero v))))
      exact le_of_eq (by simpa [ArtinPrimitiveRoots.A1.HeckeChar.loc] using hχ')
    · simp
  unfold ArtinPrimitiveRoots.A1.HeckeChar.idealValue
  apply qsP1Aux_qs_p1_norm_multiset_map_prod_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using hprime ⟨P, h.1, h.2⟩
  · simp [h]

/-- The transformed ideal series in the frozen P1 statement is absolutely summable. -/
theorem qs_p1_dual_summable [IsTotallyComplex K]
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (f : Ideal (𝓞 K))
    (hf : IsPrimitiveConductor χ f) (hsq : χ ^ 2 = 1) (hne : χ ≠ 1)
    (hinf : ∀ w : InfinitePlace K, ∀ u : w.Completionˣ, χ.locInf w u = 1)
    (h : ℝ → ℂ) (hh : IsQSWeight h) (X : ℝ) (hX : 0 < X) :
    Summable (fun a : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
      ‖χ.idealValue a.1 * qsTransform K h
        (X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ))‖) := by
  have hf0 : f ≠ ⊥ := hf.1
  have hNf0 : Ideal.absNorm f ≠ 0 := by
    intro hN
    exact hf0 (Ideal.absNorm_eq_zero_iff.mp hN)
  have hNf : 0 < (Ideal.absNorm f : ℝ) := Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hNf0)
  let c : ℝ := X / (Ideal.absNorm f : ℝ)
  have hc : 0 < c := div_pos hX hNf
  obtain ⟨_, ⟨C, hC, hbound⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh 2 0 2 (by norm_num)
  let D : ℝ := C * c ^ (-2 : ℝ)
  have hD : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg (le_of_lt hc) _)
  let g : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ := fun a =>
    D * ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) 2 a.1
  have hg : Summable g := by
    have hs : Summable (fun I : Ideal (𝓞 K) =>
        ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) 2 I) :=
      ArtinPrimitiveRoots.Hecke.summable_idealNormRpow (K := K) (by norm_num)
    exact (hs.mul_left D).subtype (fun I : Ideal (𝓞 K) => I ≠ ⊥)
  apply Summable.of_norm_bounded hg
  intro a
  have hNa0 : Ideal.absNorm a.1 ≠ 0 := by
    intro hN
    exact a.2 (Ideal.absNorm_eq_zero_iff.mp hN)
  have hn : 0 < (Ideal.absNorm a.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hNa0)
  have hx : 0 < X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ) :=
    div_pos (mul_pos hX hn) hNf
  have hxform : X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ) =
      c * (Ideal.absNorm a.1 : ℝ) := by
    dsimp [c]
    ring
  have hscale :
      (X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ)) ^ (-2 : ℝ) =
        c ^ (-2 : ℝ) * (Ideal.absNorm a.1 : ℝ) ^ (-2 : ℝ) := by
    rw [hxform, Real.mul_rpow (le_of_lt hc) (le_of_lt hn)]
  have hT : ‖qsTransform K h
      (X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ))‖ ≤
        C * (X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ)) ^ (-2 : ℝ) := by
    rcases le_total (X * (Ideal.absNorm a.1 : ℝ) / (Ideal.absNorm f : ℝ)) 1 with hsmall | hlarge
    · simpa [iteratedDeriv_zero] using (hbound _ hx).1 hsmall
    · simpa [iteratedDeriv_zero] using (hbound _ hx).2 hlarge
  have hnormχ := qsP1Aux_qs_p1_idealValue_norm_le_one χ hsq a.1
  rw [norm_mul]
  have hT' := hT
  rw [hscale] at hT'
  have hmul := mul_le_mul hnormχ hT' (norm_nonneg _)
    (show 0 ≤ (1 : ℝ) by norm_num)
  have hterm : ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (K := K) 2 a.1 =
      (Ideal.absNorm a.1 : ℝ) ^ (-2 : ℝ) := by
    simp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm, hNa0,
      Real.rpow_neg (Nat.cast_nonneg _)]
  simpa [g, D, hterm, mul_assoc] using hmul

theorem qsP1Aux_qs_p1_integrable_of_tails {f : ℝ → ℂ} (hcont : Continuous f)
    (A B b : ℝ) (hAB : A ≤ B) (hb : 0 < b)
    (hleft : ∀ x, x < A → f x = 0)
    (hright : ∃ c : ℂ, ∀ x, B < x → f x = c * ((Real.exp (-b * x) : ℝ) : ℂ)) :
    Integrable f := by
  rcases hright with ⟨c, hright⟩
  have hleftI : IntegrableOn f (Set.Iio A) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Iio A) := integrableOn_zero
    apply hz.congr_fun
    · intro x hx
      exact (hleft x hx).symm
    · exact measurableSet_Iio
  have hmidI : IntegrableOn f (Set.Icc A B) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hleftMid : IntegrableOn f (Set.Iic B) := by
    have hdecomp : Set.Iic B = Set.Iio A ∪ Set.Icc A B := by
      ext x
      simp only [Set.mem_Iic, Set.mem_Iio, Set.mem_Icc, Set.mem_union]
      constructor
      · intro hx
        by_cases hxa : x < A
        · exact Or.inl hxa
        · right
          constructor
          · exact le_of_not_gt hxa
          · exact hx
      · rintro (hx | ⟨_, hx⟩)
        · exact (lt_of_lt_of_le hx hAB).le
        · exact hx
    rw [hdecomp, integrableOn_union]
    exact ⟨hleftI, hmidI⟩
  have hexpI : IntegrableOn (fun x : ℝ => Real.exp (-b * x)) (Set.Ioi B) :=
    integrableOn_exp_mul_Ioi (by linarith) B
  have hrightI : IntegrableOn f (Set.Ioi B) := by
    have hbase : IntegrableOn (fun x : ℝ => c * ((Real.exp (-b * x) : ℝ) : ℂ))
        (Set.Ioi B) := by
      have hsmul : IntegrableOn (fun x : ℝ => (Real.exp (-b * x)) • c) (Set.Ioi B) :=
        hexpI.smul_const c
      simpa [smul_eq_mul, mul_comm] using hsmul
    apply hbase.congr_fun
    · intro x hx
      exact (hright x hx).symm
    · exact measurableSet_Ioi
  have huniv : Set.univ = Set.Iic B ∪ Set.Ioi B := by
    ext x
    simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    exact le_or_gt x B
  rw [← integrableOn_univ, huniv, integrableOn_union]
  exact ⟨hleftMid, hrightI⟩

theorem qsP1Aux_qs_p1_integrable_of_exponential_tails {f : ℝ → ℂ}
    (hcont : Continuous f) (A B a b Cleft Cright : ℝ)
    (hAB : A ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hCleft : 0 ≤ Cleft) (hCright : 0 ≤ Cright)
    (hleft : ∀ x, x < A → ‖f x‖ ≤ Cleft * Real.exp (a * x))
    (hright : ∀ x, B < x → ‖f x‖ ≤ Cright * Real.exp (-b * x)) : Integrable f := by
  have hleftExp : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Iio A) := by
    exact (integrableOn_exp_mul_Iic ha A).mono_set Set.Iio_subset_Iic_self
  have hleftMajor : IntegrableOn
      (fun x : ℝ => Cleft * Real.exp (a * x)) (Set.Iio A) := by
    change Integrable (fun x : ℝ => Cleft * Real.exp (a * x))
      (volume.restrict (Set.Iio A))
    exact hleftExp.const_mul Cleft
  have hleftI : IntegrableOn f (Set.Iio A) := by
    change Integrable f (volume.restrict (Set.Iio A))
    change Integrable (fun x : ℝ => Cleft * Real.exp (a * x))
      (volume.restrict (Set.Iio A)) at hleftMajor
    refine hleftMajor.mono' (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact hleft x hx
  have hmidI : IntegrableOn f (Set.Icc A B) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hleftMid : IntegrableOn f (Set.Iic B) := by
    have hdecomp : Set.Iic B = Set.Iio A ∪ Set.Icc A B := by
      ext x
      simp only [Set.mem_Iic, Set.mem_Iio, Set.mem_Icc, Set.mem_union]
      constructor
      · intro hx
        by_cases hxa : x < A
        · exact Or.inl hxa
        · right
          exact ⟨le_of_not_gt hxa, hx⟩
      · rintro (hx | ⟨_, hx⟩)
        · exact (lt_of_lt_of_le hx hAB).le
        · exact hx
    rw [hdecomp, integrableOn_union]
    exact ⟨hleftI, hmidI⟩
  have hrightExp : IntegrableOn (fun x : ℝ => Real.exp (-b * x)) (Set.Ioi B) :=
    integrableOn_exp_mul_Ioi (by linarith) B
  have hrightMajor : IntegrableOn
      (fun x : ℝ => Cright * Real.exp (-b * x)) (Set.Ioi B) := by
    change Integrable (fun x : ℝ => Cright * Real.exp (-b * x))
      (volume.restrict (Set.Ioi B))
    exact hrightExp.const_mul Cright
  have hrightI : IntegrableOn f (Set.Ioi B) := by
    change Integrable f (volume.restrict (Set.Ioi B))
    change Integrable (fun x : ℝ => Cright * Real.exp (-b * x))
      (volume.restrict (Set.Ioi B)) at hrightMajor
    refine hrightMajor.mono' (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hright x hx
  have huniv : Set.univ = Set.Iic B ∪ Set.Ioi B := by
    ext x
    simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    exact le_or_gt x B
  rw [← integrableOn_univ, huniv, integrableOn_union]
  exact ⟨hleftMid, hrightI⟩



end ArtinPrimitiveRoots.A2

end
