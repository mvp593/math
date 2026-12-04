import ArtinPrimitiveRoots.Theta.LocalWhitPart005

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_wh_ball_indicator_factor (A : AddCharData F) (μ : LocHaar v)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Λ : (v.adicCompletion F → V) →ₗ[ℂ] ℂ)
    (hΛ : ∀ φ : v.adicCompletion F → V, IsLocallyConstant φ → HasCompactSupport φ →
      ∀ t, Λ (fun x => φ (x + t)) = A.ψ v t * Λ φ)
    (c : V →ₗ[ℂ] ℂ)
    (hc : ∀ x, c x = Λ ((v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator
      (fun _ => x))) (m : ℕ) (x : V) :
    Λ ((ball v (m : ℤ)).indicator (fun _ => x)) =
      c (((μ.μ.real (ball v (m : ℤ)) : ℝ) : ℂ) • x) := by
  classical
  let K := v.adicCompletion F
  let O : Set K := v.adicCompletionIntegers F
  let B : Set K := ball v (m : ℤ)
  let EB : V → K → V := fun y => B.indicator (fun _ => y)
  let EO : V → K → V := fun y => O.indicator (fun _ => y)
  have hOopen : IsOpen O := by
    change IsOpen (v.adicCompletionIntegers F : Set K)
    exact Valued.isOpen_valuationSubring K
  have hOcompact : IsCompact O := localWhitAux_wh_adicIntegers_compact (v := v)
  have hOclopen : IsClopen O := ⟨hOcompact.isClosed, hOopen⟩
  have hOlc (y : V) : IsLocallyConstant (EO y) :=
    localWhitAux_wh_indicator_isLocallyConstant O hOclopen y
  have hOcs (y : V) : HasCompactSupport (EO y) :=
    localWhitAux_wh_indicator_hasCompactSupport O hOcompact y
  have hBloc : IsClopen B :=
    ⟨(localWhitAux_wh_ball_compact (v := v) m).isClosed, localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)⟩
  have hBlc (y : V) : IsLocallyConstant (EB y) :=
    localWhitAux_wh_indicator_isLocallyConstant B hBloc y
  have hBcs (y : V) : HasCompactSupport (EB y) :=
    localWhitAux_wh_indicator_hasCompactSupport B (localWhitAux_wh_ball_compact (v := v) m) y
  have hEOinv (y t : K) (ht : t ∈ B) : EO x (y + t) = EO x y := by
    have htO : t ∈ O := localWhitAux_wh_ball_subset_integers (v := v) m ht
    have htVal : Valued.v t ≤ 1 := by
      change t ∈ v.adicCompletionIntegers F at htO
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at htO
      exact htO
    by_cases hy : y ∈ O
    · have hyt : y + t ∈ O := by
        have hyVal : Valued.v y ≤ 1 := by
          change y ∈ v.adicCompletionIntegers F at hy
          rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hy
          exact hy
        have hytVal : Valued.v (y + t) ≤ 1 := Valued.v.map_add_le hyVal htVal
        change y + t ∈ v.adicCompletionIntegers F
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        exact hytVal
      simp [EO, Set.indicator, hy, hyt]
    · have hyt : y + t ∉ O := by
        intro hyt
        apply hy
        have hytVal : Valued.v (y + t) ≤ 1 := by
          change y + t ∈ v.adicCompletionIntegers F at hyt
          rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hyt
          exact hyt
        have hnegVal : Valued.v (-t) ≤ 1 := by simpa using htVal
        have hyVal : Valued.v y ≤ 1 := by
          calc
            Valued.v y = Valued.v ((y + t) + (-t)) := by congr 1 <;> abel
            _ ≤ 1 := Valued.v.map_add_le hytVal hnegVal
        change y ∈ v.adicCompletionIntegers F
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        exact hyVal
      simp [EO, Set.indicator, hy, hyt]
  obtain ⟨s, rep, hrepSupport, hrep, hEOsum⟩ :=
    localWhitAux_wh_invariant_compact_support_coset_sum (EO x) m (hEOinv) (hOcs x)
  have htsub : tsupport (EO x) ⊆ O := by
    change closure (Function.support (EO x)) ⊆ O
    apply closure_minimal
    · exact Set.support_indicator_subset
    · exact hOcompact.isClosed
  have hrepO (q : {q // q ∈ s}) : rep q ∈ O := htsub (hrepSupport q)
  have hEOrep (q : {q // q ∈ s}) : EO x (rep q) = x := by
    simp [EO, Set.indicator, hrepO q]
  let C : {q // q ∈ s} → K → V := fun q t => EB x (t - rep q)
  have hEOdecomp : EO x = ∑ q : {q // q ∈ s}, C q := by
    funext t
    rw [Finset.sum_apply]
    rw [hEOsum t]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [hEOrep q, Set.indicator]
    change (if t - rep q ∈ ball v (m : ℤ) then x else 0) =
      (if t - rep q ∈ ball v (m : ℤ) then x else 0)
    rfl
  have hψrep (q : {q // q ∈ s}) : A.ψ v (-rep q) = 1 := by
    apply A.integral
    change -rep q ∈ v.adicCompletionIntegers F
    exact (v.adicCompletionIntegers F).neg_mem (rep q) (hrepO q)
  have hΛC (q : {q // q ∈ s}) : Λ (C q) = Λ (EB x) := by
    have h := hΛ (EB x) (hBlc x) (hBcs x) (-rep q)
    rw [hψrep q, one_mul] at h
    simpa [C, EB, sub_eq_add_neg] using h
  have hΛO : c x =
      (Fintype.card {q // q ∈ s} : ℂ) * Λ (EB x) := by
    calc
      c x = Λ (EO x) := hc x
      _ = Λ (∑ q : {q // q ∈ s}, C q) := by rw [hEOdecomp]
      _ = ∑ q : {q // q ∈ s}, Λ (C q) := by
        exact map_sum Λ (fun q => C q) Finset.univ
      _ = (Fintype.card {q // q ∈ s} : ℂ) * Λ (EB x) := by simp [hΛC]
  have hweighted : (fun t => A.ψ v (-t) • EO x t) =
      fun t => ∑ q : {q // q ∈ s}, A.ψ v (-t) • C q t := by
    funext t
    rw [hEOdecomp]
    rw [Finset.sum_apply]
    exact Finset.smul_sum (s := Finset.univ) (f := fun q => C q t)
  have hGint (q : {q // q ∈ s}) :
      Integrable (fun t => A.ψ v (-t) • C q t) μ.μ := by
    change Integrable (fun t => A.ψ v (-t) • EB x (t - rep q)) μ.μ
    rw [localWhitAux_wh_ball_coset_integrand_eq_indicator A m (rep q) x]
    exact localWhitAux_wh_indicator_integrable _ (localWhitAux_wh_ball_coset_isCompact (v := v) m (rep q)) _
  have hGval (q : {q // q ∈ s}) :
      ∫ t, A.ψ v (-t) • C q t ∂μ.μ = μ.μ.real B • x := by
    change ∫ t, A.ψ v (-t) • EB x (t - rep q) ∂μ.μ = _
    rw [localWhitAux_wh_translated_ball_weighted_indicator_integral A μ m (rep q) x, hψrep q]
    simp [B]
  have hIntO : x =
      (∑ q : {q // q ∈ s}, μ.μ.real B • x) := by
    calc
      x = ∫ t, A.ψ v (-t) • EO x t ∂μ.μ :=
        (localWhitAux_wh_integer_weighted_indicator_integral A μ x).symm
      _ = ∫ t, (∑ q : {q // q ∈ s}, A.ψ v (-t) • C q t) ∂μ.μ := by rw [hweighted]
      _ = ∑ q : {q // q ∈ s}, ∫ t, A.ψ v (-t) • C q t ∂μ.μ := by
        simpa using (MeasureTheory.integral_finsetSum (s := Finset.univ)
          (fun q _ => hGint q))
      _ = ∑ q : {q // q ∈ s}, μ.μ.real B • x := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hGval q
  by_cases hx : x = 0
  · subst x
    have hEB0 : (ball v (m : ℤ)).indicator (fun _ => (0 : V)) = 0 := by
      funext t
      by_cases ht : t ∈ ball v (m : ℤ) <;> simp [Set.indicator, ht]
    rw [hEB0, map_zero]
    simp
  · have hIntConst : x =
        (Fintype.card {q // q ∈ s} : ℝ) • (μ.μ.real B • x) := by
      calc
        x = ∑ q : {q // q ∈ s}, μ.μ.real B • x := hIntO
        _ = (Fintype.card {q // q ∈ s} : ℝ) • (μ.μ.real B • x) := by
          rw [Finset.sum_const, Finset.card_univ]
          exact (Nat.cast_smul_eq_nsmul ℝ (Fintype.card {q // q ∈ s})
            (μ.μ.real B • x)).symm
    have hsmul :
        ((Fintype.card {q // q ∈ s} : ℝ) * μ.μ.real B - 1) • x = 0 := by
      rw [sub_smul]
      have hscaled :
          ((Fintype.card {q // q ∈ s} : ℝ) * μ.μ.real B) • x = x := by
        simpa only [← smul_smul] using hIntConst.symm
      rw [hscaled]
      simp
    have hscale : (Fintype.card {q // q ∈ s} : ℝ) * μ.μ.real B = 1 := by
      rcases smul_eq_zero.mp hsmul with hz | hx0
      · linarith
      · exact (hx hx0).elim
    have hscaleC : (Fintype.card {q // q ∈ s} : ℂ) * (μ.μ.real B : ℂ) = 1 := by
      exact_mod_cast hscale
    have hcoeff : (1 : ℂ) = (μ.μ.real B : ℂ) * (Fintype.card {q // q ∈ s} : ℂ) := by
      calc
        1 = (Fintype.card {q // q ∈ s} : ℂ) * (μ.μ.real B : ℂ) := hscaleC.symm
        _ = (μ.μ.real B : ℂ) * (Fintype.card {q // q ∈ s} : ℂ) := by ring
    calc
      Λ (EB x) = 1 * Λ (EB x) := by simp
      _ = (μ.μ.real B : ℂ) *
          ((Fintype.card {q // q ∈ s} : ℂ) * Λ (EB x)) := by
        calc
          1 * Λ (EB x) =
              ((μ.μ.real B : ℂ) * (Fintype.card {q // q ∈ s} : ℂ)) * Λ (EB x) := by
                rw [hcoeff]
          _ = (μ.μ.real B : ℂ) *
              ((Fintype.card {q // q ∈ s} : ℂ) * Λ (EB x)) := by ring
      _ = (μ.μ.real B : ℂ) * c x := by rw [hΛO]
      _ = c ((μ.μ.real B : ℂ) • x) := (map_smul c _ _).symm


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
