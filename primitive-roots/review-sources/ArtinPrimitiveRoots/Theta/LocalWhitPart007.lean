import ArtinPrimitiveRoots.Theta.LocalWhitPart006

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

/-- **wh:distribution**: a `ψ`-equivariant linear functional on locally constant compactly
supported `φ : K → V` is `φ ↦ c(∫ ψ(-t) φ(t) dt)`. -/
theorem psi_equivariant_functional (A : AddCharData F) (μ : LocHaar v) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (Λ : (v.adicCompletion F → V) →ₗ[ℂ] ℂ)
    (hΛ : ∀ φ : v.adicCompletion F → V, IsLocallyConstant φ → HasCompactSupport φ →
      ∀ t, Λ (fun x => φ (x + t)) = A.ψ v t * Λ φ) :
    ∃ c : V →ₗ[ℂ] ℂ, ∀ φ : v.adicCompletion F → V, IsLocallyConstant φ → HasCompactSupport φ →
      Λ φ = c (∫ t, A.ψ v (-t) • φ t ∂μ.μ) := by
  classical
  let K := v.adicCompletion F
  let O : Set K := v.adicCompletionIntegers F
  let c : V →ₗ[ℂ] ℂ := Λ.comp (localWhitAux_wh_indicatorLinearMap O)
  have hc (x : V) : c x = Λ (O.indicator (fun _ => x)) := rfl
  refine ⟨c, ?_⟩
  intro φ hφ hcφ
  obtain ⟨m, hInv⟩ := localWhitAux_wh_locallyConstant_compactSupport_invariant (v := v) φ hφ hcφ
  obtain ⟨s, rep, hrepSupport, hrep, hcosetSum⟩ :=
    localWhitAux_wh_invariant_compact_support_coset_sum φ m hInv hcφ
  let B : Set K := ball v (m : ℤ)
  let EB : V → K → V := fun x => B.indicator (fun _ => x)
  let C : {q // q ∈ s} → K → V := fun q =>
    ({t | t - rep q ∈ B}).indicator (fun _ => φ (rep q))
  have hBclopen : IsClopen B :=
    ⟨(localWhitAux_wh_ball_compact (v := v) m).isClosed, localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)⟩
  have hBlc (x : V) : IsLocallyConstant (EB x) :=
    localWhitAux_wh_indicator_isLocallyConstant B hBclopen x
  have hBcs (x : V) : HasCompactSupport (EB x) :=
    localWhitAux_wh_indicator_hasCompactSupport B (localWhitAux_wh_ball_compact (v := v) m) x
  have hCeq (q : {q // q ∈ s}) : C q = fun t => EB (φ (rep q)) (t - rep q) := by
    funext t
    simp [C, EB, B, Set.indicator]
  have hΛC (q : {q // q ∈ s}) :
      Λ (C q) = c (∫ t, A.ψ v (-t) • C q t ∂μ.μ) := by
    let y := φ (rep q)
    have hΛshift : Λ (C q) = A.ψ v (-rep q) * Λ (EB y) := by
      have h := hΛ (EB y) (hBlc y) (hBcs y) (-rep q)
      calc
        Λ (C q) = Λ (fun t => EB y (t - rep q)) := by rw [hCeq q]
        _ = A.ψ v (-rep q) * Λ (EB y) := by
          simpa [sub_eq_add_neg] using h
    have hBall : Λ (EB y) = c (((μ.μ.real B : ℝ) : ℂ) • y) := by
      simpa [EB, B] using localWhitAux_wh_ball_indicator_factor A μ Λ hΛ c hc m y
    have hIntegral :
        ∫ t, A.ψ v (-t) • C q t ∂μ.μ =
          A.ψ v (-rep q) • (μ.μ.real B • y) := by
      rw [hCeq q]
      exact localWhitAux_wh_translated_ball_weighted_indicator_integral A μ m (rep q) y
    have hreal : μ.μ.real B • y = ((μ.μ.real B : ℝ) : ℂ) • y := by simp
    calc
      Λ (C q) = A.ψ v (-rep q) * Λ (EB y) := hΛshift
      _ = A.ψ v (-rep q) • c (((μ.μ.real B : ℝ) : ℂ) • y) := by
        rw [hBall]
        simp [smul_eq_mul]
      _ = c (A.ψ v (-rep q) • (((μ.μ.real B : ℝ) : ℂ) • y)) := by
        simpa [smul_eq_mul] using
          (map_smul c (A.ψ v (-rep q)) (((μ.μ.real B : ℝ) : ℂ) • y)).symm
      _ = c (∫ t, A.ψ v (-t) • C q t ∂μ.μ) := by
        congr 1
        rw [hIntegral, hreal]
  have hphiSum : φ = ∑ q : {q // q ∈ s}, C q := by
    funext t
    rw [Finset.sum_apply]
    rw [hcosetSum t]
  have hΛsum : Λ φ = ∑ q : {q // q ∈ s}, Λ (C q) := by
    calc
      Λ φ = Λ (∑ q : {q // q ∈ s}, C q) := by rw [hphiSum]
      _ = ∑ q : {q // q ∈ s}, Λ (C q) :=
        map_sum Λ (fun q => C q) Finset.univ
  have hweighted : (fun t => A.ψ v (-t) • φ t) =
      fun t => ∑ q : {q // q ∈ s}, A.ψ v (-t) • C q t := by
    funext t
    rw [hphiSum, Finset.sum_apply]
    exact Finset.smul_sum (s := Finset.univ) (f := fun q => C q t)
  have hGint (q : {q // q ∈ s}) :
      Integrable (fun t => A.ψ v (-t) • C q t) μ.μ := by
    rw [hCeq q, localWhitAux_wh_ball_coset_integrand_eq_indicator A m (rep q) (φ (rep q))]
    exact localWhitAux_wh_indicator_integrable _ (localWhitAux_wh_ball_coset_isCompact (v := v) m (rep q)) _
  have hIntegralSum :
      ∫ t, (∑ q : {q // q ∈ s}, A.ψ v (-t) • C q t) ∂μ.μ =
        ∑ q : {q // q ∈ s}, ∫ t, A.ψ v (-t) • C q t ∂μ.μ := by
    simpa using (MeasureTheory.integral_finsetSum (s := Finset.univ)
      (fun q _ => hGint q))
  calc
    Λ φ = ∑ q : {q // q ∈ s}, Λ (C q) := hΛsum
    _ = ∑ q : {q // q ∈ s}, c (∫ t, A.ψ v (-t) • C q t ∂μ.μ) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hΛC q
    _ = c (∑ q : {q // q ∈ s}, ∫ t, A.ψ v (-t) • C q t ∂μ.μ) :=
      (map_sum c (fun q => ∫ t, A.ψ v (-t) • C q t ∂μ.μ) Finset.univ).symm
    _ = c (∫ t, (∑ q : {q // q ∈ s}, A.ψ v (-t) • C q t) ∂μ.μ) := by
      rw [← hIntegralSum]
    _ = c (∫ t, A.ψ v (-t) • φ t ∂μ.μ) := by rw [← hweighted]

/-- **wh:small-cell**: a section vanishing at `1` is a big-cell section. -/
theorem section_eq_bigCell (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (f : L.L → T.V) (hf : IsSection L T s f) (h1 : f 1 = 0) :
    ∃ φ : v.adicCompletion F → T.V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      f = bigCell L T s φ := by
  classical
  obtain ⟨m, hm, hright⟩ := hf.2.2
  let φ : v.adicCompletion F → T.V := fun t =>
    f (L.w * L.n (Multiplicative.ofAdd t))
  have hφ : IsLocallyConstant φ := by
    simpa [φ] using localWhitAux_wh_section_bigcell_coordinate_locallyConstant L T s f hf m hm hright
  have hsupport : Function.support φ ⊆ ball v (-(m : ℤ)) := by
    intro t ht
    change φ t ≠ 0 at ht
    by_contra hout
    have hzero := localWhitAux_wh_section_bigcell_coordinate_vanishes L T s f hf h1 m hm hright t hout
    exact ht (by simpa [φ] using hzero)
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (localWhitAux_wh_ball_compact_int (v := v) (-(m : ℤ)))
      hsupport
  refine ⟨φ, hφ, hcompact, ?_⟩
  funext g
  rcases cover_bruhat L g with hbig | hsmall
  · rcases hbig with ⟨x, ζ, y, t, rfl⟩
    have hreorder :
        L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y *
            L.w * L.n (Multiplicative.ofAdd t) =
          L.n (Multiplicative.ofAdd x) * L.a y *
            (L.z ζ * (L.w * L.n (Multiplicative.ofAdd t))) := by
      calc
        _ = L.n (Multiplicative.ofAdd x) *
              (L.z ζ * L.a y) * (L.w * L.n (Multiplicative.ofAdd t)) := by group
        _ = L.n (Multiplicative.ofAdd x) *
              (L.a y * L.z ζ) * (L.w * L.n (Multiplicative.ofAdd t)) := by
                rw [L.z_central ζ (L.a y)]
        _ = _ := by group
    have hvalue :
        f (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) =
          ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
            T.σa y (f (L.z ζ * (L.w * L.n (Multiplicative.ofAdd t)))) := by
      rw [hreorder]
      exact hf.1 x y _
    calc
      f (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t)) =
          ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
        T.σa y (((ζ : ℂˣ) : ℂ) • φ t) := by
        rw [hvalue, hf.2.1 ζ (L.w * L.n (Multiplicative.ofAdd t))]
      _ = ((ζ : ℂˣ) : ℂ) •
          ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (φ t) := by
        simp [map_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc]
      _ = bigCell L T s φ
          (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
            L.n (Multiplicative.ofAdd t)) := by
        rw [bigCell_apply]
  · rcases hsmall with ⟨x, ζ, y, rfl⟩
    have hreorder :
        L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y =
          L.n (Multiplicative.ofAdd x) * L.a y * L.z ζ := by
      calc
        _ = L.n (Multiplicative.ofAdd x) * (L.z ζ * L.a y) := by group
        _ = L.n (Multiplicative.ofAdd x) * (L.a y * L.z ζ) := by
          rw [L.z_central ζ (L.a y)]
        _ = _ := by group
    have hvalue :
        f (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y) =
          ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) •
            T.σa y (f (L.z ζ)) := by
      rw [hreorder]
      exact hf.1 x y (L.z ζ)
    have hzero : f (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y) = 0 := by
      have hz : f (L.z ζ) = ((ζ : ℂˣ) : ℂ) • f 1 := by
        simpa using hf.2.1 ζ 1
      rw [hvalue, hz, h1]
      simp
    calc
      f (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y) = 0 := hzero
      _ = bigCell L T s φ (L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y) := by
        rw [bigCell_borel]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
