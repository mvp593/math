import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart008

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

theorem zeroFreeAux_rows_heckeLSeries_one_eq_dedekindZeta (s : ℂ) (hs : 1 < s.re) :
    heckeLSeries (1 : HeckeChar F) s = NumberField.dedekindZeta F s := by
  classical
  let Ideals := {I : Ideal (𝓞 F) // I ≠ ⊥}
  let norm : Ideals → ℕ := fun I => Ideal.absNorm I.1
  let fiber : ℕ → Type := fun n => {I : Ideals // norm I = n}
  have hfiberFinite (n : ℕ) : Finite (fiber n) := by
    let full : Type := {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
    letI : Finite full := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n).to_subtype
    apply Finite.of_injective (fun I : fiber n => (⟨I.1.1, I.2⟩ : full))
    intro I J h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : full => X.1) h
  letI (n : ℕ) : Fintype (fiber n) := by
    classical
    by_cases hn : n = 0
    · subst n
      letI : IsEmpty (fiber 0) := ⟨fun I => by
        have hnorm : Ideal.absNorm I.1.1 = 0 := by simpa [norm] using I.2
        exact I.1.2 (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
      exact Fintype.ofIsEmpty
    · let full : Type := {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
      letI : Fintype full := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n).fintype
      have hnot (I : Ideal (𝓞 F)) (hI : Ideal.absNorm I = n) : I ≠ ⊥ := by
        intro hbot
        apply hn
        exact (by simpa [hbot] using hI.symm)
      let e : fiber n ≃ full := {
        toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, hnot I.1 I.2⟩, by simpa [norm] using I.2⟩
        left_inv := by
          intro I
          cases I with
          | mk I hI => cases I with | mk I hI' => rfl
        right_inv := by intro I; cases I; rfl
      }
      exact Fintype.ofEquiv full e.symm
  have hFiberCard (n : ℕ) (hn : n ≠ 0) : Fintype.card (fiber n) =
      zeroFreeAux_rows_small_idealCount (F := F) n := by
    let full : Type := {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
    have hnot (I : Ideal (𝓞 F)) (hI : Ideal.absNorm I = n) : I ≠ ⊥ := by
      intro hbot
      apply hn
      exact (by simpa [hbot] using hI.symm)
    let e : fiber n ≃ full := {
      toFun := fun I => ⟨I.1.1, I.2⟩
      invFun := fun I => ⟨⟨I.1, hnot I.1 I.2⟩, by simpa [norm] using I.2⟩
      left_inv := by
        intro I
        cases I with
        | mk I hI => cases I with | mk I hI' => rfl
      right_inv := by intro I; cases I; rfl
    }
    simpa [zeroFreeAux_rows_small_idealCount, full] using (Nat.card_congr e)
  have hzero : s ≠ 0 := by
    intro hz
    have hRe := congrArg Complex.re hz
    simp at hRe
    linarith
  have hFiberSumNorm (n : ℕ) :
      (∑' I : fiber n, ‖(n : ℂ) ^ (-s)‖) =
        ‖LSeries.term (fun k => (zeroFreeAux_rows_small_idealCount (F := F) k : ℂ)) s n‖ := by
    by_cases hn : n = 0
    · subst n
      letI : IsEmpty (fiber 0) := ⟨fun I => by
        have hnorm : Ideal.absNorm I.1.1 = 0 := by simpa [norm] using I.2
        exact I.1.2 (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
      simp [LSeries.term]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hpow : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
        rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hnpos)]
        rfl
      have hrpow : (n : ℝ) ^ (-s.re) = ((n : ℝ) ^ s.re)⁻¹ :=
        Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)) s.re
      rw [tsum_fintype]
      calc
        _ = (Fintype.card (fiber n) : ℝ) * ‖(n : ℂ) ^ (-s)‖ := by simp
        _ = ‖LSeries.term (fun k => (zeroFreeAux_rows_small_idealCount (F := F) k : ℂ)) s n‖ := by
          rw [hFiberCard n hn, hpow, hrpow, LSeries.norm_term_eq]
          simp only [hn, ↓reduceIte, Complex.norm_natCast]
          rw [div_eq_mul_inv]
  have houter : Summable (fun n : ℕ => ∑' I : fiber n, ‖(n : ℂ) ^ (-s)‖) := by
    have hcoeff := (zeroFreeAux_rows_small_idealCount_summable (F := F) (s := s) hs).norm
    exact hcoeff.congr fun n => (hFiberSumNorm n).symm
  have hSigmaNorm : Summable (fun p : Σ n : ℕ, fiber n =>
      ‖(p.1 : ℂ) ^ (-s)‖) := by
    apply (summable_sigma_of_nonneg (fun p => norm_nonneg _)).2
    constructor
    · intro n
      exact Summable.of_finite
    · exact houter
  have hSigma : Summable (fun p : Σ n : ℕ, fiber n => (p.1 : ℂ) ^ (-s)) :=
    Summable.of_norm hSigmaNorm
  have hFiberSum (n : ℕ) :
      (∑' I : fiber n, (n : ℂ) ^ (-s)) =
        (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ) * (n : ℂ) ^ (-s) := by
    by_cases hn : n = 0
    · subst n
      letI : IsEmpty (fiber 0) := ⟨fun I => by
        have hnorm : Ideal.absNorm I.1.1 = 0 := by simpa [norm] using I.2
        exact I.1.2 (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
      simp [hzero]
    · rw [tsum_fintype]
      have hcard : (Fintype.card (fiber n) : ℂ) =
          (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ) := by
        exact_mod_cast hFiberCard n hn
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hSigmaTsum :
      (∑' p : Σ n : ℕ, fiber n, (p.1 : ℂ) ^ (-s)) =
        ∑' n : ℕ, (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ) * (n : ℂ) ^ (-s) := by
    calc
      _ = ∑' n : ℕ, ∑' I : fiber n, (n : ℂ) ^ (-s) := hSigma.tsum_sigma
      _ = _ := by
        apply tsum_congr
        intro n
        exact hFiberSum n
  have hReindex :
      (∑' p : Σ n : ℕ, fiber n, (p.1 : ℂ) ^ (-s)) =
        ∑' I : Ideals, (norm I : ℂ) ^ (-s) := by
    let e : (Σ n : ℕ, fiber n) ≃ Ideals := Equiv.sigmaFiberEquiv norm
    have h := e.tsum_eq (fun I : Ideals => (norm I : ℂ) ^ (-s))
    calc
      _ = ∑' p : Σ n : ℕ, fiber n, (norm (e p) : ℂ) ^ (-s) := by
        apply tsum_congr
        intro p
        have hn : norm (e p) = p.1 := by
          change Ideal.absNorm (p.2.1.1) = p.1
          exact p.2.2
        rw [hn]
      _ = _ := h
  have hZeta : NumberField.dedekindZeta F s =
      ∑' n : ℕ, (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ) * (n : ℂ) ^ (-s) := by
    unfold NumberField.dedekindZeta
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term, hzero]
    · rw [LSeries.term_of_ne_zero hn]
      rw [div_eq_mul_inv, ← Complex.cpow_neg]
      simp [zeroFreeAux_rows_small_idealCount]
  have hHecke : heckeLSeries (1 : HeckeChar F) s =
      ∑' I : Ideals, (norm I : ℂ) ^ (-s) := by
    unfold heckeLSeries
    apply tsum_congr
    intro I
    simp [Ideals, norm, HeckeChar.idealValue, HeckeChar.primeValue,
      HeckeChar.UnramifiedAt, HeckeChar.loc]
  calc
    heckeLSeries (1 : HeckeChar F) s = ∑' I : Ideals, (norm I : ℂ) ^ (-s) := hHecke
    _ = ∑' p : Σ n : ℕ, fiber n, (p.1 : ℂ) ^ (-s) := hReindex.symm
    _ = ∑' n : ℕ, (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ) * (n : ℂ) ^ (-s) := hSigmaTsum
    _ = NumberField.dedekindZeta F s := hZeta.symm

def zeroFreeAux_rows_principalRegularizedLS (s : ℂ) : ℂ :=
  HA.1.2 s * ∏ v ∈ S.Sf,
    (1 - (1 : HeckeChar F).primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

theorem zeroFreeAux_rows_principalRegularizedLS_eq (s : ℂ) (hs : s ≠ 1) :
    zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s =
      (s - 1) * HA.LS S 1 s := by
  rcases HA.2 with ⟨hAgreement, hrest⟩
  rcases hrest with ⟨hContinuation, hrest⟩
  rcases hrest with ⟨hPrincipalDiff, hrest⟩
  rcases hrest with ⟨hRegDiff, hrest⟩
  rcases hrest with ⟨hRegularization, hrest⟩
  unfold zeroFreeAux_rows_principalRegularizedLS HeckeAnalysis.LS HeckeAnalysis.L
  rw [hRegularization s hs]
  ring

theorem zeroFreeAux_rows_principalRegularizedLS_at_one :
    zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) 1 = HA.RS S := by
  simp [zeroFreeAux_rows_principalRegularizedLS, HeckeAnalysis.RS, HeckeChar.primeValue,
    HeckeChar.UnramifiedAt, HeckeChar.loc, Complex.cpow_neg_one]


end ZeroFree

end ArtinPrimitiveRoots.A2
