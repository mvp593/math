import ArtinPrimitiveRoots.Theta.LocalIntFin13

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem localIntAux_locHaar_integral_comp_addLeft (μ : LocHaar v) (b : v.adicCompletion F)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : v.adicCompletion F → E) :
    ∫ x, f (b + x) ∂μ.μ = ∫ x, f x ∂μ.μ := by
  let e : MeasurableEquiv (v.adicCompletion F) (v.adicCompletion F) := MeasurableEquiv.addLeft b
  have hmap : Measure.map e μ.μ = μ.μ := by
    simpa [e] using Measure.IsAddLeftInvariant.map_add_left_eq_self b
  have hpres : MeasurePreserving e μ.μ μ.μ := ⟨e.measurable, hmap⟩
  change ∫ x, f (e x) ∂μ.μ = ∫ x, f x ∂μ.μ
  exact hpres.integral_comp' f

set_option maxHeartbeats 5000000 in
theorem localIntAux_addChar_norm_one (A : AddCharData F) (x : v.adicCompletion F) :
    ‖A.ψ v x‖ = 1 := by
  classical
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  let R := IsLocalRing.ResidueField O
  let q : ℕ := Ideal.absNorm v.asIdeal
  letI : Finite R :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  letI : Fintype R := Fintype.ofFinite R
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  let H : AddSubgroup O := (IsLocalRing.maximalIdeal O).toAddSubgroup
  have hcard : Nat.card R = q := by
    change Nat.card (O ⧸ H) = Ideal.absNorm v.asIdeal
    calc
      Nat.card (O ⧸ H) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
        Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm.toEquiv
      _ = Ideal.absNorm v.asIdeal := by
        simp [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hcast : (q : R) = 0 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero R
  have hres : IsLocalRing.residue O (q : O) = 0 := by
    change (q : R) = 0
    exact hcast
  have hmax : (q : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.residue_eq_zero_iff (q : O)).mp hres
  have hsmall : Valued.v (q : K) < 1 := by
    have hmax_iff (a : O) : a ∈ IsLocalRing.maximalIdeal O ↔ Valued.v (a : K) < 1 := by
      change a ∈ IsLocalRing.maximalIdeal
          ((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).valuationSubring) ↔ _
      exact Valuation.mem_maximalIdeal_iff
        (v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))) (a := a)
    exact (hmax_iff (q : O)).mp hmax
  have hnorm : ‖(q : K)‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr hsmall
  let qK : K := q
  have hpow : Tendsto (fun n : ℕ => qK ^ n) atTop (𝓝 (0 : K)) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [qK] using hnorm)
  have hmul : Tendsto (fun n : ℕ => qK ^ n * x) atTop (𝓝 (0 : K)) := by
    simpa using hpow.mul_const x
  have hOopen : IsOpen (O : Set K) := Valued.isOpen_valuationSubring K
  have h0O : (0 : K) ∈ (O : Set K) := by simp [O]
  have hev : ∀ᶠ n : ℕ in atTop, qK ^ n * x ∈ (O : Set K) :=
    hmul.eventually (hOopen.mem_nhds h0O)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hψ : A.ψ v x ^ (q ^ N) = 1 := by
    calc
      A.ψ v x ^ (q ^ N) = A.ψ v ((q ^ N) • x) :=
        (AddChar.map_nsmul_eq_pow (A.ψ v) (q ^ N) x).symm
      _ = A.ψ v (qK ^ N * x) := by congr 2; simp [qK, nsmul_eq_mul]
      _ = 1 := A.integral v _ (hN N le_rfl)
  have hfin : IsOfFinOrder (A.ψ v x) :=
    (isOfFinOrder_iff_pow_eq_one).2 ⟨q ^ N, pow_pos (by omega) N, hψ⟩
  exact hfin.norm_eq_one


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
