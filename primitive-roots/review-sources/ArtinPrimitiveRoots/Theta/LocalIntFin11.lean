import ArtinPrimitiveRoots.Theta.LocalIntFin10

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

/-- **jq:fourier-indicator**: every `1_U ⊗ x` (`U` compact open) is a Fourier transform `φ̂`
of a locally constant compactly supported `φ`. C3 of `sol-gate-theta` requires a complete target for
the Bochner integral. -/
theorem exists_fourier_indicator [CompleteSpace V] (A : AddCharData F) (μ : LocHaar v) (U : Set (v.adicCompletion F))
    (hUc : IsCompact U) (hUo : IsOpen U) (x : V) :
    ∃ φ : v.adicCompletion F → V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      ∀ y, ∫ t, A.ψ v (-(y * t)) • φ t ∂μ.μ = U.indicator (fun _ => x) y := by
  classical
  let K := v.adicCompletion F
  letI : ProperSpace K := localIntAux_adicCompletion_properSpace v
  have hzero : HasCompactSupport (fun _ : K => (0 : V)) := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  by_cases hUempty : U = ∅
  · refine ⟨fun _ => 0, IsLocallyConstant.const 0, hzero, ?_⟩
    intro y
    simp [hUempty]
  obtain ⟨d, hψ, hbad⟩ := psi_conductor A v
  obtain ⟨k, cosets, hrep, hUnion⟩ := localIntAux_exists_finite_coset_cover U hUc hUo
  let B := ball v (-((k + d : ℕ) : ℤ))
  let Bsmall := ball v (k : ℤ)
  have hBcompact : IsCompact B := by
    simpa [B] using localIntAux_ball_isCompact v (-((k + d : ℕ) : ℤ))
  have hBopen : IsOpen B := v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hBclosed : IsClosed B := hBcompact.isClosed
  have hBfinite : μ.μ B < ⊤ := hBcompact.measure_lt_top
  have hBnonempty : B.Nonempty := ⟨0, by simp [B, ball]⟩
  have hBpos : 0 < μ.μ B := hBopen.measure_pos μ.μ hBnonempty
  let volR : ℝ := (μ.μ B).toReal
  let volC : ℂ := (volR : ℂ)
  have hvolR : 0 < volR := by
    dsimp [volR]
    exact ENNReal.toReal_pos hBpos.ne' (ne_of_lt hBfinite)
  have hvolC : volC ≠ 0 := by
    change (volR : ℂ) ≠ 0
    exact_mod_cast hvolR.ne'
  let R := {S : Set K // S ∈ cosets}
  have hcenter (S : R) : ∃ a : K, a ∈ U ∧ S.1 = {z | z - a ∈ Bsmall} := by
    exact hrep S.1 S.2
  let anchor : R → K := fun S => Classical.choose (hcenter S)
  have hanchor (S : R) : anchor S ∈ U ∧ S.1 = {z | z - anchor S ∈ Bsmall} :=
    Classical.choose_spec (hcenter S)
  have hsubset (S : R) : S.1 ⊆ U := by
    intro z hz
    rw [hUnion]
    exact Set.mem_iUnion₂.mpr ⟨S.1, S.2, hz⟩
  have hcondition (y : K) (S : R) :
      anchor S - y ∈ Bsmall ↔ y ∈ S.1 := by
    have hS := hanchor S
    constructor
    · intro h
      rw [hS.2]
      simpa [sub_eq_add_neg, add_comm] using localIntAux_ballNat_neg k h
    · intro hy
      rw [hS.2] at hy
      simpa [sub_eq_add_neg, add_comm] using localIntAux_ballNat_neg k hy
  have hunique (y : K) {S S' : R} (hyS : y ∈ S.1) (hyS' : y ∈ S'.1) : S = S' := by
    obtain ⟨-, hS⟩ := hanchor S
    obtain ⟨-, hS'⟩ := hanchor S'
    have hyA : y - anchor S ∈ Bsmall := by rw [hS] at hyS; exact hyS
    have hyA' : y - anchor S' ∈ Bsmall := by rw [hS'] at hyS'; exact hyS'
    apply Subtype.ext
    calc
      S.1 = {z | z - anchor S ∈ Bsmall} := hS
      _ = {z | z - anchor S' ∈ Bsmall} :=
        localIntAux_ballNat_coset_eq k (anchor S) (anchor S') y hyA hyA'
      _ = S'.1 := hS'.symm
  let term : R → K → V := fun S t => B.indicator
    (fun u => A.ψ v (anchor S * u) • x) t
  have htermLC (S : R) : IsLocallyConstant (term S) := by
    have hchar : IsLocallyConstant (fun t : K => A.ψ v (anchor S * t)) :=
      (localIntAux_addChar_locallyConstant A).comp_continuous (continuous_const.mul continuous_id)
    have hvec : IsLocallyConstant (fun t : K => A.ψ v (anchor S * t) • x) :=
      hchar.comp₂ (IsLocallyConstant.const (X := K) x) (fun a b => a • b)
    exact localIntAux_indicator_locallyConstant B hBopen hBclosed _ hvec
  have htermCompact (S : R) : HasCompactSupport (term S) := by
    exact localIntAux_indicator_hasCompactSupport hBcompact
      (fun u => A.ψ v (anchor S * u) • x)
  let total : K → V := fun t => ∑ S ∈ Finset.univ, term S t
  have htotalLC : IsLocallyConstant total := by
    exact localIntAux_locallyConstant_finset_sum (Finset.univ : Finset R) term
      (fun S _ => htermLC S)
  have htotalZero (t : K) (ht : t ∉ B) : total t = 0 := by
    simp [total, term, ht]
  let φ : K → V := fun t => volC⁻¹ • total t
  have hφLC : IsLocallyConstant φ := by
    exact (IsLocallyConstant.const (X := K) (volC⁻¹)).comp₂ htotalLC (fun a b => a • b)
  have hφcompact : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact hBcompact
    apply Function.support_subset_iff'.mpr
    intro t ht
    simp [φ, htotalZero t ht]
  refine ⟨φ, hφLC, hφcompact, ?_⟩
  intro y
  let fterm : R → K → V := fun S t => A.ψ v (-((y : K) * t)) • term S t
  have hphase : IsLocallyConstant (fun t : K => A.ψ v (-((y : K) * t))) := by
    apply (localIntAux_addChar_locallyConstant A).comp_continuous
    exact continuous_neg.comp (continuous_const.mul continuous_id)
  have hftermLC (S : R) : IsLocallyConstant (fterm S) :=
    hphase.comp₂ (htermLC S) (fun a b => a • b)
  have hftermCompact (S : R) : HasCompactSupport (fterm S) :=
    HasCompactSupport.smul_left (htermCompact S)
  have hftermInt (S : R) : Integrable (fterm S) μ.μ :=
    (hftermLC S).continuous.integrable_of_hasCompactSupport (hftermCompact S)
  have hpointSum :
      (fun t => A.ψ v (-((y : K) * t)) • φ t) =
        fun t => volC⁻¹ • ∑ S ∈ Finset.univ, fterm S t := by
    funext t
    dsimp [φ, total, fterm]
    calc
      _ = volC⁻¹ • (A.ψ v (-((y : K) * t)) •
          ∑ S ∈ Finset.univ, term S t) := by rw [smul_smul, smul_smul, mul_comm]
      _ = volC⁻¹ • ∑ S ∈ Finset.univ,
          A.ψ v (-((y : K) * t)) • term S t := by rw [Finset.smul_sum]
  have hFourierSum :
      ∫ t, A.ψ v (-((y : K) * t)) • φ t ∂μ.μ =
        volC⁻¹ • ∑ S ∈ Finset.univ, ∫ t, fterm S t ∂μ.μ := by
    calc
      ∫ t, A.ψ v (-((y : K) * t)) • φ t ∂μ.μ =
          volC⁻¹ • ∫ t, ∑ S ∈ Finset.univ, fterm S t ∂μ.μ := by
            rw [hpointSum, integral_smul]
      _ = volC⁻¹ • ∑ S ∈ Finset.univ, ∫ t, fterm S t ∂μ.μ := by
            rw [integral_finsetSum Finset.univ (by intro S _; exact hftermInt S)]
  have htermFourier (S : R) :
      ∫ t, fterm S t ∂μ.μ =
        if anchor S - y ∈ Bsmall then volC • x else 0 := by
    let g : K → V := fun t => A.ψ v ((anchor S - y) * t) • x
    have hpoint (t : K) : fterm S t = B.indicator g t := by
      by_cases ht : t ∈ B
      · have hchar : A.ψ v (-((y : K) * t)) * A.ψ v (anchor S * t) =
            A.ψ v ((anchor S - y) * t) := by
          calc
            _ = A.ψ v (-((y : K) * t) + anchor S * t) :=
              (AddChar.map_add_eq_mul (A.ψ v) _ _).symm
            _ = A.ψ v ((anchor S - y) * t) := by congr 1 <;> ring
        simp only [fterm, term, Set.indicator_of_mem ht]
        rw [smul_smul, hchar]
      · simp [fterm, term, g, Set.indicator_of_notMem ht]
    calc
      ∫ t, fterm S t ∂μ.μ = ∫ t, B.indicator g t ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hpoint t
      _ = ∫ t in B, g t ∂μ.μ := integral_indicator hBopen.measurableSet
      _ = if anchor S - y ∈ Bsmall then volC • x else 0 := by
        simpa only [g, B, Bsmall] using
          (localIntAux_addCharIntegral_ball_orthogonal (V := V) A μ d k hψ hbad (anchor S - y) x)
  have hcosetSum :
      ∑ S ∈ Finset.univ, (if anchor S - y ∈ Bsmall then volC • x else 0) =
        volC • U.indicator (fun _ => x) y := by
    by_cases hy : y ∈ U
    · have hyUnion := hUnion ▸ hy
      rcases Set.mem_iUnion₂.mp hyUnion with ⟨S, hS, hyS⟩
      let S₀ : R := ⟨S, hS⟩
      have hyes : anchor S₀ - y ∈ Bsmall := (hcondition y S₀).2 hyS
      have hno (S' : R) (hne : S' ≠ S₀) : ¬ anchor S' - y ∈ Bsmall := by
        intro h
        have hyS' := (hcondition y S').1 h
        exact hne (hunique y hyS' hyS)
      have hsum :
          ∑ S' ∈ Finset.univ, (if anchor S' - y ∈ Bsmall then volC • x else 0) = volC • x := by
        rw [Finset.sum_eq_single_of_mem S₀ (Finset.mem_univ S₀)]
        · simp [hyes]
        · intro S' _ hne
          simp [hno S' hne]
      rw [hsum, Set.indicator_of_mem hy]
    · have hno (S : R) : ¬ anchor S - y ∈ Bsmall := by
        intro h
        exact hy (hsubset S ((hcondition y S).1 h))
      simp [hno, hy]
  rw [hFourierSum]
  have hsumTerms :
      ∑ S ∈ Finset.univ, ∫ t, fterm S t ∂μ.μ =
        ∑ S ∈ Finset.univ, (if anchor S - y ∈ Bsmall then volC • x else 0) := by
    apply Finset.sum_congr rfl
    intro S hS
    exact htermFourier S
  rw [hsumTerms, hcosetSum]
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy]
    calc
      volC⁻¹ • (volC • x) = (volC⁻¹ * volC) • x := by rw [smul_smul]
      _ = x := by rw [inv_mul_cancel₀ hvolC, one_smul]
  · rw [Set.indicator_of_notMem hy]
    simp


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
