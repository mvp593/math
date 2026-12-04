import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart028
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart038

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

variable (ZD : ZeroDensityData η U HA)
variable (DE : DyadEnumeration η U)
/-- Absolute L-series bounds on the initial probe contours. -/
theorem zeroFreeAux_initial_contour_LS_bounds :
    ∃ CP CK B : ℝ, 0 < CP ∧ 0 < CK ∧ 0 < B ∧
      (∀ s : ℂ, s.re = 12 → ‖HA.LS S 1 s‖ ≤ CP) ∧
      (∀ s : ℂ, s.re = 4 → ‖HA.LS S 1 s‖ ≤ CK) ∧
      (∀ u : U.U, ∀ s : ℂ, s.re = 4 →
        ‖(HA.LS S (rowTwist η U u) s)⁻¹‖ ≤ B) := by
  have hPrincipal (σ : ℝ) (hσ : 1 < σ) :
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = σ → ‖HA.LS S 1 s‖ ≤ C := by
    obtain ⟨m, ψ, hmod, hseries⟩ :=
      zeroFreeAux_primitive_heckeLSeries_eq_ray (1 : HeckeChar F) zeroFreeAux_one_finiteOrder ⊤ zeroFreeAux_one_primitiveConductor
    let CS : ℝ := 2 ^ S.Sf.card
    let s₀ : ℂ := (σ : ℝ)
    let Cζ : ℝ := (NumberField.dedekindZeta F s₀.re).re
    let C : ℝ := Cζ * CS + 1
    have hs₀ : 1 < s₀.re := by simpa [s₀] using hσ
    have hray0 := Hecke.norm_LSeriesRay_le (K := F) (s := s₀) ψ hs₀
    have hζpos : 0 ≤ Cζ := by
      dsimp [Cζ]
      exact le_trans (norm_nonneg (Hecke.LSeriesRay ψ s₀)) hray0.1
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro s hs
    have hsone : 1 < s.re := by rw [hs]; exact hσ
    have hray := Hecke.norm_LSeriesRay_le (K := F) (s := s) ψ hsone
    have hcomplete : HA.L 1 s = Hecke.LSeriesRay ψ s := by
      calc
        HA.L 1 s = heckeLSeries (1 : HeckeChar F) s := HA.2.1 1 s hsone
        _ = Hecke.LSeriesRay ψ s := hseries s hsone
    have hfactor := zeroFreeAux_omittedEulerFactors_norm_le (S := S)
      (χ := (1 : HeckeChar F)) zeroFreeAux_one_finiteOrder s (by rw [hs]; linarith)
    have hLS : HA.LS S 1 s = Hecke.LSeriesRay ψ s *
        ∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
      unfold HeckeAnalysis.LS
      rw [hcomplete]
    have hζ : (NumberField.dedekindZeta F s.re).re = Cζ := by
      simp [Cζ, s₀, hs]
    have hCS : (2 ^ S.Sf.card : ℝ) = CS := rfl
    have hRayUpper : ‖Hecke.LSeriesRay ψ s‖ ≤ Cζ := by
      have h := hray.1
      rw [hζ] at h
      exact h
    have hFactorUpper :
        ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ ≤ CS := by
      rw [← hCS]
      exact hfactor
    calc
      ‖HA.LS S 1 s‖ = ‖Hecke.LSeriesRay ψ s‖ *
          ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by
        rw [hLS, norm_mul]
      _ ≤ Cζ * CS := mul_le_mul hRayUpper hFactorUpper (norm_nonneg _) hζpos
      _ ≤ C := by dsimp [C]; linarith
  obtain ⟨CP, hCP, hCPbound⟩ := hPrincipal 12 (by norm_num)
  obtain ⟨CK, hCK, hCKbound⟩ := hPrincipal 4 (by norm_num)
  let B : ℝ := (NumberField.dedekindZeta F (4 : ℂ)).re *
    zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1
  have hζpos : 0 ≤ (NumberField.dedekindZeta F (4 : ℂ)).re := by
    obtain ⟨m, ψ, hmod, hseries⟩ :=
      zeroFreeAux_primitive_heckeLSeries_eq_ray (1 : HeckeChar F) zeroFreeAux_one_finiteOrder ⊤ zeroFreeAux_one_primitiveConductor
    exact le_trans (norm_nonneg (Hecke.LSeriesRay ψ (4 : ℂ)))
      (by simpa using (Hecke.norm_LSeriesRay_le (K := F) (s := (4 : ℂ)) ψ (by norm_num)).1)
  have hB : 0 < B := by
    have hCF := (zeroFreeAux_omittedEulerFactors_inv_bound (S := S) (1 : HeckeChar F) zeroFreeAux_one_finiteOrder).1
    dsimp [B]
    positivity
  refine ⟨CP, CK, B, hCP, hCK, hB, hCPbound, hCKbound, ?_⟩
  intro u
  obtain ⟨f, hf⟩ := U.omega_primitive u
  obtain ⟨m, ψ, hmod, hseries⟩ :=
    zeroFreeAux_primitive_heckeLSeries_eq_ray (U.omega u) (U.omega_finiteOrder u) f hf
  have hF := zeroFreeAux_omittedEulerFactors_inv_bound (S := S) (U.omega u) (U.omega_finiteOrder u)
  let Cζ : ℝ := (NumberField.dedekindZeta F (4)).re
  let s₀ : ℂ := (4 : ℝ)
  have hζpos : 0 ≤ Cζ := by
    have hs₀ : 1 < s₀.re := by norm_num [s₀, δ1]
    have hray := Hecke.norm_LSeriesRay_le (K := F) (s := s₀) ψ hs₀
    dsimp [Cζ]
    have hnonneg : 0 ≤ (NumberField.dedekindZeta F s₀.re).re :=
      le_trans (norm_nonneg ((Hecke.LSeriesRay ψ s₀)⁻¹)) hray.2.2
    simpa [s₀] using hnonneg
  intro s hsEq
  have hs : 1 < s.re := by rw [hsEq]; norm_num [δ1]
  have hRay := Hecke.norm_LSeriesRay_le (K := F) ψ hs
  have hcompleteRay : HA.L (U.omega u) s = Hecke.LSeriesRay ψ s := by
    calc
      HA.L (U.omega u) s = heckeLSeries (U.omega u) s := HA.2.1 (U.omega u) s hs
      _ = Hecke.LSeriesRay ψ s := hseries s hs
  have hfactorBound := hF.2 s (by rw [hsEq]; norm_num [δ1])
  have hLSfactor : HA.LS S (U.omega u) s = Hecke.LSeriesRay ψ s *
      ∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    unfold HeckeAnalysis.LS
    rw [hcompleteRay]
  have hInvEq : ‖(HA.LS S (U.omega u) s)⁻¹‖ =
      ‖(Hecke.LSeriesRay ψ s)⁻¹‖ *
        ‖(∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ := by
    rw [hLSfactor, mul_inv_rev, norm_mul]
    ring
  have hζ : (NumberField.dedekindZeta F s.re).re = Cζ := by
    simp [Cζ, hsEq]
  have hRayInv := hRay.2.2
  rw [hζ] at hRayInv
  calc
    ‖(HA.LS S (rowTwist η U u) s)⁻¹‖ = ‖(HA.LS S (U.omega u) s)⁻¹‖ := by
      congr 1
      rw [rowTwist, ← U.omega_induces_twist u]
    _ = ‖(Hecke.LSeriesRay ψ s)⁻¹‖ *
        ‖(∏ v ∈ S.Sf, (1 - (U.omega u).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ := hInvEq
    _ ≤ Cζ * zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) :=
      mul_le_mul hRayInv hfactorBound.2 (norm_nonneg _) hζpos
    _ ≤ (NumberField.dedekindZeta F (4)).re *
        zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1 := by
      dsimp [Cζ]
      linarith

/-- Absolute frequency summability and unique finite dyadic shells. -/
theorem zeroFreeAux_frequency_absolute_dyads :
    Summable (fun u : U.U => (U.q u) ^ (-5 / 4 : ℝ)) ∧
      Countable U.U ∧ Nonempty (DyadEnumeration η U) ∧
        ∀ u : U.U, ∃! j : ℕ, u ∈ frequencyDyad η U ((2 : ℝ) ^ j) := by
  classical
  obtain ⟨Cc, hCc, hcount⟩ := (frequency_norm_count_from_data S D η U).2.2
  let shell : ℕ → Set U.U := fun j => frequencyDyad η U ((2 : ℝ) ^ j)
  have hT1 (j : ℕ) : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hfin (j : ℕ) : (shell j).Finite := (hcount ((2 : ℝ) ^ j) (hT1 j)).1
  have hpartition : ∀ u : U.U, ∃! j : ℕ, u ∈ shell j := by
    intro u
    obtain ⟨N, hNlo, hNhi⟩ := exists_nat_pow_near (U.q_ge_one u)
      (by norm_num : (1 : ℝ) < 2)
    have hN : u ∈ shell N := by
      exact ⟨hNlo, by simpa [pow_succ, mul_comm] using hNhi⟩
    refine ⟨N, hN, ?_⟩
    intro k hk
    change (2 : ℝ) ^ k ≤ U.q u ∧ U.q u < 2 * (2 : ℝ) ^ k at hk
    rcases lt_trichotomy k N with hlt | heq | hgt
    · have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hle : 2 * (2 : ℝ) ^ k ≤ U.q u := by
        simpa [pow_succ, mul_comm] using hp.trans hNlo
      exact False.elim ((not_lt_of_ge hle) hk.2)
    · exact heq
    · have hp : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact False.elim ((not_lt_of_ge (hp.trans hk.1)) hNhi)
  have hsumShell (j : ℕ) : Summable (fun u : shell j => (U.q u) ^ (-5 / 4 : ℝ)) := by
    letI : Fintype (shell j) := (hfin j).fintype
    exact Summable.of_finite
  let ratio : ℝ := (2 : ℝ) ^ (-1 / 4 : ℝ)
  have hratio0 : 0 ≤ ratio := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hratio1 : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeom : Summable (fun j : ℕ => Cc * ratio ^ j) :=
    (summable_geometric_of_lt_one hratio0 hratio1).mul_left Cc
  have hbound (j : ℕ) : (∑' u : shell j, (U.q u) ^ (-5 / 4 : ℝ)) ≤ Cc * ratio ^ j := by
    let T : ℝ := (2 : ℝ) ^ j
    have hTpos : 0 < T := by dsimp [T]; positivity
    have hcard : ((hfin j).toFinset.card : ℝ) ≤ Cc * T := by
      rw [← Set.ncard_eq_toFinset_card _ (hfin j)]
      exact (hcount T (hT1 j)).2
    have hsum : (∑' u : shell j, (U.q u) ^ (-5 / 4 : ℝ)) =
        ∑ u ∈ (hfin j).toFinset, (U.q u) ^ (-5 / 4 : ℝ) := by
      conv_lhs => rw [← Set.Finite.coe_toFinset (hfin j)]
      exact Finset.tsum_subtype' (hfin j).toFinset
        (fun u : U.U => (U.q u) ^ (-5 / 4 : ℝ))
    calc
      _ = ∑ u ∈ (hfin j).toFinset, (U.q u) ^ (-5 / 4 : ℝ) := hsum
      _ ≤ ∑ _u ∈ (hfin j).toFinset, T ^ (-5 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        have hShell : u ∈ shell j := (hfin j).mem_toFinset.mp hu
        exact Real.rpow_le_rpow_of_nonpos hTpos hShell.1 (by norm_num)
      _ = ((hfin j).toFinset.card : ℝ) * T ^ (-5 / 4 : ℝ) := by simp
      _ ≤ (Cc * T) * T ^ (-5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hTpos.le _)
      _ = Cc * T ^ (-1 / 4 : ℝ) := by
        rw [mul_assoc]
        nth_rw 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hTpos]
        norm_num
      _ = Cc * ratio ^ j := by
        dsimp [T, ratio]
        rw [Real.rpow_pow_comm (by norm_num)]
  have hqsum : Summable (fun u : U.U => (U.q u) ^ (-5 / 4 : ℝ)) := by
    apply (summable_partition (fun u => Real.rpow_nonneg (U.q_pos u).le _)
      hpartition).2
    refine ⟨hsumShell, ?_⟩
    exact Summable.of_nonneg_of_le (fun j => tsum_nonneg fun u =>
      Real.rpow_nonneg (U.q_pos u).le _) hbound hgeom
  have hsupport : Function.support (fun u : U.U => (U.q u) ^ (-5 / 4 : ℝ)) = Set.univ := by
    ext u
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (U.q_pos u) _).ne'
  have hCountable : Countable U.U := by
    have hs := hqsum.countable_support
    rw [hsupport] at hs
    exact Set.countable_univ_iff.mp hs
  let rows : ℝ → Finset U.U := fun T =>
    if hT : 1 ≤ T then (hcount T hT).1.toFinset.erase U.one else ∅
  have hDE : Nonempty (DyadEnumeration η U) := by
    refine ⟨⟨rows, ?_⟩⟩
    intro T hT u
    simp only [rows, dif_pos hT, Finset.mem_erase, Set.Finite.mem_toFinset]
    rfl
  exact ⟨hqsum, hCountable, hDE, hpartition⟩


end ZeroFree

end ArtinPrimitiveRoots.A2
