import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart004

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}


/-- **ext:divisor-bound** (06-zero-free.tex:145): `τ_F(𝔫) ≪_{F,ε} N𝔫^ε`; the ideal Möbius
function is bounded by one. -/
theorem ext_divisor_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
        (idealDivisorCount I : ℝ) ≤ C * Real.rpow (Ideal.absNorm I : ℝ) ε ∧
        ‖(idealMoebius I : ℂ)‖ ≤ 1 := by
  intro ε hε
  obtain ⟨C, hC, hdiv⟩ :=
    ArtinPrimitiveRoots.A2.Proofs.A2Z1.ideal_divisor_count_small_power (F := F) ε hε
  refine ⟨C, hC, ?_⟩
  intro I hI
  constructor
  · simpa [idealDivisorCount] using hdiv I hI
  · exact ArtinPrimitiveRoots.A2.Proofs.A2Z1.ideal_moebius_norm_le_one (F := F) I

/-- **ext:phragmen-lindelof** (Mathlib, `Analysis/Complex/PhragmenLindelof.lean:275`):
vertical-strip Phragmén–Lindelöf principle. -/
theorem ext_phragmen_lindelof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b C : ℝ}
    (hfd : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hB : ∃ A B c : ℝ, c < Real.pi / (b - a) ∧
      ∀ z : ℂ, a < z.re → z.re < b →
        ‖f z‖ ≤ A * Real.exp (B * Real.exp (c * |z.im|)))
    (hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C)
    (hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C := by
  intro z hza hzb
  rcases hB with ⟨A, B, c, hc, hbound⟩
  apply PhragmenLindelof.vertical_strip hfd ?_ hle_a hle_b hza hzb
  refine ⟨c, hc, B, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max A 0, ?_⟩
  have hS : ∀ᶠ w : ℂ in
      Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
      Filter.principal (Complex.re ⁻¹' Set.Ioo a b),
      w ∈ Complex.re ⁻¹' Set.Ioo a b := by
    rw [Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun _ hw => hw
  filter_upwards [hS] with w hw
  have hz := hbound w (Set.mem_preimage.mp hw).1 (Set.mem_preimage.mp hw).2
  calc
    ‖f w‖ ≤ A * Real.exp (B * Real.exp (c * |w.im|)) := hz
    _ ≤ max A 0 * ‖Real.exp (B * Real.exp (c * |w.im|))‖ := by
      rw [Real.norm_eq_abs, Real.abs_exp]
      gcongr
      exact le_max_left _ _

/-- **zf:detector-shift** (06-zero-free.tex:226-264): a zero at `β+iγ` yields the smoothed
detector identity and the shifted-line bound with exponent `-3.46 + A_F ρ + ε`. -/
def detectorSmoothedSum (U β γ : ℝ) (ω : ArtinPrimitiveRoots.A1.HeckeChar F) : ℂ :=
  ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
    (detectorCoeff U I.1 : ℂ) * ω.idealValue I.1 *
      ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
      Complex.exp (-((Ideal.absNorm I.1 : ℕ) : ℂ) / (U : ℂ) ^ 10)

/-- Vertical Mellin integral with the factor `dv = i dt` absorbed. -/
def verticalMellinIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, f (c + t * Complex.I)

theorem zeroFreeNodeAux_frequency_heckeLSeries_eq_ray
    (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (hfin : IsOfFinOrder ω)
    (𝔣 : Ideal (𝓞 F)) (h𝔣 : IsPrimitiveConductor ω 𝔣) :
    ∃ m : ClassFieldTheory.RayClassModulus F,
      ∃ ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ,
        ∀ s : ℂ, 1 < s.re → heckeLSeries ω s =
          ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s := by
  classical
  obtain ⟨m, ψ, hm, -, hval⟩ :=
    ArtinPrimitiveRoots.Dictionary.exists_rayClass_of_heckeChar ω hfin 𝔣 h𝔣.1 h𝔣.2.1
  have hunr : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F,
      v ∉ m.finitePart.support → ω.UnramifiedAt v := by
    intro v hv
    refine ArtinPrimitiveRoots.A2.qsa_unramifiedAt_of_conductorDvd ω 𝔣 h𝔣.2.1 v ?_
    rw [← hm, ArtinPrimitiveRoots.Dictionary.idealExp_modulusIdeal]
    exact Finsupp.notMem_support_iff.mp hv
  have hseries : ∀ s : ℂ, 1 < s.re → heckeLSeries ω s =
      ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s := by
    intro s hs
    refine ArtinPrimitiveRoots.A2.qsa_heckeLSeries_eq_LSeriesRay ω ψ ?_ hs
    intro I hI
    by_cases hcop : ArtinPrimitiveRoots.Hecke.IsCoprimeTo m I
    · exact ArtinPrimitiveRoots.Dictionary.idealValue_eq_charValue ψ ω
        (fun v hv => ⟨hunr v hv, (hval v hv).symm⟩) I hcop
    · rw [ArtinPrimitiveRoots.Hecke.charValue, dif_neg hcop]
      have hex : ∃ v ∈ m.finitePart.support, v.asIdeal ∣ I := by
        by_contra hnot
        push_neg at hnot
        apply hcop
        refine ⟨hI, ?_⟩
        intro v hv
        simp only [ArtinPrimitiveRoots.Hecke.idealUnit, Units.val_mk0]
        rw [FractionalIdeal.count_coe F v hI]
        have hcount :=
          (Associates.count_ne_zero_iff_dvd hI v.irreducible).not.mpr (hnot v hv)
        push_neg at hcount
        exact_mod_cast hcount
      obtain ⟨v, hv, hvI⟩ := hex
      have hv𝔣 : v.asIdeal ∣ 𝔣 := by
        rw [← hm]
        unfold ArtinPrimitiveRoots.Dictionary.modulusIdeal
        have hpos : m.finitePart v ≠ 0 := Finsupp.mem_support_iff.mp hv
        exact (dvd_pow_self v.asIdeal hpos).trans
          (Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ m.finitePart w) hv)
      exact ArtinPrimitiveRoots.A2.qs_idealValue_eq_zero_of_conductor_M0
        ω 𝔣 h𝔣 v.asIdeal I v.isPrime v.ne_bot hv𝔣 hI hvI
  exact ⟨m, ψ, hseries⟩

theorem zeroFreeNodeAux_detector_zero_real_le_one
    (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (hfin : IsOfFinOrder ω)
    (𝔣 : Ideal (𝓞 F)) (h𝔣 : IsPrimitiveConductor ω 𝔣)
    (L : HeckeLContinuation ω) {s : ℂ} (hz : L.value s = 0) : s.re ≤ 1 := by
  by_contra hnot
  have hs : 1 < s.re := lt_of_not_ge hnot
  obtain ⟨m, ψ, hseries⟩ := zeroFreeNodeAux_frequency_heckeLSeries_eq_ray ω hfin 𝔣 h𝔣
  have hnonzero := (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le ψ hs).2.1
  apply hnonzero
  calc
    ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s = heckeLSeries ω s := (hseries s hs).symm
    _ = L.value s := (L.agrees s hs).symm
    _ = 0 := hz

def zeroFreeNodeAux_detectorZeroExtend (ω : ArtinPrimitiveRoots.A1.HeckeChar F)
    (I : Ideal (𝓞 F)) : ℂ := if I = ⊥ then 0 else ω.idealValue I

theorem zeroFreeNodeAux_detector_idealValue_mul (ω : ArtinPrimitiveRoots.A1.HeckeChar F)
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ω.idealValue (I * J) = ω.idealValue I * ω.idealValue J := by
  classical
  simp only [ArtinPrimitiveRoots.A1.HeckeChar.idealValue,
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.map_add, Multiset.prod_add]

theorem zeroFreeNodeAux_detectorZeroExtend_mul (ω : ArtinPrimitiveRoots.A1.HeckeChar F)
    (I J : Ideal (𝓞 F)) :
    zeroFreeNodeAux_detectorZeroExtend ω (I * J) = zeroFreeNodeAux_detectorZeroExtend ω I * zeroFreeNodeAux_detectorZeroExtend ω J := by
  by_cases hI : I = ⊥
  · subst I
    simp [zeroFreeNodeAux_detectorZeroExtend]
  by_cases hJ : J = ⊥
  · subst J
    simp [zeroFreeNodeAux_detectorZeroExtend]
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  simp [zeroFreeNodeAux_detectorZeroExtend, hI, hJ, hIJ, zeroFreeNodeAux_detector_idealValue_mul]

abbrev zeroFreeNodeAux_detectorRayZeroModulus : ClassFieldTheory.RayClassModulus F := ⟨0, ∅⟩

abbrev zeroFreeNodeAux_detectorRayZeroChar :
    ClassFieldTheory.RayClassGroup (zeroFreeNodeAux_detectorRayZeroModulus (F := F)) →* ℂˣ := 1

abbrev zeroFreeNodeAux_detectorRayNormFiber (n : ℕ) :=
  {I : Ideal (𝓞 F) // Ideal.absNorm I = n}

theorem zeroFreeNodeAux_detectorRayZeroCharValue (I : Ideal (𝓞 F)) :
    ArtinPrimitiveRoots.Hecke.charValue (zeroFreeNodeAux_detectorRayZeroChar (F := F)) I =
      if I = ⊥ then 0 else 1 := by
  classical
  by_cases hI : I = ⊥
  · simp [ArtinPrimitiveRoots.Hecke.charValue, ArtinPrimitiveRoots.Hecke.IsCoprimeTo, hI]
  · have hcop : ArtinPrimitiveRoots.Hecke.IsCoprimeTo
        (zeroFreeNodeAux_detectorRayZeroModulus (F := F)) I := by
      change ∃ h' : I ≠ ⊥,
        ArtinPrimitiveRoots.Hecke.idealUnit I h' ∈
          ClassFieldTheory.rayClassPrimeToIdeals (zeroFreeNodeAux_detectorRayZeroModulus (F := F))
      refine ⟨hI, ?_⟩
      change ∀ v, v ∈ (0 : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℕ).support → _
      intro v hv
      simp at hv
    simp [ArtinPrimitiveRoots.Hecke.charValue, hI, hcop]

theorem zeroFreeNodeAux_detectorRayZeroCoeff_eq_card {n : ℕ} (hn : n ≠ 0) :
    ArtinPrimitiveRoots.Hecke.coeff (zeroFreeNodeAux_detectorRayZeroChar (F := F)) n =
      (Nat.card (zeroFreeNodeAux_detectorRayNormFiber (F := F) n) : ℂ) := by
  classical
  unfold ArtinPrimitiveRoots.Hecke.coeff
  let N := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n
  calc
    _ = ∑ I ∈ N.toFinset, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [zeroFreeNodeAux_detectorRayZeroCharValue]
      have hIn : Ideal.absNorm I = n := N.mem_toFinset.mp hI
      have hI0 : I ≠ ⊥ := by
        intro h
        subst I
        simp at hIn
        exact hn hIn.symm
      simp [hI0]
    _ = (N.toFinset.card : ℂ) := by simp
    _ = (Nat.card (zeroFreeNodeAux_detectorRayNormFiber (F := F) n) : ℂ) := by
      exact_mod_cast (Nat.card_eq_card_finite_toFinset N).symm



end ArtinPrimitiveRoots.A2
