import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart001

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

theorem zeroFreeAux_rows_absNorm_nat_pos (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
    0 < Ideal.absNorm I.1 := by
  have hI0 : I.1 ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using I.2
  exact Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩

theorem zeroFreeAux_rows_kummer_finiteOrder (hEuler : EulerHypotheses R η) (u : U.U) :
    IsOfFinOrder (U.kummer u) := by
  have hProd : IsOfFinOrder (η⁻¹ * U.omega u) :=
    IsOfFinOrder.mul (IsOfFinOrder.inv hEuler.1) (U.omega_finiteOrder u)
  have hInv : IsOfFinOrder ((η⁻¹ * U.omega u)⁻¹) := IsOfFinOrder.inv hProd
  have heq : U.kummer u = (η⁻¹ * U.omega u)⁻¹ := by
    rw [U.omega_induces_twist u]
    have hinner : η⁻¹ * (η * (U.kummer u)⁻¹) = (U.kummer u)⁻¹ := by
      simp [mul_assoc]
    rw [hinner]
    exact (inv_inv (U.kummer u)).symm
  rw [heq]
  exact hInv

theorem zeroFreeAux_rows_exists_primitive_conductor (χ : HeckeChar F)
    (hmod : ∃ m : Ideal (𝓞 F), m ≠ ⊥ ∧ χ.ConductorDvd m) :
    ∃ f : Ideal (𝓞 F), IsPrimitiveConductor χ f := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ f : Ideal (𝓞 F), f ≠ ⊥ ∧ χ.ConductorDvd f ∧ Ideal.absNorm f = n
  obtain ⟨m, hm0, hmc⟩ := hmod
  have hP : ∃ n, P n := ⟨Ideal.absNorm m, m, hm0, hmc, rfl⟩
  obtain ⟨f, hf0, hfc, hfn⟩ := Nat.find_spec hP
  refine ⟨f, hf0, hfc, ?_⟩
  intro g hg0 hgc
  calc
    Ideal.absNorm f = Nat.find hP := hfn
    _ ≤ Ideal.absNorm g := Nat.find_min' hP ⟨g, hg0, hgc, rfl⟩

theorem zeroFreeAux_rows_eta_primitive_conductor (U : FrequencyData S D η)
    (hEuler : EulerHypotheses R η) :
    ∃ f : Ideal (𝓞 F), IsPrimitiveConductor η f := by
  obtain ⟨f, hf⟩ := FrequencyData.omega_primitive U U.one
  have honeInv : (1 : HeckeChar F)⁻¹ = 1 := by
    ext x
    change (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = (1 : ℂ)
    simp
  have hmulOne : η * (1 : HeckeChar F) = η := by
    ext x
    change (((η x : ℂˣ) * (1 : ℂˣ) : ℂˣ) : ℂ) = ((η x : ℂˣ) : ℂ)
    simp
  have hEq : U.omega U.one = η := by
    rw [FrequencyData.omega_induces_twist U U.one, FrequencyData.kummer_one U, honeInv]
    exact hmulOne
  refine ⟨f, ?_⟩
  rw [← hEq]
  exact hf

theorem zeroFreeAux_rows_complete_L_norm_bound (HA : HeckeAnalysis F) (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) {s : ℂ} (hs : 12 / 5 ≤ s.re) :
    ‖HA.L χ s‖ ≤ zeroFreeAux_rows_absNorm_majorant (F := F) := by
  classical
  let f : {I : Ideal (𝓞 F) // I ≠ ⊥} → ℂ := fun I =>
    χ.idealValue I.1 * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
  have hNpos (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) : 0 < (Ideal.absNorm I.1 : ℝ) := by
    exact_mod_cast zeroFreeAux_rows_absNorm_nat_pos I
  have hNone (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      1 ≤ (Ideal.absNorm I.1 : ℝ) := by
    have hn : 1 ≤ Ideal.absNorm I.1 := Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (zeroFreeAux_rows_absNorm_nat_pos I))
    exact_mod_cast hn
  have hbound (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      ‖f I‖ ≤ (Ideal.absNorm I.1 : ℝ) ^ (-(12 / 5 : ℝ)) := by
    have hpow : ‖((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)‖ =
        (Ideal.absNorm I.1 : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast zeroFreeAux_rows_absNorm_nat_pos I)]
      rfl
    have hpowle : (Ideal.absNorm I.1 : ℝ) ^ (-s.re) ≤
        (Ideal.absNorm I.1 : ℝ) ^ (-(12 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (hNone I) (by linarith)
    rw [norm_mul, hpow]
    calc
      ‖χ.idealValue I.1‖ * (Ideal.absNorm I.1 : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm I.1 : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (zeroFreeAux_rows_idealValue_norm_le_one χ hχ I.1)
          (Real.rpow_nonneg (hNpos I).le _)
      _ ≤ (Ideal.absNorm I.1 : ℝ) ^ (-(12 / 5 : ℝ)) := by
        simpa only [one_mul] using hpowle
  have hnorm : Summable (fun I => ‖f I‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound zeroFreeAux_rows_absNorm_majorant_summable
  have hseries : HA.L χ s = ∑' I, f I := by
    have hs' : 1 < s.re := by linarith
    change HA.1.1 χ s = heckeLSeries χ s
    rw [HA.2.1 χ s hs']
  calc
    ‖HA.L χ s‖ = ‖∑' I, f I‖ := by rw [hseries]
    _ ≤ ∑' I, ‖f I‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ zeroFreeAux_rows_absNorm_majorant (F := F) := by
      unfold zeroFreeAux_rows_absNorm_majorant
      exact hnorm.tsum_le_tsum hbound zeroFreeAux_rows_absNorm_majorant_summable

theorem zeroFreeAux_rows_LS_norm_bound (HA : HeckeAnalysis F) (S : SData F CE condη)
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) {s : ℂ} (hs : 12 / 5 ≤ s.re) :
    ‖HA.LS S χ s‖ ≤ zeroFreeAux_rows_absNorm_majorant (F := F) * 2 ^ S.Sf.card := by
  have hfactor (v : FinPlace F) :
      ‖1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 2 := by
    have hn : 0 < Ideal.absNorm v.asIdeal :=
      Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hnreal : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
    have hpow : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn)]
      rfl
    have hpowle : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnreal (by linarith)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖χ.primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + ‖χ.primeValue v‖ *
          ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := by simp [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        have hχv := zeroFreeAux_rows_primeValue_norm_le_one χ hχ v
        have hpow' : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [hpow]
          exact hpowle
        nlinarith [norm_nonneg (χ.primeValue v), norm_nonneg
          (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))]
      _ = 2 := by norm_num
  have hprodNorm : ∀ t : Finset (FinPlace F),
      ‖∏ v ∈ t, (1 - χ.primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))‖ =
        ∏ v ∈ t, ‖1 - χ.primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert v t hv ih => simp [Finset.prod_insert, hv, norm_mul, ih]
  have hprod :
      ‖∏ v ∈ S.Sf, (1 - χ.primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))‖ ≤ 2 ^ S.Sf.card := by
    rw [hprodNorm]
    calc
      _ ≤ ∏ _v ∈ S.Sf, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro v hv
          exact norm_nonneg _
        · intro v hv
          exact hfactor v
      _ = 2 ^ S.Sf.card := by simp
  change ‖HA.L χ s * ∏ v ∈ S.Sf,
    (1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (zeroFreeAux_rows_complete_L_norm_bound HA χ hχ hs) hprod
    (norm_nonneg _) (zeroFreeAux_rows_absNorm_majorant_nonneg (F := F))

theorem zeroFreeAux_rows_heckeLSeries_eq_ray (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    (f : Ideal (𝓞 F)) (hf : IsPrimitiveConductor χ f) :
    ∃ m : RayClassModulus F, ∃ ψ : RayClassGroup m →* ℂˣ,
      ∀ s : ℂ, 1 < s.re → heckeLSeries χ s = Hecke.LSeriesRay ψ s := by
  obtain ⟨m, ψ, hm, _, hval⟩ :=
    Dictionary.exists_rayClass_of_heckeChar χ hχ f hf.1 hf.2.1
  have hcop (v : HeightOneSpectrum (𝓞 F))
      (hv : v ∉ m.finitePart.support) : Hecke.IsCoprimeTo m v.asIdeal := by
    refine ⟨v.ne_bot, ?_⟩
    intro w hw
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    simpa [Hecke.idealUnit] using
      FractionalIdeal.count_maximal_coprime F w (Ne.symm hwv)
  have hunr (v : HeightOneSpectrum (𝓞 F))
      (hv : v ∉ m.finitePart.support) : χ.UnramifiedAt v := by
    refine qsa_unramifiedAt_of_conductorDvd χ f hf.2.1 v ?_
    rw [← hm, Dictionary.idealExp_modulusIdeal]
    exact Finsupp.notMem_support_iff.mp hv
  have hχoff : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v = Hecke.charValue ψ v.asIdeal := by
    intro v hv
    exact ⟨hunr v hv, (hval v hv).symm⟩
  have hideal : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      χ.idealValue I = Hecke.charValue ψ I := by
    intro I hI
    by_cases hc : Hecke.IsCoprimeTo m I
    · exact Dictionary.idealValue_eq_charValue ψ χ hχoff I hc
    · rw [Hecke.charValue, dif_neg hc]
      have hex : ∃ v : HeightOneSpectrum (𝓞 F),
          v ∈ m.finitePart.support ∧ v.asIdeal ∣ I := by
        by_contra hnot
        push_neg at hnot
        apply hc
        refine ⟨hI, ?_⟩
        intro v hv
        simp only [Hecke.idealUnit, Units.val_mk0]
        rw [FractionalIdeal.count_coe F v hI]
        have hcount := (Associates.count_ne_zero_iff_dvd hI v.irreducible).not.mpr
          (hnot v hv)
        push_neg at hcount
        exact_mod_cast hcount
      obtain ⟨v, hv, hvI⟩ := hex
      have hvf : v.asIdeal ∣ f := by
        rw [← hm]
        unfold Dictionary.modulusIdeal
        have hpos : m.finitePart v ≠ 0 := Finsupp.mem_support_iff.mp hv
        exact (dvd_pow_self v.asIdeal hpos).trans <| by
          simpa only [Finsupp.prod] using
            (Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ m.finitePart w) hv)
      exact qs_idealValue_eq_zero_of_conductor_M0
        χ f hf v.asIdeal I v.isPrime v.ne_bot hvf hI hvI
  refine ⟨m, ψ, ?_⟩
  intro s hs
  exact qsa_heckeLSeries_eq_LSeriesRay χ ψ hideal hs


end ZeroFree

end ArtinPrimitiveRoots.A2
