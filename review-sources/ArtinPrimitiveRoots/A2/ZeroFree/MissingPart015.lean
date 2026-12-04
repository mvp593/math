import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart003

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

theorem zeroFreeAux_rows_weightW1hat_one_ne_zero : weightW1hat W 1 ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := W.W1_nonzero
  have him := (W.W1_nonnegative t).1
  have htsupport : t ∈ tsupport W.W1 := subset_tsupport W.W1 ht
  have htpos : 0 < t := W.W1_positive_support htsupport
  let f : ℝ → ℝ := fun x => (W.W1 x).re
  have hfcont : Continuous f := by
    exact Complex.continuous_re.comp W.W1_smooth.continuous
  have hfcompact : HasCompactSupport f := by
    change HasCompactSupport (fun x => Complex.re (W.W1 x))
    exact W.W1_compact.comp_left (by simp)
  have hfnonneg : ∀ x, 0 ≤ f x := fun x => (W.W1_nonnegative x).2
  have hfne : f t ≠ 0 := by
    intro hzero
    apply ht
    apply Complex.ext
    · simpa [f] using hzero
    · exact him
  have hfint : Integrable f := hfcont.integrable_of_hasCompactSupport hfcompact
  have hIntegralPos : 0 < (∫ x : ℝ, f x) :=
    hfcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcompact hfnonneg hfne
  have hfzero (x : ℝ) (hx : x ≤ 0) : f x = 0 := by
    by_contra hzero
    have hW : W.W1 x ≠ 0 := by
      intro hW
      apply hzero
      simp [f, hW]
    have hxSupport : x ∈ tsupport W.W1 := subset_tsupport W.W1 hW
    have hxpos := Set.mem_Ioi.mp (W.W1_positive_support hxSupport)
    exact (not_lt_of_ge hx) hxpos
  have hComplement : (∫ x : ℝ in (Set.Ioi 0)ᶜ, f x) = 0 := by
    calc
      _ = ∫ x : ℝ in (Set.Ioi 0)ᶜ, (0 : ℝ) := by
        apply setIntegral_congr_ae (measurableSet_Ioi.compl)
        exact Eventually.of_forall fun x hx => hfzero x (by simpa using hx)
      _ = 0 := by simp
  have hIoiEq :
      (∫ x : ℝ in Set.Ioi 0, f x) = (∫ x : ℝ, f x) := by
    have h := integral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi hfint
    rw [hComplement, add_zero] at h
    exact h
  have hIntegralIoiPos : 0 < (∫ x : ℝ in Set.Ioi 0, f x) := by
    rw [hIoiEq]
    exact hIntegralPos
  have hpoint (x : ℝ) (hx : x ∈ Set.Ioi 0) :
      W.W1 x * (x : ℂ) ^ (1 : ℂ) / (x : ℂ) = (f x : ℂ) := by
    have hW : W.W1 x = (f x : ℂ) := by
      apply Complex.ext
      · simp [f]
      · exact (W.W1_nonnegative x).1
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
    rw [hW]
    simp only [Complex.cpow_one]
    field_simp [hxne]
  have hWeight : weightW1hat W 1 = ∫ x : ℝ in Set.Ioi 0, (f x : ℂ) := by
    unfold weightW1hat
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpoint x hx
  rw [hWeight]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hIntegralIoiPos.ne'

theorem zeroFreeAux_rows_principalRS_ne_zero : HA.RS S ≠ 0 := by
  classical
  rcases HA.2 with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hpositive⟩
  have hRegular : HA.1.2 1 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    linarith
  have hFactor (v : FinPlace F) :
      1 - (Ideal.absNorm v.asIdeal : ℂ)⁻¹ ≠ 0 := by
    intro h
    have hinv : (Ideal.absNorm v.asIdeal : ℂ)⁻¹ = 1 :=
      (sub_eq_zero.mp h).symm
    have hcast : (Ideal.absNorm v.asIdeal : ℂ) = 1 := inv_eq_one.mp hinv
    have hNat : Ideal.absNorm v.asIdeal = 1 := by exact_mod_cast hcast
    have hlarge := NumberField.HeightOneSpectrum.one_lt_absNorm v
    omega
  unfold HeckeAnalysis.RS
  exact mul_ne_zero hRegular (Finset.prod_ne_zero_iff.mpr fun v hv => hFactor v)

theorem zeroFreeAux_rows_principalConstant_ne_zero (hWeight : WeightSpec R sd W) :
    principalConstant R sd W HA ≠ 0 := by
  rcases hWeight with ⟨_, hM⟩
  have hRS := zeroFreeAux_rows_principalRS_ne_zero (S := S) (HA := HA)
  have hW := zeroFreeAux_rows_weightW1hat_one_ne_zero (W := W)
  unfold principalConstant
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hRS) (by norm_num)) hM) hW

theorem zeroFreeAux_rows_principalKernel_eq (Z : ℝ) (ξ w z : ℂ) :
    rowKernel R sd W η U HA HC U.one Z ξ w z =
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
        HA.LS S 1 (6 * z) * HA.LS S 1 w * HC.H U.one ![ξ, w, z] /
          HA.LS S η ξ := by
  have honeInv : (1 : HeckeChar F)⁻¹ = 1 := by
    ext x
    change (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = (1 : ℂ)
    simp
  have hk : U.kummer U.one = 1 := FrequencyData.kummer_one U
  have hmulOne : η * (1 : HeckeChar F) = η := by
    ext x
    change (((η x : ℂˣ) * (1 : ℂˣ) : ℂˣ) : ℂ) = ((η x : ℂˣ) : ℂ)
    simp
  simp [rowKernel, rowTwist, U.q_one, hk, honeInv, hmulOne]
  <;> ring

theorem zeroFreeAux_rows_principalKernel_norm_bound_of_factors (Z : ℝ) (hZ : 0 < Z)
    (ξ w z : ℂ) (CM CZ CW CH CI : ℝ)
    (hCM : 0 ≤ CM) (hCZ : 0 ≤ CZ) (hCW : 0 ≤ CW) (hCH : 0 ≤ CH) (hCI : 0 ≤ CI)
    (hM : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤ CM)
    (hZeta : ‖HA.LS S 1 (6 * z)‖ ≤ CZ)
    (hW : ‖HA.LS S 1 w‖ ≤ CW)
    (hH : ‖HC.H U.one ![ξ, w, z]‖ ≤ CH)
    (hInv : ‖(HA.LS S η ξ)⁻¹‖ ≤ CI) :
    ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
      Z ^ Estar ξ.re w.re z.re * CM * CZ * CW * CH * CI := by
  have hk : U.kummer U.one = 1 := FrequencyData.kummer_one U
  have honeInv : (1 : HeckeChar F)⁻¹ = 1 := by
    ext x
    change (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = (1 : ℂ)
    simp
  have hmulOne : η * (1 : HeckeChar F) = η := by
    ext x
    change (((η x : ℂˣ) * (1 : ℂˣ) : ℂˣ) : ℂ) = ((η x : ℂˣ) : ℂ)
    simp
  have htw : rowTwist η U U.one = η := by
    simp [rowTwist, hk, honeInv, hmulOne]
  rw [zeroFreeAux_rows_rowKernel_norm_eq R sd W η U HA HC Z hZ U.one ξ w z]
  rw [U.q_one, hk, htw]
  simp only [Real.one_rpow, one_mul, mul_one]
  have hprod :
      ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ *
        ‖HA.LS S 1 (6 * z)‖ * ‖HA.LS S 1 w‖ *
        ‖HC.H U.one ![ξ, w, z]‖ * ‖(HA.LS S η ξ)⁻¹‖ ≤
          CM * CZ * CW * CH * CI := by
    gcongr
  calc
    _ = Z ^ Estar ξ.re w.re z.re *
        (‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ *
          ‖HA.LS S 1 (6 * z)‖ * ‖HA.LS S 1 w‖ *
          ‖HC.H U.one ![ξ, w, z]‖ * ‖(HA.LS S η ξ)⁻¹‖) := by ring
    _ ≤ Z ^ Estar ξ.re w.re z.re * (CM * CZ * CW * CH * CI) :=
      mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hZ.le _)
    _ = Z ^ Estar ξ.re w.re z.re * CM * CZ * CW * CH * CI := by ring

theorem zeroFreeAux_rows_principal_kernel_bound_of_height_bounds
    (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) (AF pZ pW : ℝ)
    (CM CZ CW CH CI : ℝ)
    (hCM : 0 ≤ CM) (hCZ : 0 ≤ CZ) (hCW : 0 ≤ CW) (hCH : 0 ≤ CH) (hCI : 0 ≤ CI)
    (hM : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
      CM * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-pZ) *
        (1 + |w.im|) ^ (-pW))
    (hZeta : ‖HA.LS S 1 (6 * z)‖ ≤ CZ * (2 + |z.im|) ^ AF)
    (hW : ‖HA.LS S 1 w‖ ≤ CW * (2 + |w.im|) ^ AF)
    (hH : ‖HC.H U.one ![ξ, w, z]‖ ≤ CH)
    (hInv : ‖(HA.LS S η ξ)⁻¹‖ ≤ CI) :
    ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
      Z ^ Estar ξ.re w.re z.re * CM * CZ * CW * CH * CI *
        Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-pZ) * (1 + |w.im|) ^ (-pW) *
            (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF := by
  have hMnonneg : 0 ≤ CM * Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-pZ) * (1 + |w.im|) ^ (-pW) := by positivity
  let CZ' : ℝ := CZ * (2 + |z.im|) ^ AF
  let CW' : ℝ := CW * (2 + |w.im|) ^ AF
  have hCZ' : 0 ≤ CZ' := by dsimp [CZ']; positivity
  have hCW' : 0 ≤ CW' := by dsimp [CW']; positivity
  have hfactor := zeroFreeAux_rows_principalKernel_norm_bound_of_factors R sd W η U HA HC Z hZ ξ w z
    (CM * Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-pZ) * (1 + |w.im|) ^ (-pW)) CZ' CW' CH CI
    hMnonneg hCZ' hCW' hCH hCI hM hZeta hW hH hInv
  calc
    _ ≤ Z ^ Estar ξ.re w.re z.re *
        (CM * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-pZ) *
          (1 + |w.im|) ^ (-pW)) * CZ' * CW' * CH * CI := hfactor
    _ = Z ^ Estar ξ.re w.re z.re * CM * CZ * CW * CH * CI *
        Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-pZ) * (1 + |w.im|) ^ (-pW) *
            (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF := by
      dsimp [CZ', CW']
      ring


end ZeroFree

end ArtinPrimitiveRoots.A2
