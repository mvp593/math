import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart002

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

theorem zeroFreeAux_rows_omitted_factor_inverse_bound (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) {s : ℂ} (hs : 1 < s.re) (v : FinPlace F) :
    (1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0) ∧
      ‖(1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤ 2 := by
  have hnNat : 2 ≤ Ideal.absNorm v.asIdeal := by
    have hn := NumberField.HeightOneSpectrum.one_lt_absNorm v
    omega
  have hn0 : 0 < Ideal.absNorm v.asIdeal := by omega
  have hnreal : 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hnNat
  have hpow : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn0)]
    rfl
  have hpowle : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := by
    have hbase : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by linarith
    have hexp : -s.re ≤ (-1 : ℝ) := by linarith
    calc
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ = 1 / (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num,
          Real.rpow_neg (by positivity : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ)),
          Real.rpow_one]
        simp [one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnreal
  let α : ℂ := χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)
  have hα : ‖α‖ ≤ 1 / 2 := by
    dsimp [α]
    rw [norm_mul, hpow]
    calc
      _ ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (zeroFreeAux_rows_primeValue_norm_le_one χ hχ v)
          (Real.rpow_nonneg (by positivity) _)
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_left hpowle (by norm_num)
      _ = 1 / 2 := by ring
  have htriangle : (1 : ℝ) ≤ ‖(1 : ℂ) - α‖ + ‖α‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖((1 : ℂ) - α) + α‖ := by congr 1 <;> ring
      _ ≤ ‖(1 : ℂ) - α‖ + ‖α‖ := norm_add_le _ _
  have hlower : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - α‖ := by linarith
  constructor
  · intro hzero
    have hnorm : ‖(1 : ℂ) - α‖ = 0 := by rw [hzero]; simp
    rw [hnorm] at hlower
    norm_num at hlower
  · have hpos : 0 < ‖(1 : ℂ) - α‖ := by linarith
    change ‖((1 : ℂ) - α)⁻¹‖ ≤ 2
    rw [norm_inv]
    calc
      _ ≤ ((1 / 2 : ℝ))⁻¹ :=
        (inv_le_inv₀ hpos (by norm_num : 0 < (1 / 2 : ℝ))).2 hlower
      _ = 2 := by norm_num

theorem zeroFreeAux_rows_LS_inverse_bound (HA : HeckeAnalysis F) (S : SData F CE condη)
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (f : Ideal (𝓞 F))
    (hf : IsPrimitiveConductor χ f) {s : ℂ} (hs : 1 < s.re) :
    HA.LS S χ s ≠ 0 ∧
      ‖(HA.LS S χ s)⁻¹‖ ≤ (NumberField.dedekindZeta F s.re).re * 2 ^ S.Sf.card := by
  obtain ⟨m, ψ, hseries⟩ := zeroFreeAux_rows_heckeLSeries_eq_ray χ hχ f hf
  have hRay := Hecke.norm_LSeriesRay_le ψ hs
  have hcompleteEq : HA.L χ s = Hecke.LSeriesRay ψ s := by
    calc
      HA.L χ s = heckeLSeries χ s := HA.2.1 χ s hs
      _ = Hecke.LSeriesRay ψ s := hseries s hs
  have hcompleteNe : HA.L χ s ≠ 0 := by
    rw [hcompleteEq]
    exact hRay.2.1
  let P : ℂ := ∏ v ∈ S.Sf,
    (1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
  have hPne : P ≠ 0 := by
    dsimp [P]
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact (zeroFreeAux_rows_omitted_factor_inverse_bound χ hχ hs v).1
  have hPInv : ‖P⁻¹‖ ≤ 2 ^ S.Sf.card := by
    dsimp [P]
    rw [← Finset.prod_inv_distrib]
    calc
      _ ≤ ∏ v ∈ S.Sf, ‖(1 - χ.primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _v ∈ S.Sf, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro v hv
          exact norm_nonneg _
        · intro v hv
          exact (zeroFreeAux_rows_omitted_factor_inverse_bound χ hχ hs v).2
      _ = 2 ^ S.Sf.card := by simp
  have hLS_eq : HA.LS S χ s = HA.L χ s * P := rfl
  constructor
  · rw [hLS_eq]
    exact mul_ne_zero hcompleteNe hPne
  · rw [hLS_eq, mul_inv, norm_mul]
    have hcompleteInv : ‖(HA.L χ s)⁻¹‖ ≤ (NumberField.dedekindZeta F s.re).re := by
      rw [hcompleteEq]
      exact hRay.2.2
    have hzetaNonneg : 0 ≤ (NumberField.dedekindZeta F s.re).re :=
      le_trans (norm_nonneg _) hcompleteInv
    exact mul_le_mul hcompleteInv hPInv (norm_nonneg _) hzetaNonneg

theorem zeroFreeAux_rows_mellinWeight_norm (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) :
    ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ =
      Z ^ Estar ξ.re w.re z.re *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ := by
  have hXpos : 0 < Z ^ a := Real.rpow_pos_of_pos hZ a
  have hYpos : 0 < Z ^ b := Real.rpow_pos_of_pos hZ b
  have hXnorm : ‖((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)‖ =
      (Z ^ a) ^ (1 / 2 - z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
    simp
  have hZnorm : ‖(Z : ℂ) ^ (ξ + z - 1)‖ = Z ^ (ξ.re + z.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    simp
  have hYnorm : ‖((Z ^ b : ℝ) : ℂ) ^ (w - 1)‖ =
      (Z ^ b) ^ (w.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
    simp
  have hExponent :
      (Z ^ a) ^ (1 / 2 - z.re) * Z ^ (ξ.re + z.re - 1) *
        (Z ^ b) ^ (w.re - 1) = Z ^ Estar ξ.re w.re z.re := by
    calc
      (Z ^ a) ^ (1 / 2 - z.re) * Z ^ (ξ.re + z.re - 1) *
          (Z ^ b) ^ (w.re - 1) =
          Z ^ (a * (1 / 2 - z.re)) * Z ^ (ξ.re + z.re - 1) *
            Z ^ (b * (w.re - 1)) := by
              rw [Real.rpow_mul hZ.le, Real.rpow_mul hZ.le]
      _ = Z ^ (a * (1 / 2 - z.re) + (ξ.re + z.re - 1)) *
            Z ^ (b * (w.re - 1)) := by rw [← Real.rpow_add hZ]
      _ = Z ^ (a * (1 / 2 - z.re) + (ξ.re + z.re - 1) + b * (w.re - 1)) :=
            by rw [← Real.rpow_add hZ]
      _ = Z ^ Estar ξ.re w.re z.re := by
        congr 1
        simp [Estar, a, b, h0]
        ring_nf
  calc
    ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ =
        ((Z ^ a) ^ (1 / 2 - z.re) * Z ^ (ξ.re + z.re - 1) *
          (Z ^ b) ^ (w.re - 1)) *
          ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ := by
            unfold mellinWeight
            simp only [norm_mul, hXnorm, hZnorm, hYnorm]
            ring
    _ = Z ^ Estar ξ.re w.re z.re *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ := by
          rw [hExponent]

theorem zeroFreeAux_rows_rowKernel_norm_eq (Z : ℝ) (hZ : 0 < Z) (u : U.U)
    (ξ w z : ℂ) :
    ‖rowKernel R sd W η U HA HC u Z ξ w z‖ =
      Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ *
        ‖HA.LS S 1 (6 * z)‖ * ‖HA.LS S (U.kummer u) w‖ *
        ‖HC.H u ![ξ, w, z]‖ * ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ := by
  unfold rowKernel
  rw [div_eq_mul_inv]
  simp only [norm_mul]
  rw [zeroFreeAux_rows_mellinWeight_norm R sd W Z hZ ξ w z,
    Complex.norm_cpow_eq_rpow_re_of_pos (U.q_pos u)]
  simp only [Complex.neg_re]
  simp only [norm_mul]
  ring

theorem zeroFreeAux_rows_integrable_poly_decay {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-p)) := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ (-p)
  have hposBase : IntegrableOn (fun t : ℝ => (1 + t) ^ (-p)) (Set.Ioi 0) := by
    simpa [add_comm] using
      (integrableOn_add_rpow_Ioi_of_lt (a := -p) (c := 0) (m := 1)
        (by linarith) (by norm_num))
  have hpos : IntegrableOn g (Set.Ioi 0) := by
    apply hposBase.congr_fun
    · intro t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      change (1 + t) ^ (-p) = (1 + |t|) ^ (-p)
      rw [abs_of_pos htpos]
    · exact measurableSet_Ioi
  have hneg : IntegrableOn g (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [g, Function.comp_def] using hpos
  have hpos0 : IntegrableOn g (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hpos
  have hall : Integrable g := by
    rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union]
    exact ⟨hneg, hpos0⟩
  simpa [g] using hall


end ZeroFree

end ArtinPrimitiveRoots.A2
