import ArtinPrimitiveRoots.A2.ZeroFree.MissingEulerFactors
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

variable (ZD : ZeroDensityData η U HA)
/-- Actual central part of the good rows after the truncated ξ shift. -/
def goodCentral (rows : Finset U.U) (T Z : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in Set.Icc (-(T ^ ZD.ρ)) (T ^ ZD.ρ),
    vertical (3 / 1000) (fun w => vertical (4 / 10) (fun z =>
      ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z (998 / 1000 + t * Complex.I) w z))

theorem zeroFreeAux_mellinWeight_norm_exact (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) :
    ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ =
      Z ^ Estar ξ.re w.re z.re *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ := by
  let p₁ : ℂ := ((Z ^ a : ℝ) : ℂ) ^ (1 / 2 - z)
  let p₂ : ℂ := (Z : ℂ) ^ (ξ + z - 1)
  let p₃ : ℂ := ((Z ^ b : ℝ) : ℂ) ^ (w - 1)
  let p₄ : ℂ := Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w
  have hprod : ‖((p₁ * p₂) * p₃) * p₄‖ = ((‖p₁‖ * ‖p₂‖) * ‖p₃‖) * ‖p₄‖ := by
    calc
      _ = ‖(p₁ * p₂) * p₃‖ * ‖p₄‖ := norm_mul _ _
      _ = (‖p₁ * p₂‖ * ‖p₃‖) * ‖p₄‖ := by rw [norm_mul]
      _ = ((‖p₁‖ * ‖p₂‖) * ‖p₃‖) * ‖p₄‖ := by rw [norm_mul]
  have hp₁ : ‖p₁‖ = (Z ^ a) ^ (1 / 2 - z.re) := by
    dsimp [p₁]
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos
      (Real.rpow_pos_of_pos hZ a) (1 / 2 - z)
  have hp₂ : ‖p₂‖ = Z ^ (ξ.re + z.re - 1) := by
    dsimp [p₂]
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hZ (ξ + z - 1)
  have hp₃ : ‖p₃‖ = (Z ^ b) ^ (w.re - 1) := by
    dsimp [p₃]
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos
      (Real.rpow_pos_of_pos hZ b) (w - 1)
  have hpow : (Z ^ a) ^ (1 / 2 - z.re) * Z ^ (ξ.re + z.re - 1) *
      (Z ^ b) ^ (w.re - 1) = Z ^ Estar ξ.re w.re z.re := by
    rw [← Real.rpow_mul hZ.le, ← Real.rpow_mul hZ.le,
      ← Real.rpow_add hZ, ← Real.rpow_add hZ]
    congr 1
    dsimp [Estar, h0]
    ring
  calc
    ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ = ‖((p₁ * p₂) * p₃) * p₄‖ := by
      unfold mellinWeight
      congr 1
      simp only [p₁, p₂, p₃, p₄]
      ring
    _ = Z ^ Estar ξ.re w.re z.re * ‖p₄‖ := by
      rw [hprod, hp₁, hp₂, hp₃, hpow]

theorem zeroFreeAux_absorb_kummer_height (AF Adec t : ℝ) (hAF : 0 ≤ AF)
    (hGap : AF + 3 ≤ Adec) :
    (1 + |t|) ^ (-Adec) * (2 + |t|) ^ AF ≤
      2 ^ AF * (1 + |t|) ^ (-3 : ℝ) := by
  have hbase : 1 ≤ 1 + |t| := by nlinarith [abs_nonneg t]
  have htwopow : (2 + |t|) ^ AF ≤ (2 * (1 + |t|)) ^ AF := by
    apply Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t]) hAF
  rw [Real.mul_rpow (by norm_num) (by positivity)] at htwopow
  calc
    _ ≤ (1 + |t|) ^ (-Adec) *
        (2 ^ AF * (1 + |t|) ^ AF) :=
      mul_le_mul_of_nonneg_left htwopow (Real.rpow_nonneg (by positivity) _)
    _ = 2 ^ AF * ((1 + |t|) ^ (-Adec) * (1 + |t|) ^ AF) := by ring
    _ = 2 ^ AF * (1 + |t|) ^ (-Adec + AF) := by
      rw [← Real.rpow_add (by positivity)]
    _ ≤ 2 ^ AF * (1 + |t|) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase (by linarith))
        (Real.rpow_nonneg (by norm_num) _)

theorem zeroFreeAux_gaussian_shift_bound (x t : ℝ) :
    Real.exp (-((x + t) ^ 2)) ≤ Real.exp (x ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have hquad : t ^ 2 / 2 - x ^ 2 ≤ (x + t) ^ 2 := by
    nlinarith [sq_nonneg (t + 2 * x)]
  calc
    Real.exp (-((x + t) ^ 2)) ≤ Real.exp (x ^ 2 - (1 / 2 : ℝ) * t ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hquad]
    _ = Real.exp (x ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem zeroFreeAux_rowKernel_norm_exact (u : U.U) (Z : ℝ) (ξ w z : ℂ) :
    ‖rowKernel R sd W η U HA HC u Z ξ w z‖ =
      ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ *
        (U.q u) ^ (-z.re) * ‖HA.LS S 1 (6 * z)‖ *
          ‖HA.LS S (U.kummer u) w‖ * ‖HC.H u ![ξ, w, z]‖ *
            ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ := by
  have hnum :
      ‖(((mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
          (U.q u : ℂ) ^ (-z)) * HA.LS S 1 (6 * z)) *
          HA.LS S (U.kummer u) w) * HC.H u ![ξ, w, z]‖ =
        ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z‖ *
          ‖(U.q u : ℂ) ^ (-z)‖ * ‖HA.LS S 1 (6 * z)‖ *
          ‖HA.LS S (U.kummer u) w‖ * ‖HC.H u ![ξ, w, z]‖ := by
    simp only [norm_mul]
  unfold rowKernel
  rw [norm_div, hnum,
    Complex.norm_cpow_eq_rpow_re_of_pos (U.q_pos u)]
  rw [div_eq_mul_inv, norm_inv]
  simp only [Complex.neg_re]

theorem zeroFreeAux_exists_minimal_conductor (χ : HeckeChar F) (m : Ideal (𝓞 F))
    (hm0 : m ≠ ⊥) (hmc : χ.ConductorDvd m) :
    ∃ f : Ideal (𝓞 F), IsPrimitiveConductor χ f ∧ Ideal.absNorm f ≤ Ideal.absNorm m := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ f : Ideal (𝓞 F), f ≠ ⊥ ∧ χ.ConductorDvd f ∧ Ideal.absNorm f = n
  have hP : ∃ n, P n := ⟨Ideal.absNorm m, m, hm0, hmc, rfl⟩
  let n₀ := Nat.find hP
  have h₀ : P n₀ := Nat.find_spec hP
  obtain ⟨f, hf0, hfc, hfn⟩ := h₀
  refine ⟨f, ⟨hf0, hfc, ?_⟩, ?_⟩
  · intro g hg0 hgc
    have hmin := Nat.find_min' hP ⟨g, hg0, hgc, rfl⟩
    omega
  · have hmin := Nat.find_min' hP ⟨m, hm0, hmc, rfl⟩
    omega

theorem zeroFreeAux_kummer_finiteOrder (u : U.U) (hη : IsOfFinOrder η) :
    IsOfFinOrder (U.kummer u) := by
  obtain ⟨m, hm, hηpow⟩ := (isOfFinOrder_iff_pow_eq_one.mp hη)
  obtain ⟨n, hn, hωpow⟩ :=
    (isOfFinOrder_iff_pow_eq_one.mp (U.omega_finiteOrder u))
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  ext x
  have hηx : (η x) ^ m = 1 := by
    simpa using congrArg (fun f : HeckeChar F => f x) hηpow
  have hωx : (U.omega u x) ^ n = 1 := by
    simpa using congrArg (fun f : HeckeChar F => f x) hωpow
  have hrel : U.omega u x = η x * (U.kummer u x)⁻¹ :=
    congrArg (fun f : HeckeChar F => f x) (U.omega_induces_twist u)
  have hηxn : (η x) ^ (m * n) = 1 := by
    rw [pow_mul, hηx, one_pow]
  have hωxn : (U.omega u x) ^ (m * n) = 1 := by
    rw [Nat.mul_comm m n, pow_mul, hωx, one_pow]
  have hprod : (U.omega u x) ^ (m * n) =
      (η x) ^ (m * n) * ((U.kummer u x) ^ (m * n))⁻¹ := by
    rw [hrel, mul_pow, inv_pow]
  have hκinv : ((U.kummer u x) ^ (m * n))⁻¹ = 1 := by
    have h := hprod
    rw [hωxn, hηxn] at h
    simpa using h.symm
  have hκpow : (U.kummer u x) ^ (m * n) = 1 := inv_eq_one.mp hκinv
  change ((U.kummer u ^ (m * n)) x : ℂ) = 1
  rw [ContinuousMonoidHom.pow_apply]
  exact congrArg (fun y : ℂˣ => (y : ℂ)) hκpow

theorem zeroFreeAux_omittedEulerFactors_norm_le (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    (s : ℂ) (hs : 0 < s.re) :
    ‖∏ v ∈ S.Sf, (1 - χ.primeValue v *
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ ≤ 2 ^ S.Sf.card := by
  have hfactor (v : FinPlace F) (hv : v ∈ S.Sf) :
      ‖1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 2 := by
    have hq : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      exact Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) _
    have hsmall : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith [hs])
    have hprime : ‖χ.primeValue v‖ ≤ 1 := zeroFreeAux_primeValue_norm_le_one χ hχ v
    have hpowerNorm : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [hpow]
      exact hsmall
    have hmul : ‖χ.primeValue v‖ *
        ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 1 := by
      calc
        _ ≤ 1 * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right hprime (norm_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hpowerNorm (by norm_num)
        _ = 1 := by norm_num
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖χ.primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + ‖χ.primeValue v‖ *
          ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by simp
      _ ≤ 1 + 1 := by nlinarith [hmul]
      _ = 2 := by norm_num
  calc
    _ ≤ ∏ v ∈ S.Sf, ‖1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _v ∈ S.Sf, (2 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro v hv
        positivity
      · intro v hv
        exact hfactor v hv
    _ = 2 ^ S.Sf.card := by simp


end ZeroFree

end ArtinPrimitiveRoots.A2
