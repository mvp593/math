import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart031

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
theorem zeroFreeAux_rowKernel_integrable_of_gaussian_bound (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ)
    (hξ : 998 / 1000 ≤ ξ.re) (B0 : ℝ)
    (hBound : ∀ t : ℝ × ℝ,
      ‖rowKernel R sd W η U HA HC u Z ξ
        ((3 / 1000 : ℂ) + t.1 * Complex.I) ((4 / 10 : ℂ) + t.2 * Complex.I)‖ ≤
          B0 * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) * (1 + |t.1|) ^ (-3 : ℝ)) :
    Integrable (fun t : ℝ × ℝ => rowKernel R sd W η U HA HC u Z ξ
      ((3 / 1000 : ℂ) + t.1 * Complex.I) ((4 / 10 : ℂ) + t.2 * Complex.I)) := by
  have hW : Integrable (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) := by
    have hh : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
    simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) hh)
  have hG : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hProd : Integrable (fun t : ℝ × ℝ =>
      (1 + |t.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) :=
    hW.mul_prod hG
  have hMajorant : Integrable (fun t : ℝ × ℝ =>
      B0 * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) * (1 + |t.1|) ^ (-3 : ℝ)) := by
    have h := hProd.const_mul B0
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hCont := zeroFreeAux_rowKernel_continuous_wz (R := R) (sd := sd) (W := W) (η := η)
    (U := U) (HA := HA) (HC := HC) hEuler u hu Z hZ ξ hξ
  refine hMajorant.mono' hCont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hBound

theorem zeroFreeAux_vertical_pair_eq_integral_prod {σw σz : ℝ} (f : ℂ → ℂ → ℂ)
    (hf : Integrable (fun t : ℝ × ℝ =>
      f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I))) :
    vertical σw (fun w => vertical σz (fun z => f w z)) =
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ∫ t : ℝ × ℝ, f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I) := by
  unfold vertical
  rw [integral_const_mul, integral_integral hf]
  let J : ℂ := ∫ t : ℝ × ℝ,
    f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)
  change (1 / (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * J) =
    (1 / (2 * Real.pi) : ℂ) ^ 2 * J
  ring

theorem zeroFreeAux_vertical_pair_norm_le_integral_norm {σw σz : ℝ} (f : ℂ → ℂ → ℂ)
    (hf : Integrable (fun t : ℝ × ℝ =>
      f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I))) :
    ‖vertical σw (fun w => vertical σz (fun z => f w z))‖ ≤
      ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ *
        ∫ t : ℝ × ℝ, ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ := by
  rw [zeroFreeAux_vertical_pair_eq_integral_prod f hf, norm_mul]
  have hnorm := norm_integral_le_integral_norm
    (μ := volume.prod volume)
    (fun t : ℝ × ℝ => f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I))
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

theorem zeroFreeAux_double_height_integral_bound {σw σz : ℝ} (f : ℂ → ℂ → ℂ)
    (hf : Integrable (fun t : ℝ × ℝ =>
      f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)) (volume.prod volume))
    (A0 Ac A1 C0 Cc T : ℝ) (hA0 : 0 < A0) (hAc : 0 < Ac) (hAcA0 : Ac ≤ A0)
    (hC0 : 0 ≤ C0) (hCc : 0 ≤ Cc)
    (hbound : ∀ t : ℝ × ℝ,
      ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ ≤
        C0 * Real.exp (-((T + t.2) ^ 2)) * (1 + |t.2|) ^ (-A0) *
          (1 + |t.1|) ^ (-3 : ℝ))
    (hconv : ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-Ac) ≤
      Cc * (1 + |T|) ^ (-A1)) :
    ∫ t : ℝ × ℝ, ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ ≤
      C0 * (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * Cc * (1 + |T|) ^ (-A1) := by
  have hW : Integrable (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) := by
    have hh : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
    simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) hh)
  let fz (v : ℝ) := Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-A0)
  let fzc (v : ℝ) := Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-Ac)
  have hGauss : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hshift (v : ℝ) : Real.exp (-((T + v) ^ 2)) ≤
      Real.exp (T ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
    zeroFreeAux_gaussian_shift_bound T v
  have hFz : Integrable fz := by
    have hmajorant := hGauss.const_mul (Real.exp (T ^ 2))
    refine hmajorant.mono' ?_ ?_
    · fun_prop
    · filter_upwards [] with v
      dsimp [fz]
      have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
      have hpow0 : (-A0 : ℝ) ≤ 0 := by linarith
      calc
        _ ≤ Real.exp (-((T + v) ^ 2)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          calc
            _ ≤ Real.exp (-((T + v) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos hv hpow0)
                (Real.exp_pos (-(T + v) ^ 2)).le
            _ = _ := by ring
        _ ≤ _ := hshift v
  have hFzc : Integrable fzc := by
    have hmajorant := hGauss.const_mul (Real.exp (T ^ 2))
    refine hmajorant.mono' ?_ ?_
    · fun_prop
    · filter_upwards [] with v
      dsimp [fzc]
      have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
      have hpow0 : (-Ac : ℝ) ≤ 0 := by linarith
      calc
        _ ≤ Real.exp (-((T + v) ^ 2)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          calc
            _ ≤ Real.exp (-((T + v) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos hv hpow0)
                (Real.exp_pos (-(T + v) ^ 2)).le
            _ = _ := by ring
        _ ≤ _ := hshift v
  have hfzle : ∀ v, fz v ≤ fzc v := by
    intro v
    dsimp [fz, fzc]
    have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
    have hexp : (-A0 : ℝ) ≤ -Ac := neg_le_neg hAcA0
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hv hexp)
      (Real.exp_pos _).le
  have hIle : (∫ v : ℝ, fz v) ≤ Cc * (1 + |T|) ^ (-A1) := by
    exact (integral_mono hFz hFzc hfzle).trans hconv
  have hProd : Integrable (fun t : ℝ × ℝ =>
      (1 + |t.1|) ^ (-3 : ℝ) * fz t.2) := hW.mul_prod hFz
  have hProdBound :
      ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2 ≤
        (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * (Cc * (1 + |T|) ^ (-A1)) := by
    calc
      _ = (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * ∫ v : ℝ, fz v := by
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact MeasureTheory.integral_prod_mul
          (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) fz
      _ ≤ _ := mul_le_mul_of_nonneg_left hIle
        (integral_nonneg (fun _ => by positivity))
  have hMajorant : Integrable (fun t : ℝ × ℝ =>
      C0 * ((1 + |t.1|) ^ (-3 : ℝ) * fz t.2)) := hProd.const_mul C0
  calc
    _ ≤ ∫ t : ℝ × ℝ, C0 * ((1 + |t.1|) ^ (-3 : ℝ) * fz t.2) :=
      integral_mono (hf.norm) hMajorant (fun t => by
        simpa [fz, mul_assoc, mul_left_comm, mul_comm] using hbound t)
    _ = C0 * ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2 := by
      rw [integral_const_mul]
    _ ≤ C0 * ((∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) *
        (Cc * (1 + |T|) ^ (-A1))) :=
          mul_le_mul_of_nonneg_left hProdBound (by positivity)
    _ = _ := by ring

theorem zeroFreeAux_vertical_pair_height_bound {σw σz : ℝ} (f : ℂ → ℂ → ℂ)
    (hf : Integrable (fun t : ℝ × ℝ =>
      f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)) (volume.prod volume))
    (A0 Ac A1 C0 Cc T : ℝ) (hA0 : 0 < A0) (hAc : 0 < Ac) (hAcA0 : Ac ≤ A0)
    (hC0 : 0 ≤ C0) (hCc : 0 ≤ Cc)
    (hbound : ∀ t : ℝ × ℝ,
      ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ ≤
        C0 * Real.exp (-((T + t.2) ^ 2)) * (1 + |t.2|) ^ (-A0) *
          (1 + |t.1|) ^ (-3 : ℝ))
    (hconv : ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-Ac) ≤
      Cc * (1 + |T|) ^ (-A1)) :
    ‖vertical σw (fun w => vertical σz (fun z => f w z))‖ ≤
      ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ * C0 *
        (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * Cc * (1 + |T|) ^ (-A1) := by
  have hW : Integrable (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) := by
    have hh : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
    simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) hh)
  let fz (v : ℝ) := Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-A0)
  let fzc (v : ℝ) := Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-Ac)
  have hGauss : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hshift (v : ℝ) : Real.exp (-((T + v) ^ 2)) ≤
      Real.exp (T ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
    zeroFreeAux_gaussian_shift_bound T v
  have hFz : Integrable fz := by
    have hmajorant := hGauss.const_mul (Real.exp (T ^ 2))
    refine hmajorant.mono' ?_ ?_
    · fun_prop
    · filter_upwards [] with v
      dsimp [fz]
      have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
      have hpow0 : (-A0 : ℝ) ≤ 0 := by linarith
      calc
        _ ≤ Real.exp (-((T + v) ^ 2)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          calc
            _ ≤ Real.exp (-((T + v) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos hv hpow0)
                (Real.exp_pos (-(T + v) ^ 2)).le
            _ = _ := by ring
        _ ≤ _ := hshift v
  have hFzc : Integrable fzc := by
    have hmajorant := hGauss.const_mul (Real.exp (T ^ 2))
    refine hmajorant.mono' ?_ ?_
    · fun_prop
    · filter_upwards [] with v
      dsimp [fzc]
      have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
      have hpow0 : (-Ac : ℝ) ≤ 0 := by linarith
      calc
        _ ≤ Real.exp (-((T + v) ^ 2)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          calc
            _ ≤ Real.exp (-((T + v) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos hv hpow0)
                (Real.exp_pos (-(T + v) ^ 2)).le
            _ = _ := by ring
        _ ≤ _ := hshift v
  have hfzle : ∀ v, fz v ≤ fzc v := by
    intro v
    dsimp [fz, fzc]
    have hv : 1 ≤ 1 + |v| := by nlinarith [abs_nonneg v]
    have hexp : (-A0 : ℝ) ≤ -Ac := neg_le_neg hAcA0
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hv hexp)
      (Real.exp_pos _).le
  have hIle : (∫ v : ℝ, fz v) ≤ Cc * (1 + |T|) ^ (-A1) := by
    have h := integral_mono hFz hFzc hfzle
    exact h.trans hconv
  have hProd : Integrable (fun t : ℝ × ℝ =>
      (1 + |t.1|) ^ (-3 : ℝ) * fz t.2) := hW.mul_prod hFz
  have hProdBound :
      ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2 ≤
        (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * (Cc * (1 + |T|) ^ (-A1)) := by
    calc
      _ = (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * ∫ v : ℝ, fz v := by
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact MeasureTheory.integral_prod_mul
          (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) fz
      _ ≤ _ := mul_le_mul_of_nonneg_left hIle
        (integral_nonneg (fun _ => by positivity))
  have hMajorant : Integrable (fun t : ℝ × ℝ =>
      C0 * ((1 + |t.1|) ^ (-3 : ℝ) * fz t.2)) := hProd.const_mul C0
  have hsumInt :
      ∫ t : ℝ × ℝ, ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ ≤
        C0 * ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2 := by
    calc
      _ ≤ ∫ t : ℝ × ℝ, C0 * ((1 + |t.1|) ^ (-3 : ℝ) * fz t.2) :=
        integral_mono (hf.norm) hMajorant (fun t => by
          simpa [fz, mul_assoc, mul_left_comm, mul_comm] using hbound t)
      _ = C0 * ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2 := by
        rw [integral_const_mul]
  have hvert := zeroFreeAux_vertical_pair_norm_le_integral_norm f hf
  calc
    ‖vertical σw (fun w => vertical σz (fun z => f w z))‖ ≤
        ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ *
          ∫ t : ℝ × ℝ, ‖f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)‖ := hvert
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ *
        (C0 * ∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2) :=
          mul_le_mul_of_nonneg_left hsumInt (norm_nonneg _)
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ * C0 *
        (∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * Cc * (1 + |T|) ^ (-A1) := by
      calc
        _ = (‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ * C0) *
            (∫ t : ℝ × ℝ, (1 + |t.1|) ^ (-3 : ℝ) * fz t.2) := by ring
        _ ≤ (‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ * C0) *
            ((∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)) * (Cc * (1 + |T|) ^ (-A1))) :=
              mul_le_mul_of_nonneg_left hProdBound (by positivity)
        _ = _ := by ring


end ZeroFree

end ArtinPrimitiveRoots.A2
