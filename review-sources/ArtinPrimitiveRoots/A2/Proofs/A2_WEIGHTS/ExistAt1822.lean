import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1761

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pComplexMellin_vertical_decay
    (g : SchwartzMap ℂ ℂ) (l r A0 : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
      ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^
        ((σ : ℂ) + (τ : ℂ) * Complex.I) ∂A1.Theta.mulHaarC‖ ≤
          C * (1 + |τ|) ^ (-A0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt A0
  let gn : SchwartzMap ℂ ℂ := pRadialIter n g
  let I0 : ℝ := ∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ l ∂A1.Theta.mulHaarC
  let I1 : ℝ := ∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ r ∂A1.Theta.mulHaarC
  let J0 : ℝ := ∫ z : ℂ, ‖gn z‖ * Complex.normSq z ^ l ∂A1.Theta.mulHaarC
  let J1 : ℝ := ∫ z : ℂ, ‖gn z‖ * Complex.normSq z ^ r ∂A1.Theta.mulHaarC
  have hI0 : 0 ≤ I0 := by
    dsimp [I0]
    exact integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Complex.normSq_nonneg z) _)
  have hI1 : 0 ≤ I1 := by
    dsimp [I1]
    exact integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Complex.normSq_nonneg z) _)
  have hJ0 : 0 ≤ J0 := by
    dsimp [J0]
    exact integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Complex.normSq_nonneg z) _)
  have hJ1 : 0 ≤ J1 := by
    dsimp [J1]
    exact integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Complex.normSq_nonneg z) _)
  let C : ℝ := 2 ^ n * (I0 + I1 + J0 + J1 + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro σ τ hσl hσr
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hs : 0 < s.re := by dsimp [s]; simp; exact lt_of_lt_of_le hl hσl
  have hsRe : s.re = σ := by simp [s]
  have hsIm : s.im = τ := by simp [s]
  have hsExpr : ((σ : ℂ) + (τ : ℂ) * Complex.I) = s := by simp [s]
  rw [hsExpr]
  have hM : ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤ I0 + I1 := by
    calc
      _ ≤ ∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ σ ∂A1.Theta.mulHaarC := by
        simpa [hsRe] using pComplexMellin_norm_bound g s hs
      _ ≤ _ := by
        simpa [I0, I1] using pComplexWeighted_integral_strip_le g l r σ hl hlr hσl hσr
  have hN : ‖∫ z : ℂ, gn z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤ J0 + J1 := by
    calc
      _ ≤ ∫ z : ℂ, ‖gn z‖ * Complex.normSq z ^ σ ∂A1.Theta.mulHaarC := by
        simpa [hsRe] using pComplexMellin_norm_bound gn s hs
      _ ≤ _ := by
        simpa [J0, J1] using pComplexWeighted_integral_strip_le gn l r σ hl hlr hσl hσr
  have hIter := pComplexMellin_radialIter n g s hs
  change (∫ z : ℂ, gn z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC) = _ at hIter
  have hIterNorm :
      ‖∫ z : ℂ, gn z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ =
        ‖s‖ ^ n * ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ := by
    rw [hIter, norm_mul, norm_pow, norm_neg]
  have hτ : |τ| ≤ ‖s‖ := by rw [← hsIm]; exact Complex.abs_im_le_norm s
  let t : ℝ := |τ|
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hMsmall : ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤ I0 + I1 := hM
  by_cases hlarge : 1 ≤ t
  · have htpos : 0 < t := lt_of_lt_of_le zero_lt_one hlarge
    have hpowNorm : t ^ n ≤ ‖s‖ ^ n :=
      pow_le_pow_left₀ ht0 hτ n
    have hprod : t ^ n *
        ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤ J0 + J1 := by
      calc
        _ ≤ ‖s‖ ^ n *
            ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ :=
              mul_le_mul_of_nonneg_right hpowNorm (norm_nonneg _)
        _ = ‖∫ z : ℂ, gn z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ := hIterNorm.symm
        _ ≤ J0 + J1 := hN
    have hdiv :
        ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤
          (J0 + J1) / t ^ n := by
            apply (le_div_iff₀ (pow_pos htpos n)).2
            simpa [mul_comm] using hprod
    have hpower : (1 + t) ^ A0 ≤ 2 ^ n * t ^ n := by
      calc
        (1 + t) ^ A0 ≤ (2 * t) ^ A0 :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) hA0.le
        _ = 2 ^ A0 * t ^ A0 := Real.mul_rpow (by norm_num) (le_of_lt htpos)
        _ ≤ 2 ^ n * t ^ n := by
          apply mul_le_mul
          · simpa only [Real.rpow_natCast] using
              (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le)
          · simpa only [Real.rpow_natCast] using
              (Real.rpow_le_rpow_of_exponent_le hlarge hn.le)
          · positivity
          · positivity
    have hfactor : 1 / t ^ n ≤ 2 ^ n / (1 + t) ^ A0 := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) A0)).2
      calc
        (1 / t ^ n) * (1 + t) ^ A0 ≤ (1 / t ^ n) * (2 ^ n * t ^ n) :=
          mul_le_mul_of_nonneg_left hpower (by positivity)
        _ = 2 ^ n := by field_simp [pow_ne_zero n htpos.ne']
    have hbound : ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤
        (J0 + J1) * (2 ^ n / (1 + t) ^ A0) := by
      calc
        _ ≤ (J0 + J1) / t ^ n := hdiv
        _ ≤ (J0 + J1) * (2 ^ n / (1 + t) ^ A0) :=
          by
            calc
              _ = (J0 + J1) * (1 / t ^ n) := by rw [div_eq_mul_inv, one_div]
              _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)
    have hCbound :
        (J0 + J1) * (2 ^ n / (1 + t) ^ A0) ≤ C / (1 + t) ^ A0 := by
      have hbase : J0 + J1 ≤ I0 + I1 + J0 + J1 + 1 := by nlinarith [hI0, hI1]
      have hnum : (J0 + J1) * 2 ^ n ≤ C := by
        calc
          (J0 + J1) * 2 ^ n ≤ (I0 + I1 + J0 + J1 + 1) * 2 ^ n :=
            mul_le_mul_of_nonneg_right hbase (pow_nonneg (by norm_num) n)
          _ = C := by dsimp [C]; ring
      calc
        _ = ((J0 + J1) * 2 ^ n) / (1 + t) ^ A0 := by ring
        _ ≤ C / (1 + t) ^ A0 :=
          div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos (by positivity) A0).le
    have hcalc :
        ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤ C / (1 + t) ^ A0 := by
      calc
        ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤
            (J0 + J1) * (2 ^ n / (1 + t) ^ A0) := hbound
        _ ≤ C / (1 + t) ^ A0 := hCbound
    rw [Real.rpow_neg (by positivity)]
    simpa [t, div_eq_mul_inv] using hcalc
  · have htlt : t < 1 := lt_of_not_ge hlarge
    have hpowSmall : (1 + t) ^ A0 ≤ 2 ^ n := by
      calc
        (1 + t) ^ A0 ≤ 2 ^ A0 :=
          Real.rpow_le_rpow (by positivity) (by linarith) hA0.le
        _ ≤ 2 ^ n := by
          simpa only [Real.rpow_natCast] using
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le)
    have hfactor : 1 ≤ 2 ^ n / (1 + t) ^ A0 :=
      (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) A0)).2 (by simpa using hpowSmall)
    have hbound : ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤
        C / (1 + t) ^ A0 := by
      calc
        _ ≤ I0 + I1 := hMsmall
        _ ≤ (I0 + I1 + J0 + J1 + 1) * (2 ^ n / (1 + t) ^ A0) := by
          have hCbase : I0 + I1 ≤ I0 + I1 + J0 + J1 + 1 := by nlinarith [hJ0, hJ1]
          calc
            I0 + I1 ≤ I0 + I1 + J0 + J1 + 1 := hCbase
            _ = (I0 + I1 + J0 + J1 + 1) * 1 := by ring
            _ ≤ (I0 + I1 + J0 + J1 + 1) * (2 ^ n / (1 + t) ^ A0) :=
              mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = C / (1 + t) ^ A0 := by
          dsimp [C]
          ring
    rw [Real.rpow_neg (by positivity)]
    simpa [t, div_eq_mul_inv] using hbound


end ArtinPrimitiveRoots.Proofs.a2_weights_p
