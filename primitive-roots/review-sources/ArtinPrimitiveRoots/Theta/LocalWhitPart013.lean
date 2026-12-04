import ArtinPrimitiveRoots.Theta.LocalWhitPart012

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_localCoeff_jacquet_surjective (L : FinLocalCover D H v) (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v) (s : ℂ) (z : T.V) :
    ∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      (∀ y, ∫ t, A.ψ v (-((y : v.adicCompletion F) * t)) • φ t ∂μ.μ =
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ => z) y) ∧
      IsSection L T s (bigCell L T s φ) ∧ jacquet L A μ (bigCell L T s φ) = z := by
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  let _ : NormedField K := inferInstance
  let _ : Finite (IsLocalRing.ResidueField O) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing O),
        inferInstanceAs (Finite (IsLocalRing.ResidueField O))⟩
  have hset : (O : Set K) = Metric.closedBall (0 : K) 1 := by
    change (↑((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer) : Set K) = _
    exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := K)
  have hcompact : IsCompact (O : Set K) := by
    rw [hset]
    exact hproper.isCompact_closedBall 0 1
  have hopen : IsOpen (O : Set K) := Valued.isOpen_valuationSubring K
  obtain ⟨φ, hφ, hφc, hhat⟩ := exists_fourier_indicator A μ O hcompact hopen z
  have h1O : (1 : K) ∈ O := by
    simp [O]
  refine ⟨φ, hφ, hφc, hhat, bigCell_isSection L T s φ hφ hφc, ?_⟩
  have hJ := jacquet_bigCell L T A μ s φ hφ hφc (1 : Kˣ)
  rw [L.a_one] at hJ
  have hFourier : ∫ t, A.ψ v (-t) • φ t ∂μ.μ = z := by
    simpa [h1O] using hhat (1 : K)
  simp only [Units.val_one, one_mul] at hJ
  rw [hFourier] at hJ
  have htr : rtr (1 : L.L) (bigCell L T s φ) = bigCell L T s φ := by
    funext g
    simp [rtr]
  rw [htr] at hJ
  simpa [absFin_eq_norm, T.σa_one] using hJ

theorem localWhitAux_localCoeff_nbar_mul_n_bruhat (L : FinLocalCover D H v)
    (x y : v.adicCompletion F) (hx : x ≠ 0) :
    L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) =
      L.n (Multiplicative.ofAdd (((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) *
        L.a (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) * L.w *
          L.n (Multiplicative.ofAdd
            ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y)) := by
  let u : (v.adicCompletion F)ˣ := Units.mk0 x hx
  have hu : (u : v.adicCompletion F) = x := rfl
  let ui : v.adicCompletion F := ↑(u⁻¹)
  have hnbw : L.nbar (Multiplicative.ofAdd ui) * L.w =
      L.w * L.n (Multiplicative.ofAdd ui) := by
    have h := L.w_n_w ui
    calc
      _ = (L.w * L.n (Multiplicative.ofAdd ui) * L.w) * L.w := by
        rw [← h]
      _ = (L.w * L.n (Multiplicative.ofAdd ui)) * (L.w * L.w) := by
        simp [mul_assoc]
      _ = L.w * L.n (Multiplicative.ofAdd ui) := by rw [L.w_sq, mul_one]
  have hbr : L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) =
      L.n (Multiplicative.ofAdd ui) *
        L.a (-u⁻¹ * u⁻¹) * L.w *
          L.n (Multiplicative.ofAdd (ui + y)) := by
    calc
      _ = L.w * L.n (Multiplicative.ofAdd x) * L.w * L.n (Multiplicative.ofAdd y) := by
        rw [← L.w_n_w x]
      _ = L.n (Multiplicative.ofAdd ui) *
            L.a (-u⁻¹ * u⁻¹) * L.nbar (Multiplicative.ofAdd ui) *
            L.w * L.n (Multiplicative.ofAdd y) := by
        rw [← hu, L.lift_wn u]
        simp [ui, mul_assoc]
      _ = (L.n (Multiplicative.ofAdd ui) * L.a (-u⁻¹ * u⁻¹)) *
            (L.nbar (Multiplicative.ofAdd ui) * L.w) * L.n (Multiplicative.ofAdd y) := by
        simp [mul_assoc]
      _ = (L.n (Multiplicative.ofAdd ui) * L.a (-u⁻¹ * u⁻¹)) *
            (L.w * L.n (Multiplicative.ofAdd ui)) * L.n (Multiplicative.ofAdd y) := by
        rw [hnbw]
      _ = L.n (Multiplicative.ofAdd ui) * L.a (-u⁻¹ * u⁻¹) * L.w *
            L.n (Multiplicative.ofAdd ui) * L.n (Multiplicative.ofAdd y) := by
        simp [mul_assoc]
      _ = L.n (Multiplicative.ofAdd ui) * L.a (-u⁻¹ * u⁻¹) * L.w *
            (L.n (Multiplicative.ofAdd ui) * L.n (Multiplicative.ofAdd y)) := by
        simp [mul_assoc]
      _ = L.n (Multiplicative.ofAdd ui) * L.a (-u⁻¹ * u⁻¹) * L.w *
            L.n (Multiplicative.ofAdd (ui + y)) := by
        rw [← map_mul L.n]
        rfl
  simpa [u, ui, hu] using hbr

theorem localWhitAux_localCoeff_bigCell_nbar_mul_n (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (φ : v.adicCompletion F → T.V)
    (x y : v.adicCompletion F) (hx : x ≠ 0) :
    bigCell L T s φ (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) =
      ((absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s)) •
        T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹))
          (φ (((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y))) := by
  let u : (v.adicCompletion F)ˣ := Units.mk0 x hx
  let ui : v.adicCompletion F := ↑(u⁻¹)
  let ua : (v.adicCompletion F)ˣ := -(u⁻¹ * u⁻¹)
  have hval : absFin v (ua : v.adicCompletion F) = absFin v u ^ (-2 : ℤ) := by
    have hne : ‖(u : v.adicCompletion F)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
    have hinv : ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ =
        ‖(u : v.adicCompletion F)‖⁻¹ := by
      change ‖((u : v.adicCompletion F)⁻¹)‖ = ‖(u : v.adicCompletion F)‖⁻¹
      exact norm_inv _
    rw [absFin_eq_norm, absFin_eq_norm]
    change ‖(ua : v.adicCompletion F)‖ = ‖(u : v.adicCompletion F)‖ ^ (-2 : ℤ)
    dsimp [ua]
    rw [norm_neg, norm_mul, hinv]
    simp only [zpow_neg, zpow_ofNat, pow_two]
    field_simp [hne]
  have hpos : 0 < absFin v u := absFin_pos (v := v) (x := (u : v.adicCompletion F)) u.ne_zero
  have hpow : ((absFin v (ua : v.adicCompletion F) : ℂ) ^ ((1 : ℂ) / 2 + s)) =
      (absFin v u : ℂ) ^ (-1 - 2 * s) := by
    have hval' : absFin v (ua : v.adicCompletion F) = absFin v u ^ (-2 : ℝ) := by
      simpa [Real.rpow_intCast] using hval
    calc
      _ = (((absFin v u : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) := by rw [hval']
      _ = (absFin v u : ℂ) ^ (((-2 : ℝ) : ℂ) * ((1 : ℂ) / 2 + s)) := by
        symm
        exact Complex.cpow_mul_ofReal_nonneg (le_of_lt hpos) (-2 : ℝ) ((1 : ℂ) / 2 + s)
      _ = (absFin v u : ℂ) ^ (-1 - 2 * s) := by
        congr 1
        rw [show ((-2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num]
        ring
  rw [localWhitAux_localCoeff_nbar_mul_n_bruhat L x y hx]
  have hcent : L.n (Multiplicative.ofAdd
      ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F))) *
      L.a (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) * L.w *
      L.n (Multiplicative.ofAdd
        ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y)) =
      L.n (Multiplicative.ofAdd
          ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F))) *
        L.z 1 * L.a (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹)) * L.w *
        L.n (Multiplicative.ofAdd
          ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y)) := by
    have hz : L.z (1 : rootsOfUnity 3 ℂ) = 1 := map_one L.z
    rw [hz]
    simp [mul_assoc]
  rw [hcent, bigCell_apply]
  have hpow' : ((absFin v (ua : v.adicCompletion F) : ℂ) ^
      ((1 : ℂ) / 2 + s)) = (absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s) := by
    simpa [u, ua] using hpow
  rw [hpow']
  simpa [u, ua]

theorem localWhitAux_localCoeff_intertwine_bigCell_at (L : FinLocalCover D H v)
    (T : TorusRep D H v) (μ : LocHaar v) (s : ℂ) (φ : v.adicCompletion F → T.V)
    (y : v.adicCompletion F) :
    intertwine L μ (bigCell L T s φ)
        (L.w * L.n (Multiplicative.ofAdd y)) =
      ∫ x, (if hx : x ≠ 0 then
        ((absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s)) •
          T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹))
            (φ ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y))
        else 0) ∂μ.μ := by
  change (∫ x, bigCell L T s φ
      (L.w * L.n (Multiplicative.ofAdd x) * (L.w * L.n (Multiplicative.ofAdd y))) ∂μ.μ) = _
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≠ 0
  · simp only [dif_pos hx]
    have hgrp : L.w * L.n (Multiplicative.ofAdd x) * (L.w * L.n (Multiplicative.ofAdd y)) =
        L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) := by
      calc
        _ = (L.w * L.n (Multiplicative.ofAdd x) * L.w) * L.n (Multiplicative.ofAdd y) := by
          exact (mul_assoc (L.w * L.n (Multiplicative.ofAdd x)) L.w
            (L.n (Multiplicative.ofAdd y))).symm
        _ = L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) := by
          rw [L.w_n_w x]
    rw [hgrp, localWhitAux_localCoeff_bigCell_nbar_mul_n L T s φ x y hx]
  · have hx0 : x = 0 := by simpa using hx
    subst x
    have hgrp : L.w * L.n (Multiplicative.ofAdd (0 : v.adicCompletion F)) *
        (L.w * L.n (Multiplicative.ofAdd y)) = L.n (Multiplicative.ofAdd y) := by
      have hn0 : L.n (Multiplicative.ofAdd (0 : v.adicCompletion F)) = 1 := by simp
      rw [hn0]
      calc
        _ = (L.w * L.w) * L.n (Multiplicative.ofAdd y) := by simp [mul_assoc]
        _ = L.n (Multiplicative.ofAdd y) := by rw [L.w_sq, one_mul]
    rw [hgrp]
    have hB := bigCell_borel L T s φ y 1 (1 : (v.adicCompletion F)ˣ)
    rw [map_one L.z, L.a_one] at hB
    simpa using hB


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
