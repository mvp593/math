import ArtinPrimitiveRoots.TypeII.Rough

open ArtinPrimitiveRoots.TypeII
open ArtinPrimitiveRoots.TypeII.Rough
open ArtinPrimitiveRoots.TypeII.RoughProofs

namespace PrimitiveRootPrimes

set_option maxHeartbeats 5000000 in
theorem roughCoefficient_log_bound
    (γ wMin wMax C : ℝ)
    (hγ : 0 < γ) (hγwMin : γ < wMin) (hw : wMin < wMax) (hC : 0 < C) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ v : ℝ, ∀ m : ℕ,
      Real.log (m : ℝ) / Real.log x ∈ Set.Icc wMin wMax →
        ‖roughCoefficient x γ v m‖ ≤ Real.rpow (Real.log x) C := by
  classical
  have hcontinuousMap : ContinuousOn (fun w : ℝ => (γ, w)) (Set.Icc wMin wMax) := by
    fun_prop
  have hmaps : Set.MapsTo (fun w : ℝ => (γ, w)) (Set.Icc wMin wMax)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
    intro w hw
    exact ⟨hγ, hγwMin.trans_le hw.1⟩
  have hcontinuousDensity : ContinuousOn
      (fun w : ℝ => roughDensity γ w) (Set.Icc wMin wMax) := by
    have h := density_regularity.1.comp' hcontinuousMap hmaps
    simpa using h
  obtain ⟨Ddensity, hDdensity⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hcontinuousDensity
  let Bdensity := max Ddensity 1
  have hBdensityPos : 0 < Bdensity := by dsimp [Bdensity]; positivity
  have hDensityAbs : ∀ w : ℝ, w ∈ Set.Icc wMin wMax →
      |roughDensity γ w| ≤ Bdensity := by
    intro w hw
    have h := hDdensity w hw
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let cM := Real.exp (-Real.eulerMascheroniConstant)
  have hcM : 0 < cM := by dsimp [cM]; positivity
  let coeffBound := 1 + 2 * Bdensity / cM
  have hcoeffBoundPos : 0 < coeffBound := by dsimp [coeffBound]; positivity
  obtain ⟨y₀, hy₀, hMertens⟩ :=
    ArtinPrimitiveRoots.Ext.TypeIIInputs.mertens.2 (cM / 2) (by positivity)
  have hWtendsto : Filter.Tendsto (fun x : ℝ => roughCutoff x)
      Filter.atTop Filter.atTop := by
    have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 24 / 100)).comp
      Real.tendsto_log_atTop
    change Filter.Tendsto
      (fun x : ℝ => Real.exp (Real.rpow (Real.log x) (24 / 100 : ℝ)))
      Filter.atTop Filter.atTop
    exact Real.tendsto_exp_atTop.comp hL
  obtain ⟨Ty, hTy⟩ := Filter.eventually_atTop.mp
    (hWtendsto.eventually_ge_atTop y₀)
  obtain ⟨Tl, hTl⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  have hpowC : Filter.Tendsto
      (fun x : ℝ => Real.rpow (Real.log x) C) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop
  obtain ⟨TC, hTC⟩ := Filter.eventually_atTop.mp
    (hpowC.eventually_ge_atTop coeffBound)
  let Tcoeff := max 2 (max Ty (max Tl TC))
  have hcoeff_bound : ∀ x : ℝ, Tcoeff ≤ x → ∀ v : ℝ, ∀ m : ℕ,
      Real.log (m : ℝ) / Real.log x ∈ Set.Icc wMin wMax →
        ‖roughCoefficient x γ v m‖ ≤ Real.rpow (Real.log x) C := by
    intro x hx v m hw
    have hx₂ : 2 ≤ x := le_trans (le_max_left 2 _) hx
    have hTyCoeff : Ty ≤ Tcoeff := by
      dsimp [Tcoeff]
      exact le_trans (le_max_left Ty (max Tl TC)) (le_max_right 2 _)
    have hTlCoeff : Tl ≤ Tcoeff := by
      dsimp [Tcoeff]
      exact le_trans (le_trans (le_max_left Tl TC) (le_max_right Ty _))
        (le_max_right 2 _)
    have hTCCoeff : TC ≤ Tcoeff := by
      dsimp [Tcoeff]
      exact le_trans (le_trans (le_max_right Tl TC) (le_max_right Ty _))
        (le_max_right 2 _)
    have hTyx : Ty ≤ x := hTyCoeff.trans hx
    have hTlx : Tl ≤ x := hTlCoeff.trans hx
    have hTCx : TC ≤ x := hTCCoeff.trans hx
    have hxpos : 0 < x := by linarith
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hLone : 1 ≤ Real.log x := hTl x hTlx
    let W := roughCutoff x
    let V := roughSieveProduct W
    have hWlarge : y₀ ≤ W := hTy x hTyx
    have hlogW : Real.log W = Real.rpow (Real.log x) (24 / 100 : ℝ) := by
      simp [W, roughCutoff]
    have hlogWpos : 0 < Real.log W := by
      rw [hlogW]
      exact Real.rpow_pos_of_pos hLpos _
    have hlogWle : Real.log W ≤ Real.log x := by
      rw [hlogW]
      simpa [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hLone
          (by norm_num : (24 / 100 : ℝ) ≤ 1))
    have hMerr := hMertens W hWlarge
    have hVlog : cM / 2 ≤ V * Real.log W := by
      have h := abs_le.mp hMerr
      dsimp [cM] at h ⊢
      linarith
    have hVpos : 0 < V := by
      by_contra h
      have hVnonpos : V ≤ 0 := le_of_not_gt h
      have hnonpos : Real.log W * V ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlogWpos.le hVnonpos
      have hnonpos' : V * Real.log W ≤ 0 := by simpa [mul_comm] using hnonpos
      linarith [hVlog]
    have hLV : cM / 2 ≤ Real.log x * V := by
      calc
        cM / 2 ≤ V * Real.log W := hVlog
        _ ≤ V * Real.log x := mul_le_mul_of_nonneg_left hlogWle hVpos.le
        _ = Real.log x * V := by ring
    have hLVpos : 0 < Real.log x * V := lt_of_lt_of_le (by positivity) hLV
    have hLVbound :
        |roughDensity γ (Real.log (m : ℝ) / Real.log x) / (Real.log x * V)| ≤
          2 * Bdensity / cM := by
      have hdens := hDensityAbs (Real.log (m : ℝ) / Real.log x) hw
      rw [abs_div, abs_of_pos hLVpos]
      calc
        |roughDensity γ (Real.log (m : ℝ) / Real.log x)| / (Real.log x * V) ≤
            Bdensity / (Real.log x * V) :=
              div_le_div_of_nonneg_right hdens hLVpos.le
        _ ≤ Bdensity / (cM / 2) :=
              div_le_div_of_nonneg_left hBdensityPos.le (by positivity) hLV
        _ = 2 * Bdensity / cM := by field_simp [ne_of_gt hcM] <;> ring
    have hphase : ‖Complex.exp (Complex.I * v * Real.log (m : ℝ))‖ = 1 := by
      have harg : Complex.I * (v : ℂ) * (Real.log (m : ℝ) : ℂ) =
          Complex.I * ((v * Real.log (m : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    let e₁ : ℝ := if roughAbove m (Real.rpow x γ) then 1 else 0
    let e₂ : ℝ := if roughAbove m W then 1 else 0
    let d : ℝ := roughDensity γ (Real.log (m : ℝ) / Real.log x) /
      (Real.log x * V)
    have he₁ : |e₁| ≤ 1 := by dsimp [e₁]; split_ifs <;> norm_num
    have he₂ : |e₂| ≤ 1 := by dsimp [e₂]; split_ifs <;> norm_num
    have hd : |d| ≤ 2 * Bdensity / cM := by simpa [d] using hLVbound
    have hscalar :
        (if roughAbove m (Real.rpow x γ) then (1 : ℝ) else 0) -
          roughDensity γ (Real.log (m : ℝ) / Real.log x) /
            (Real.log x * roughSieveProduct (roughCutoff x)) *
              (if roughAbove m W then (1 : ℝ) else 0) = e₁ - d * e₂ := by
      rfl
    have hEqNorm : ‖roughCoefficient x γ v m‖ = |e₁ - d * e₂| := by
      calc
        ‖roughCoefficient x γ v m‖ =
            ‖Complex.exp (Complex.I * v * Real.log (m : ℝ)) *
              (((if roughAbove m (Real.rpow x γ) then (1 : ℝ) else 0) -
                roughDensity γ (Real.log (m : ℝ) / Real.log x) /
                  (Real.log x * roughSieveProduct (roughCutoff x)) *
                    (if roughAbove m (roughCutoff x) then (1 : ℝ) else 0)) : ℂ)‖ := rfl
        _ = ‖Complex.exp (Complex.I * v * Real.log (m : ℝ))‖ *
              ‖(((if roughAbove m (Real.rpow x γ) then (1 : ℝ) else 0) -
                roughDensity γ (Real.log (m : ℝ) / Real.log x) /
                  (Real.log x * roughSieveProduct (roughCutoff x)) *
                    (if roughAbove m (roughCutoff x) then (1 : ℝ) else 0)) : ℂ)‖ :=
                norm_mul _ _
        _ = |e₁ - d * e₂| := by
              rw [hphase, ← Complex.ofReal_mul, ← Complex.ofReal_div,
                ← Complex.ofReal_mul, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs, one_mul, hscalar]
    have hamp : |e₁ - d * e₂| ≤ coeffBound := by
      calc
        |e₁ - d * e₂| ≤ |e₁| + |d * e₂| := by
          simpa [sub_eq_add_neg, neg_mul] using abs_add_le e₁ (-d * e₂)
        _ ≤ 1 + |d| * |e₂| := add_le_add he₁ (by rw [abs_mul])
        _ ≤ 1 + (2 * Bdensity / cM) * 1 := by
          have hprod : |d| * |e₂| ≤ (2 * Bdensity / cM) * 1 := by
            calc
              |d| * |e₂| ≤ (2 * Bdensity / cM) * |e₂| :=
                mul_le_mul_of_nonneg_right hd (abs_nonneg e₂)
              _ ≤ (2 * Bdensity / cM) * 1 :=
                mul_le_mul_of_nonneg_left he₂ (by positivity)
          nlinarith
        _ = coeffBound := by dsimp [coeffBound]; ring
    calc
      ‖roughCoefficient x γ v m‖ = |e₁ - d * e₂| := hEqNorm
      _ ≤ coeffBound := hamp
      _ ≤ Real.rpow (Real.log x) C := hTC x hTCx

  refine ⟨Tcoeff, le_max_left 2 _, ?_⟩
  intro x hx v m hwindow
  exact hcoeff_bound x hx v m hwindow

end PrimitiveRootPrimes
