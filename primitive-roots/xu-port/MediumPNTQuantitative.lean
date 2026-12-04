import PrimeNumberTheoremAnd.MediumPNT
import MediumPNTLogSaving

open Filter Asymptotics

/-- The proved medium-strength PNT yields a `ψ(x)-x` error smaller than
`x/log(x)^A` for each fixed logarithmic power. -/
theorem mediumPNT_psi_error_log_littleO (A : ℝ) :
    (Chebyshev.psi - fun x : ℝ => x) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  obtain ⟨c, hc, hPNT⟩ := MediumPNT
  exact hPNT.trans_isLittleO (mediumPNT_scaled_exp_log_littleO A c hc)

/-- The prime-power terms separating `ψ` from `θ` are negligible compared
with every fixed logarithmic scale. -/
theorem sqrt_littleO_x_div_log_rpow (A : ℝ) :
    Real.sqrt =o[atTop] (fun x : ℝ => x / (Real.log x) ^ A) := by
  have hlog := isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod := hlog.mul_isBigO (isBigO_refl (fun x : ℝ => Real.sqrt x) atTop)
  have hprod' : (fun x : ℝ => (Real.log x) ^ A * Real.sqrt x) =o[atTop]
      (fun x => x) := by
    apply hprod.congr'
    · exact EventuallyEq.rfl
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      norm_num
  have hlogne : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.rpow_pos_of_pos (Real.log_pos hx) A).ne'
  exact (isLittleO_mul_iff_isLittleO_div hlogne).mp hprod'

/-- The `ψ` estimate transfers to the first Chebyshev function `θ` with
arbitrary logarithmic saving. -/
theorem mediumPNT_theta_error_log_littleO (A : ℝ) :
    (Chebyshev.theta - fun x : ℝ => x) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  have hψ := mediumPNT_psi_error_log_littleO A
  have hpower :=
    (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO (sqrt_littleO_x_div_log_rpow A))
  have hsub := hψ.sub hpower
  apply hsub.congr'
  · filter_upwards with x
    dsimp
    ring
  · exact EventuallyEq.rfl

/-- The boundary term in the Abel formula for `π` inherits arbitrary
logarithmic savings from the quantitative estimate for `θ`. -/
theorem mediumPNT_theta_boundary_error_log_littleO (A : ℝ) :
    (fun x : ℝ => (Chebyshev.theta x - x) / Real.log x) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  have hθ := mediumPNT_theta_error_log_littleO A
  have hinv : (fun x : ℝ => (Real.log x)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
    (Real.tendsto_log_atTop.inv_tendsto_atTop).isBigO_one ℝ
  have h := hθ.mul_isBigO hinv
  apply h.congr'
  · filter_upwards with x
    simp [div_eq_mul_inv]
  · filter_upwards with x
    simp

#print axioms mediumPNT_theta_boundary_error_log_littleO
