import MediumPNTQuantitative

open Filter Asymptotics MeasureTheory intervalIntegral

/-- The pointwise weighted integrand error inherits arbitrary logarithmic
savings from the quantitative `theta` estimate. -/
theorem mediumPNT_weighted_theta_error_log_littleO (A : ℝ) :
    (fun x : ℝ => (Chebyshev.theta x - x) / (x * Real.log x ^ 2)) =o[atTop]
      (fun x => (Real.log x) ^ (-(A + 4))) := by
  have hθ := mediumPNT_theta_error_log_littleO (A + 2)
  have hinvx : (fun x : ℝ => x⁻¹) =O[atTop] (fun x => x⁻¹) :=
    isBigO_refl _ _
  have hinvlog2 : (fun x : ℝ => (Real.log x) ^ (-(2 : ℝ))) =O[atTop]
      (fun x => (Real.log x) ^ (-(2 : ℝ))) := isBigO_refl _ _
  have h := (hθ.mul_isBigO hinvx).mul_isBigO hinvlog2
  apply h.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    dsimp [Pi.sub_apply]
    rw [div_eq_mul_inv, Real.rpow_neg (le_of_lt hl)]
    field_simp [ne_of_gt hx, hl.ne']
    <;> norm_num [Real.rpow_natCast]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hl)]
    field_simp [ne_of_gt hx]
    rw [← Real.rpow_add hl]
    rw [show -(A + 2) + -(2 : ℝ) = -(A + 4) by ring]

/-- The weighted theta error is interval-integrable on every interval used in
Abel summation. -/
theorem mediumPNT_weighted_theta_error_intervalIntegrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable
      (fun t : ℝ => (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) volume 2 x := by
  have hθ : IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hlog : IntervalIntegrable
      (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  apply (hθ.sub hlog).congr_uIoo
  intro t ht
  have htx : t ∈ Set.Icc (2 : ℝ) x := by
    have ht' : 2 < t ∧ t < x := by simpa [Set.uIoo_of_le hx] using ht
    exact ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) htx.1
  have htone : 1 < t := lt_of_lt_of_le (by norm_num) htx.1
  have hlogpos : 0 < Real.log t := Real.log_pos htone
  field_simp
  <;> ring

/-- A uniform elementary bound for the weighted theta error on its full
integration range. This controls the short initial segment when splitting at
`sqrt x`. -/
theorem mediumPNT_weighted_theta_error_norm_le {t : ℝ} (ht : 2 ≤ t) :
    ‖(Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
      (Real.log 4 + 1) / (Real.log 2) ^ 2 := by
  have htpos : 0 < t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogle : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hθ := Chebyshev.theta_le_log4_mul_x (le_trans (by norm_num) ht)
  have hθ0 := Chebyshev.theta_nonneg t
  have hnum : |Chebyshev.theta t - t| ≤ (Real.log 4 + 1) * t := by
    rw [abs_le]
    constructor <;> nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos htpos (sq_pos_of_pos hlogt))]
  apply (div_le_div_iff₀ (mul_pos htpos (sq_pos_of_pos hlogt)) (sq_pos_of_pos hlog2)).mpr
  calc
    |Chebyshev.theta t - t| * (Real.log 2) ^ 2 ≤
        ((Real.log 4 + 1) * t) * (Real.log 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ ((Real.log 4 + 1) * t) * (Real.log t) ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (le_of_lt hlog2) (le_of_lt hlogt)).2 hlogle) (by positivity)
    _ = (Real.log 4 + 1) * (t * (Real.log t) ^ 2) := by ring

/-- The contribution from any initial segment is at most a constant times
its length. -/
theorem mediumPNT_weighted_theta_error_initial_integral_bound {y : ℝ} (hy : 2 ≤ y) :
    ‖∫ t in (2 : ℝ)..y,
      (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
        ((Real.log 4 + 1) / (Real.log 2) ^ 2) * |y - 2| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hty : t ∈ Set.Icc (2 : ℝ) y := by
    have ht' : t ∈ Set.Ioc (2 : ℝ) y := by
      simpa [Set.uIoc_of_le hy] using ht
    exact ⟨le_of_lt ht'.1, ht'.2⟩
  exact mediumPNT_weighted_theta_error_norm_le hty.1

/-- The long interval from `sqrt x` to `x` inherits pointwise decay from the
weighted integrand estimate. -/
theorem mediumPNT_weighted_theta_error_long_integral_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ x : ℝ, T ^ 2 ≤ x →
      ‖∫ t in Real.sqrt x..x,
        (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
          x * (Real.log (Real.sqrt x)) ^ (-(A + 4)) := by
  have hsmall := mediumPNT_weighted_theta_error_log_littleO A
  have hbound := hsmall.bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (hbound.and (eventually_ge_atTop (2 : ℝ)))
  have hT2 : 2 ≤ T := (hT T le_rfl).2
  refine ⟨T, hT2, ?_⟩
  intro x hx
  have hxpos : 0 ≤ x := by nlinarith [hT2]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos
  have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hTle : T ≤ Real.sqrt x := by nlinarith
  have hsqrtle : Real.sqrt x ≤ x := by nlinarith
  have h2sqrt : 2 ≤ Real.sqrt x := le_trans hT2 hTle
  have hfirst := mediumPNT_weighted_theta_error_intervalIntegrable h2sqrt
  have hwhole := mediumPNT_weighted_theta_error_intervalIntegrable (by linarith : 2 ≤ x)
  have htail := hfirst.symm.trans hwhole
  have hlogsqrt : 0 < Real.log (Real.sqrt x) := Real.log_pos (by linarith)
  have hconst : 0 ≤ (Real.log (Real.sqrt x)) ^ (-(A + 4)) :=
    Real.rpow_nonneg (le_of_lt hlogsqrt) _
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
  · have hlen : |x - Real.sqrt x| ≤ x := by rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hlen hconst]
  intro t ht
  have htt : Real.sqrt x ≤ t ∧ t ≤ x := by
    have ht' : t ∈ Set.Ioc (Real.sqrt x) x := by
      simpa [Set.uIoc_of_le hsqrtle] using ht
    exact ⟨le_of_lt ht'.1, ht'.2⟩
  have htT : T ≤ t := le_trans hTle htt.1
  have hpt := (hT t htT).1
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogsqrt_le : Real.log (Real.sqrt x) ≤ Real.log t :=
    Real.log_le_log (by linarith) htt.1
  have hpow : (Real.log t) ^ (-(A + 4)) ≤
      (Real.log (Real.sqrt x)) ^ (-(A + 4)) :=
    Real.rpow_le_rpow_of_nonpos hlogsqrt hlogsqrt_le (by linarith)
  have hnorm : ‖(Real.log t) ^ (-(A + 4))‖ =
      (Real.log t) ^ (-(A + 4)) := Real.norm_of_nonneg (Real.rpow_nonneg hlogt.le _)
  have hconstnorm : ‖(Real.log (Real.sqrt x)) ^ (-(A + 4))‖ =
      (Real.log (Real.sqrt x)) ^ (-(A + 4)) := Real.norm_of_nonneg hconst
  calc
    ‖(Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
        ‖(Real.log t) ^ (-(A + 4))‖ := by simpa using hpt
    _ = (Real.log t) ^ (-(A + 4)) := hnorm
    _ ≤ (Real.log (Real.sqrt x)) ^ (-(A + 4)) := hpow

/-- Split the weighted error integral at `sqrt x`, the cutoff used to
separate its bounded initial segment from the asymptotic tail. -/
theorem mediumPNT_weighted_theta_error_integral_split {x : ℝ} (hx : 4 ≤ x) :
    (∫ t in (2 : ℝ)..x,
      (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) =
      (∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) +
      (∫ t in Real.sqrt x..x,
        (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) := by
  have h2s : 2 ≤ Real.sqrt x := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    have hnonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have hfirst := mediumPNT_weighted_theta_error_intervalIntegrable h2s
  have hwhole := mediumPNT_weighted_theta_error_intervalIntegrable (by linarith : 2 ≤ x)
  have htail := hfirst.symm.trans hwhole
  exact (intervalIntegral.integral_add_adjacent_intervals hfirst htail).symm

/-- A fixed negative logarithmic power tends to zero at infinity. -/
theorem log_rpow_neg_four_isLittleO_one :
    (fun x : ℝ => (Real.log x) ^ (-(4 : ℝ))) =o[atTop] fun _ => (1 : ℝ) := by
  rw [isLittleO_iff_tendsto']
  · simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp
        Real.tendsto_log_atTop
  · filter_upwards with x
    intro hx
    norm_num at hx

/-- Express a negative power of `log (sqrt x)` using `log x`; this is the
normalization needed to compare the tail estimate with `x / log(x)^A`. -/
theorem log_sqrt_rpow_neg_eq (x B : ℝ) (hx : 1 < x) :
    (Real.log (Real.sqrt x)) ^ (-B) =
      2 ^ B * (Real.log x) ^ (-B) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Real.log_sqrt (le_of_lt (by linarith : 0 < x)), Real.div_rpow hlog.le
    (by norm_num : (0 : ℝ) ≤ 2) (-B)]
  rw [Real.rpow_neg hlog.le B, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) B]
  field_simp

/-- The normalized tail power is little-o of any fixed inverse logarithmic
power. -/
theorem log_sqrt_rpow_neg_littleO (A : ℝ) :
    (fun x : ℝ => (Real.log (Real.sqrt x)) ^ (-(A + 4))) =o[atTop]
      (fun x => (Real.log x) ^ (-A)) := by
  have hprod := log_rpow_neg_four_isLittleO_one.mul_isBigO
    (isBigO_refl (fun x : ℝ => (Real.log x) ^ (-A)) atTop)
  have hpow : (fun x : ℝ => (Real.log x) ^ (-(A + 4))) =o[atTop]
      (fun x => (Real.log x) ^ (-A)) := by
    apply hprod.congr'
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [← Real.rpow_add (Real.log_pos hx)]
      congr 1 <;> ring
    · filter_upwards with x
      simp
  have hscaled := hpow.const_mul_left (2 ^ (A + 4))
  apply hscaled.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (log_sqrt_rpow_neg_eq x (A + 4) hx).symm
  · exact EventuallyEq.rfl

/-- After restoring the `x` factor, the long-interval majorant is little-o
of the required `x / log(x)^A` scale. -/
theorem mediumPNT_log_sqrt_tail_scale_littleO (A : ℝ) :
    (fun x : ℝ => x * (Real.log (Real.sqrt x)) ^ (-(A + 4))) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  have hx : ∀ᶠ x : ℝ in atTop, x ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx => ne_of_gt hx
  rw [isLittleO_mul_iff_isLittleO_div hx]
  apply (log_sqrt_rpow_neg_littleO A).congr'
  · exact EventuallyEq.rfl
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.rpow_neg (le_of_lt (Real.log_pos hx)) A]
    field_simp

/-- A global two-piece bound for the weighted error integral, combining the
bounded initial segment with the logarithmically small tail. -/
theorem mediumPNT_weighted_theta_error_global_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ T C : ℝ, 4 ≤ T ∧ 0 ≤ C ∧ ∀ x : ℝ, T ≤ x →
      ‖∫ t in (2 : ℝ)..x,
        (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
          C * Real.sqrt x + x * (Real.log (Real.sqrt x)) ^ (-(A + 4)) := by
  obtain ⟨T₀, hT₀, htail⟩ := mediumPNT_weighted_theta_error_long_integral_bound A hA
  let C : ℝ := (Real.log 4 + 1) / (Real.log 2) ^ 2
  refine ⟨max 4 (T₀ ^ 2), C, ?_, ?_, ?_⟩
  · exact le_max_left _ _
  · dsimp [C]
    positivity
  · intro x hx
    have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
    have hxT : T₀ ^ 2 ≤ x := le_trans (le_max_right _ _) hx
    have hsplit := mediumPNT_weighted_theta_error_integral_split hx4
    have hsqrt2 : 2 ≤ Real.sqrt x := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith
    have hinitial := mediumPNT_weighted_theta_error_initial_integral_bound hsqrt2
    have hlong := htail x hxT
    rw [hsplit]
    calc
      ‖(∫ t in (2 : ℝ)..Real.sqrt x,
          (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) +
        ∫ t in Real.sqrt x..x,
          (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
          ‖∫ t in (2 : ℝ)..Real.sqrt x,
            (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ +
          ‖∫ t in Real.sqrt x..x,
            (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ := norm_add_le _ _
      _ ≤ C * |Real.sqrt x - 2| +
          x * (Real.log (Real.sqrt x)) ^ (-(A + 4)) := add_le_add hinitial hlong
      _ ≤ C * Real.sqrt x +
          x * (Real.log (Real.sqrt x)) ^ (-(A + 4)) := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        have habs : |Real.sqrt x - 2| ≤ Real.sqrt x := by
          rw [abs_of_nonneg (by linarith [hsqrt2])]
          linarith [hsqrt2]
        simpa [add_comm] using
          add_le_add_right (mul_le_mul_of_nonneg_left habs hC)
            (x * (Real.log (Real.sqrt x)) ^ (-(A + 4)))


/-- The weighted theta-error integral is negligible on every required
`x / log(x)^A` scale for nonnegative `A`. -/
theorem mediumPNT_weighted_theta_error_integral_log_littleO (A : ℝ) (hA : 0 ≤ A) :
    (fun x : ℝ => ∫ t in (2 : ℝ)..x,
      (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) =o[atTop]
        (fun x => x / (Real.log x) ^ A) := by
  obtain ⟨T, C, hT, hC, hbound⟩ := mediumPNT_weighted_theta_error_global_bound A hA
  let q : ℝ → ℝ := fun x => C * Real.sqrt x +
    x * (Real.log (Real.sqrt x)) ^ (-(A + 4))
  have hq : q =o[atTop] (fun x => x / (Real.log x) ^ A) := by
    have hinit := (sqrt_littleO_x_div_log_rpow A).const_mul_left C
    have htail := mediumPNT_log_sqrt_tail_scale_littleO A
    have hadd := hinit.add htail
    exact hadd.congr_left fun x => rfl
  apply IsLittleO.of_bound
  intro c hc
  have hqsmall := hq.def hc
  filter_upwards [eventually_ge_atTop T, hqsmall,
    eventually_gt_atTop (max T 4)] with x hx hqx hxlarge
  have hxT : T ≤ x := hx
  have hx4 : 4 ≤ x := le_trans (le_max_right T 4) hxlarge.le
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlogsqrt : 0 < Real.log (Real.sqrt x) :=
    Real.log_pos (by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg x])
  have hqnonneg : 0 ≤ q x := by
    dsimp [q]
    positivity
  calc
    ‖∫ t in (2 : ℝ)..x,
      (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤ q x := by
        simpa [q] using hbound x hxT
    _ = ‖q x‖ := (Real.norm_of_nonneg hqnonneg).symm
    _ ≤ c * ‖x / (Real.log x) ^ A‖ := hqx

/-- The integral term in Abel summation splits into its elementary main term
and the weighted `theta - id` error. -/
theorem chebyshev_integral_sub_main_eq_theta_error {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) =
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
  have hθ : IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hlog : IntervalIntegrable
      (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  rw [← intervalIntegral.integral_sub hθ hlog]
  apply intervalIntegral.integral_congr
  intro t ht
  have htx : t ∈ Set.Icc (2 : ℝ) x := by
    simpa [Set.uIcc_of_le hx] using ht
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) htx.1
  have htone : 1 < t := lt_of_lt_of_le (by norm_num) htx.1
  have hlogpos : 0 < Real.log t := Real.log_pos htone
  have htne : t ≠ 0 := ne_of_gt htpos
  have hlogne : Real.log t ≠ 0 := hlogpos.ne'
  field_simp
  <;> ring

#print axioms chebyshev_integral_sub_main_eq_theta_error
