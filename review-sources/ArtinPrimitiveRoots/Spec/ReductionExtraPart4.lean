import ArtinPrimitiveRoots.Spec.ReductionExtraPart3

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

def reductionExtraAux_weightedCoordVolume : Measure (Coord F) :=
  (volume.restrict (posSet F)).withDensity
    (fun p : Coord F => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹))

theorem reductionExtraAux_weightedCoordVolume_box_le (R lo hi : ℝ) (hlo : 0 < lo) :
    reductionExtraAux_weightedCoordVolume (F := F) (reductionExtraAux_siegelScaledBox R lo hi) ≤
      (volume (Metric.closedBall (0 : ℂ) R) *
        ENNReal.ofReal ((lo ^ 3)⁻¹ * hi)) ^ Fintype.card (InfinitePlace F) := by
  let ρ : Coord F → ENNReal := fun p => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹)
  let M := ENNReal.ofReal (((lo ^ 3)⁻¹) ^ Fintype.card (InfinitePlace F))
  have hd : 0 ≤ (lo ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hlo.le _)
  have hbox := reductionExtraAux_siegelScaledBox_measurable (F := F) R lo hi
  have hbound : ∫⁻ p in reductionExtraAux_siegelScaledBox R lo hi, ρ p ∂(volume.restrict (posSet F)) ≤
      M * (volume.restrict (posSet F)) (reductionExtraAux_siegelScaledBox R lo hi) := by
    calc
      _ ≤ ∫⁻ _p in reductionExtraAux_siegelScaledBox R lo hi, M ∂(volume.restrict (posSet F)) :=
        setLIntegral_mono measurable_const
          (fun p hp => reductionExtraAux_siegelDensity_le_of_mem_scaledBox R lo hi hlo p hp)
      _ = _ := by simp
  have hvol : (volume.restrict (posSet F)) (reductionExtraAux_siegelScaledBox R lo hi) ≤
      volume (reductionExtraAux_siegelScaledBox (F := F) R lo hi) :=
    Measure.le_iff'.mp Measure.restrict_le_self _
  calc
    reductionExtraAux_weightedCoordVolume (F := F) (reductionExtraAux_siegelScaledBox R lo hi) =
        ∫⁻ p in reductionExtraAux_siegelScaledBox R lo hi, ρ p ∂(volume.restrict (posSet F)) := by
      exact withDensity_apply _ hbox
    _ ≤ M * volume (reductionExtraAux_siegelScaledBox (F := F) R lo hi) :=
      hbound.trans (by gcongr)
    _ = ENNReal.ofReal ((lo ^ 3)⁻¹) ^ Fintype.card (InfinitePlace F) *
        (volume (Metric.closedBall (0 : ℂ) R) * ENNReal.ofReal (hi - lo)) ^
          Fintype.card (InfinitePlace F) := by
      dsimp [M]
      rw [reductionExtraAux_siegelScaledBox_volume, ENNReal.ofReal_pow hd]
    _ ≤ ENNReal.ofReal ((lo ^ 3)⁻¹) ^ Fintype.card (InfinitePlace F) *
        (volume (Metric.closedBall (0 : ℂ) R) * ENNReal.ofReal hi) ^
          Fintype.card (InfinitePlace F) := by
      gcongr
      exact sub_le_self hi hlo.le
    _ = _ := by
      rw [ENNReal.ofReal_mul hd]
      simp only [mul_pow]
      exact mul_left_comm _ _ _

theorem reductionExtraAux_scaled_density_width (k h : ℝ) (n : ℕ) :
    ((k * 4 ^ n) ^ 3)⁻¹ * (h * 4 ^ n) =
      ((k ^ 3)⁻¹ * h) * ((1 : ℝ) / 16) ^ n := by
  have hpow : ((4 : ℝ) ^ n) ^ 3 = ((4 : ℝ) ^ 3) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3]
  calc
    _ = ((k ^ 3)⁻¹ * h) * (((((4 : ℝ) ^ 3)⁻¹) ^ n) * 4 ^ n) := by
      rw [mul_pow, mul_inv, hpow, inv_pow]
      ring
    _ = ((k ^ 3)⁻¹ * h) * (((4 : ℝ) ^ 3)⁻¹ * 4) ^ n := by rw [mul_pow]
    _ = _ := by norm_num

theorem reductionExtraAux_weightedCoordVolume_scaledBox_union_lt_top (R k h : ℝ)
    (hk : 0 < k) (hh : 0 < h) :
    reductionExtraAux_weightedCoordVolume (F := F)
      (⋃ n : ℕ, reductionExtraAux_siegelScaledBox R (k * 4 ^ n) (h * 4 ^ n)) < ⊤ := by
  let r := Fintype.card (InfinitePlace F)
  let C := (volume (Metric.closedBall (0 : ℂ) R) *
    ENNReal.ofReal ((k ^ 3)⁻¹ * h)) ^ r
  let q : ENNReal := ENNReal.ofReal ((1 : ℝ) / 16) ^ r
  have hr : r ≠ 0 := (Fintype.card_pos_iff.mpr
    (inferInstance : Nonempty (InfinitePlace F))).ne'
  have hC : C < ⊤ := ENNReal.pow_lt_top
    (ENNReal.mul_lt_top (isCompact_closedBall (0 : ℂ) R).measure_lt_top
      ENNReal.ofReal_lt_top)
  have hq : q < 1 := by
    exact pow_lt_one₀ (by positivity) (by norm_num) hr
  have hd : 0 ≤ (k ^ 3)⁻¹ * h := by positivity
  have hbound (n : ℕ) : reductionExtraAux_weightedCoordVolume (F := F)
      (reductionExtraAux_siegelScaledBox R (k * 4 ^ n) (h * 4 ^ n)) ≤ C * q ^ n := by
    calc
      _ ≤ (volume (Metric.closedBall (0 : ℂ) R) *
          ENNReal.ofReal (((k * 4 ^ n) ^ 3)⁻¹ * (h * 4 ^ n))) ^ r :=
        reductionExtraAux_weightedCoordVolume_box_le R _ _ (mul_pos hk (by positivity))
      _ = C * q ^ n := by
        rw [reductionExtraAux_scaled_density_width, ENNReal.ofReal_mul hd,
          ENNReal.ofReal_pow (by norm_num)]
        dsimp [C, q]
        rw [← mul_assoc, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n r]
  calc
    _ ≤ ∑' n : ℕ, reductionExtraAux_weightedCoordVolume (F := F)
        (reductionExtraAux_siegelScaledBox R (k * 4 ^ n) (h * 4 ^ n)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, C * q ^ n := ENNReal.tsum_le_tsum hbound
    _ = C * ∑' n : ℕ, q ^ n := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr hq)

theorem reductionExtraAux_exists_scaled_slab {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ∃ n : ℕ, a * 4 ^ n ≤ t ∧ t ≤ a * 4 ^ (n + 1) := by
  let q := t / a
  have hq : 1 ≤ q := (one_le_div₀ ha).2 hat
  have hE : ∃ n : ℕ, q < (4 : ℝ) ^ n :=
    pow_unbounded_of_one_lt q (by norm_num)
  let N := Nat.find hE
  have hN := Nat.find_spec hE
  have hNne : N ≠ 0 := by
    intro h0
    have hfind : Nat.find hE = 0 := by simpa [N] using h0
    rw [hfind] at hN
    have hqbad : q < 1 := by simpa using hN
    exact (not_lt_of_ge hq) hqbad
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hNne
  have hprev : ¬ q < (4 : ℝ) ^ (N - 1) := Nat.find_min hE (Nat.pred_lt hNne)
  let n := N - 1
  have hn : n + 1 = N := Nat.sub_add_cancel hNpos
  have hqlo : (4 : ℝ) ^ n ≤ q := le_of_not_gt (by simpa [n] using hprev)
  have hqhi : q ≤ (4 : ℝ) ^ (n + 1) := by rw [hn]; exact hN.le
  refine ⟨n, ?_, ?_⟩
  · calc
      a * 4 ^ n ≤ a * q := mul_le_mul_of_nonneg_left hqlo ha.le
      _ = t := by dsimp [q]; field_simp [ha.ne']
  · calc
      t = a * q := by dsimp [q]; field_simp [ha.ne']
      _ ≤ a * 4 ^ (n + 1) := mul_le_mul_of_nonneg_left hqhi ha.le


theorem reductionExtraAux_siegelCoordRegion_boxCover (P : Set (InfinitePlace F → ℂ))
    (hPbounded : Bornology.IsBounded P) (B c : ℝ) (hc : 0 < c) :
    ∃ R a L U : ℝ, P ⊆ Metric.closedBall 0 R ∧
      0 < a ∧ 0 < L ∧ 0 < U ∧
      reductionExtraAux_siegelCoordRegion P B c ⊆
        ⋃ n : ℕ, reductionExtraAux_siegelScaledBox R (L * a * 4 ^ n) (U * a * 4 ^ (n + 1)) := by
  classical
  obtain ⟨R, hR⟩ := hPbounded.subset_closedBall (0 : InfinitePlace F → ℂ)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  let a := Real.exp (Real.log c / placeCount F - B)
  let L := Real.exp (-2 * B)
  let U := Real.exp (2 * B)
  have ha : 0 < a := Real.exp_pos _
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  refine ⟨R, a, L, U, hR, ha, hL, hU, ?_⟩
  intro p hp
  let x : InfinitePlace F → ℂ := fun w => (p w).1
  let y : InfinitePlace F → ℝ := fun w => (p w).2
  have hrel := reductionExtraAux_balancedHeightRelativeBounds y B c hp.2.1.1 hp.2.1.2 hc hp.2.2
  rcases hrel with ⟨ha', hL', hU', hB', hbase, hratio⟩
  have hbase' : a ≤ y w₀ := by simpa [a] using hbase w₀
  obtain ⟨n, htnlo, htnhi⟩ := reductionExtraAux_exists_scaled_slab (by simpa [a] using ha) hbase'
  have hxPi : x ∈ Metric.closedBall (0 : InfinitePlace F → ℂ) R := hR hp.1
  have hxnorm : ‖x‖ ≤ R := by
    simpa [dist_zero_right] using (Metric.mem_closedBall.mp hxPi)
  have hxw : ∀ w, x w ∈ Metric.closedBall (0 : ℂ) R := by
    intro w
    apply Metric.mem_closedBall.mpr
    calc
      dist (x w) 0 = ‖x w‖ := by simp
      _ ≤ ‖x‖ := norm_le_pi_norm x w
      _ ≤ R := hxnorm
  have hylow : ∀ w, L * a * 4 ^ n ≤ y w := by
    intro w
    calc
      L * a * 4 ^ n = L * (a * 4 ^ n) := by ring
      _ ≤ L * y w₀ := mul_le_mul_of_nonneg_left htnlo hL.le
      _ ≤ y w := (hratio w₀ w).1
  have hyhigh : ∀ w, y w ≤ U * a * 4 ^ (n + 1) := by
    intro w
    calc
      y w ≤ U * y w₀ := (hratio w₀ w).2
      _ ≤ U * (a * 4 ^ (n + 1)) := mul_le_mul_of_nonneg_left htnhi hU.le
      _ = U * a * 4 ^ (n + 1) := by ring
  have hbox : p ∈ reductionExtraAux_siegelScaledBox R (L * a * 4 ^ n) (U * a * 4 ^ (n + 1)) := by
    simp only [reductionExtraAux_siegelScaledBox, Set.mem_pi, Set.mem_univ, true_implies]
    intro w
    exact ⟨hxw w, Set.mem_Icc.mpr ⟨hylow w, hyhigh w⟩⟩
  exact Set.mem_iUnion.mpr ⟨n, hbox⟩



theorem reductionExtraAux_lowerHeight_pos (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) (i : d.ι) : 0 < SiegelData.lowerHeight F d i := by
  let g : SL(2,F) := (d.σ i)⁻¹
  have hrow : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
    by_contra h
    push_neg at h
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    simp [h.1, h.2] at hd
  have hI : bottomRowFractionalIdeal F g ≠ 0 := by
    rw [bottomRowFractionalIdeal, FractionalIdeal.spanFinset_ne_zero]
    rcases hrow with h | h
    · exact ⟨0, Finset.mem_univ _, by simpa [bottomRow] using h⟩
    · exact ⟨1, Finset.mem_univ _, by simpa [bottomRow] using h⟩
  have hnorm : FractionalIdeal.absNorm (bottomRowFractionalIdeal F g) ≠ 0 := by
    intro hz
    exact hI (FractionalIdeal.absNorm_eq_zero_iff.mp hz)
  have hnormQ : 0 < FractionalIdeal.absNorm (bottomRowFractionalIdeal F g) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm hnorm)
  have hnormR : 0 < ((FractionalIdeal.absNorm (bottomRowFractionalIdeal F g) : ℚ) : ℝ) :=
    by exact_mod_cast hnormQ
  dsimp [SiegelData.lowerHeight]
  exact inv_pos.mpr (mul_pos hnormR d.C_M_pos)

theorem reductionExtraAux_volX_siegelSet_lt_top (P : Set (InfinitePlace F → ℂ))
    (hPmeas : MeasurableSet P) (hPbounded : Bornology.IsBounded P)
    (B c : ℝ) (hc : 0 < c) : volX F (siegelSet F P B c) < ⊤ := by
  rw [reductionExtraAux_volX_siegelSet_eq_source P hPmeas B c]
  change reductionExtraAux_weightedCoordVolume (F := F) (reductionExtraAux_siegelCoordRegion P B c) < ⊤
  obtain ⟨R, a, L, U, hR, ha, hL, hU, hcover⟩ :=
    reductionExtraAux_siegelCoordRegion_boxCover P hPbounded B c hc
  have hhi (n : ℕ) : U * a * 4 ^ (n + 1) = (U * a * 4) * 4 ^ n := by
    rw [pow_succ]
    ring
  have hcover' : reductionExtraAux_siegelCoordRegion P B c ⊆
      ⋃ n : ℕ, reductionExtraAux_siegelScaledBox R ((L * a) * 4 ^ n) ((U * a * 4) * 4 ^ n) := by
    simpa only [hhi] using hcover
  exact lt_of_le_of_lt (measure_mono hcover')
    (reductionExtraAux_weightedCoordVolume_scaledBox_union_lt_top R (L * a) (U * a * 4)
      (mul_pos hL ha) (mul_pos (mul_pos hU ha) (by norm_num)))

theorem reductionExtraAux_volX_smul_preimage_eq (g : SL(2,F)) (S : Set (X F))
    (hS : MeasurableSet S) :
    volX F ((fun z : X F => g • z) ⁻¹' S) = volX F S := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  have hf : Measurable (fun z : X F => g • z) :=
    (reductionExtraAux_continuousSL2FAction (F := F) g).measurable
  have hmap : Measure.map (fun z : X F => g • z) (volX F) = volX F :=
    (G3_volume (F := F)).1 (toInf F g)
  calc
    _ = Measure.map (fun z : X F => g • z) (volX F) S :=
      (Measure.map_apply hf hS).symm
    _ = _ := by rw [hmap]

theorem reductionExtraAux_volX_siegelUnion_lt_top (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) : volX F (SiegelData.unionSet F d) < ⊤ := by
  classical
  letI : Fintype d.ι := d.fintype
  let S : d.ι → Set (X F) := fun i =>
    (fun z : X F => (d.σ i)⁻¹ • z) ⁻¹' SiegelData.setAt F d i
  have hcover : SiegelData.unionSet F d ⊆ ⋃ i : d.ι, S i := by
    rintro z ⟨i, x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simpa [S] using hx
  have hfinite (i : d.ι) : volX F (S i) < ⊤ := by
    change volX F ((fun z : X F => (d.σ i)⁻¹ • z) ⁻¹'
      siegelSet F (d.P i) (2 * d.B i) (SiegelData.lowerHeight F d i)) < ⊤
    rw [reductionExtraAux_volX_smul_preimage_eq _ _
      (reductionExtraAux_measurableSet_siegelSet (d.P i) (d.P_measurable i) _ _)]
    exact reductionExtraAux_volX_siegelSet_lt_top (d.P i) (d.P_measurable i) (d.P_bounded i)
      _ _ (reductionExtraAux_lowerHeight_pos Γ d i)
  calc
    _ ≤ volX F (⋃ i : d.ι, S i) := measure_mono hcover
    _ ≤ ∑ i : d.ι, volX F (S i) := measure_iUnion_fintype_le (volX F) S
    _ < ⊤ := ENNReal.sum_lt_top.mpr (fun i hi => hfinite i)

/-- R12 `spec:fund-domain` — P-SPEC.md:225, 338–342. The lexicographically least point in each
Siegel-covered orbit is a measurable finite-volume fundamental domain when the action is free.
Correction from `sol-gate-spec`: require calibrated Siegel data so the covering premise holds. -/
theorem R12_fund_domain (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (hfree : FreeAction F Γ) (d : SiegelData F Γ) :
    let D := fundamentalDomainCandidate F Γ (SiegelData.unionSet F d)
    MeasurableSet D ∧ IsFundamentalDomain Γ D (volX F) ∧ volX F D < ⊤ := by
  change MeasurableSet (fundamentalDomainCandidate F Γ (SiegelData.unionSet F d)) ∧
    IsFundamentalDomain Γ (fundamentalDomainCandidate F Γ (SiegelData.unionSet F d))
      (volX F) ∧ volX F (fundamentalDomainCandidate F Γ (SiegelData.unionSet F d)) < ⊤
  have hDmeas := reductionExtraAux_fundamentalDomainCandidate_measurable Γ d
  refine ⟨hDmeas, ?_, ?_⟩
  · exact IsFundamentalDomain.mk' hDmeas.nullMeasurableSet
      (reductionExtraAux_candidate_existsUniqueRep Γ hfree d)
  · apply lt_of_le_of_lt (measure_mono ?_) (reductionExtraAux_volX_siegelUnion_lt_top Γ d)
    intro z hz
    exact hz.1


end ArtinPrimitiveRoots.A1.Spec
