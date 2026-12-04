import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart010
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart011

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

/-- zf:small-rows, 06:479–551: any subset of a nonprincipal dyad, with explicit cardinal cost. -/
theorem zf_small_rows : EulerHypotheses R η → ∀ α B ε : ℝ, 0 ≤ α → 0 < B → 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ T Z : ℝ, 1 ≤ T → 2 ≤ Z → ∀ rows : Finset U.U,
    (∀ u ∈ rows, u ≠ U.one ∧ u ∈ frequencyDyad η U T) → (rows.card : ℝ) ≤ B * T ^ α →
      rowContribution R sd W η U rows Z = tripleVertical (1 + δ1) (3 / 1000) (4 / 10)
        (fun ξ w z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) ∧
      ‖rowContribution R sd W η U rows Z‖ ≤
        C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (α + 1 / 2 - 4 / 10 + ε) := by
  intro hEuler α B ε hα hB hε
  obtain ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, hAeq, hAdecPos,
      hC0, hCconv, hconv, hcontrol⟩ :=
    zeroFreeAux_rows_small_kernel_control R sd W η U HA HC hEuler ε hε
  let I : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)
  have hIint : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) :=
    zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun t => by positivity
  let p : ℝ := 1 / 10 + ε
  have hp : 0 < p := by dsimp [p]; linarith
  let Cpre : ℝ := C0 * Cconv * I * I * B * 2 ^ p
  let C : ℝ := Cpre + 1
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro T Z hT hZ rows hrows hcard
  have hTpos : 0 < T := by linarith
  have hZpos : 0 < Z := by linarith
  let K : ℂ → ℂ → ℂ → ℂ := fun ξ w z =>
    ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z
  have huRows : ∀ u ∈ rows, u ≠ U.one := fun u hu => (hrows u hu).1
  have hIntAt (σξ σw σz : ℝ)
      (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4)
      (hwlo : 3 / 1000 ≤ σw) (hwhi : σw ≤ 4)
      (hzlo : 4 / 10 ≤ σz) (hzhi : σz ≤ 2) :
      Integrable (fun q : ℝ × (ℝ × ℝ) =>
        K (σξ + q.1 * Complex.I) (σw + q.2.1 * Complex.I)
          (σz + q.2.2 * Complex.I)) (volume.prod (volume.prod volume)) := by
    simpa [K] using zeroFreeAux_rows_small_kernel_sum_integrable R sd W η U HA HC hEuler ε hε Z hZ
      rows huRows σξ σw σz hξlo hξhi hwlo hwhi hzlo hzhi
  have hSwapWZ (σξ σw σz : ℝ)
      (hInt : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        K (σξ + q.1 * Complex.I) (σw + q.2.1 * Complex.I)
          (σz + q.2.2 * Complex.I)) (volume.prod (volume.prod volume))) :
      tripleVertical σξ σw σz K =
        tripleVertical σξ σz σw (fun ξ z w => K ξ w z) := by
    let f : ℝ → ℝ → ℝ → ℂ := fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)
    have hleft : tripleVertical σξ σw σz K =
        tripleVertical σξ σw σz (fun ξ w z => f ξ.im w.im z.im) := by
      apply zeroFreeAux_rows_tripleVertical_congr_lines
      intro tξ tw tz
      simp [f]
    have hf : Integrable (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2.1 q.2.2)
        (volume.prod (volume.prod volume)) := by
      simpa [f] using hInt
    have hmid := zeroFreeAux_rows_small_triple_swap_wz σξ σw σz f hf
    have hright : tripleVertical σξ σz σw (fun ξ z w => f ξ.im w.im z.im) =
        tripleVertical σξ σz σw (fun ξ z w => K ξ w z) := by
      apply zeroFreeAux_rows_tripleVertical_congr_lines
      intro tξ tz tw
      simp [f]
    exact hleft.trans (hmid.trans hright)
  have hSwapOuter (σξ σw σz : ℝ)
      (hInt : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        K (σξ + q.1 * Complex.I) (σw + q.2.1 * Complex.I)
          (σz + q.2.2 * Complex.I)) (volume.prod (volume.prod volume))) :
      tripleVertical σξ σw σz K =
        vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => K ξ w z))) := by
    let f : ℝ → ℝ → ℝ → ℂ := fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)
    have hleft : tripleVertical σξ σw σz K =
        tripleVertical σξ σw σz (fun ξ w z => f ξ.im w.im z.im) := by
      apply zeroFreeAux_rows_tripleVertical_congr_lines
      intro tξ tw tz
      simp [f]
    have hf : Integrable (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2.1 q.2.2)
        (volume.prod (volume.prod volume)) := by
      simpa [f] using hInt
    have hmid := zeroFreeAux_rows_small_triple_swap_outer σξ σw σz f hf
    have hright :
        vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => f ξ.im w.im z.im))) =
          vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => K ξ w z))) := by
      apply zeroFreeAux_rows_vertical_congr σw
      intro tw
      apply zeroFreeAux_rows_vertical_congr σz
      intro tz
      apply zeroFreeAux_rows_vertical_congr σξ
      intro tξ
      simp [f]
    exact hleft.trans (hmid.trans hright)
  have hI44z := hIntAt 4 4 (4 / 10)
    (by norm_num [δ1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hI4wz := hIntAt 4 (3 / 1000) (4 / 10)
    (by norm_num [δ1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hI1wz := hIntAt (1 + δ1) (3 / 1000) (4 / 10)
    (by rfl) (by norm_num [δ1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hShiftZ : tripleVertical 4 4 2 K = tripleVertical 4 4 (4 / 10) K := by
    unfold tripleVertical
    apply zeroFreeAux_rows_vertical_congr 4
    intro tξ
    let ξ : ℂ := 4 + tξ * Complex.I
    have hξ : ξ.re = 4 := by simp [ξ]
    apply zeroFreeAux_rows_vertical_congr 4
    intro tw
    let w : ℂ := 4 + tw * Complex.I
    have hw : w.re = 4 := by simp [w]
    simpa [K, ξ, w] using
      (zeroFreeAux_rows_small_shift_z R sd W η U HA HC hEuler ε hε Z hZ rows
        huRows ξ w (by norm_num [hξ, δ1]) (by norm_num [hξ]) hw)
  have hShiftWswap :
      tripleVertical 4 (4 / 10) 4 (fun ξ z w => K ξ w z) =
        tripleVertical 4 (4 / 10) (3 / 1000) (fun ξ z w => K ξ w z) := by
    unfold tripleVertical
    apply zeroFreeAux_rows_vertical_congr 4
    intro tξ
    let ξ : ℂ := 4 + tξ * Complex.I
    have hξ : ξ.re = 4 := by simp [ξ]
    apply zeroFreeAux_rows_vertical_congr (4 / 10)
    intro tz
    let z : ℂ := (4 / 10 : ℝ) + tz * Complex.I
    have hz : z.re = 4 / 10 := by simp [z]
    simpa [K, ξ, z] using
      (zeroFreeAux_rows_small_shift_w R sd W η U HA HC hEuler ε hε Z hZ rows
        huRows ξ z (by norm_num [hξ, δ1]) (by norm_num [hξ]) hz)
  have hSwapStart := hSwapWZ 4 4 (4 / 10) hI44z
  have hSwapEnd := hSwapWZ 4 (3 / 1000) (4 / 10) hI4wz
  have hShiftW : tripleVertical 4 4 (4 / 10) K =
      tripleVertical 4 (3 / 1000) (4 / 10) K := by
    exact hSwapStart.trans (hShiftWswap.trans hSwapEnd.symm)
  have hSwapOuterStart := hSwapOuter 4 (3 / 1000) (4 / 10) hI4wz
  have hShiftXiNested :
      vertical (3 / 1000) (fun w => vertical (4 / 10) (fun z => vertical 4 (fun ξ => K ξ w z))) =
        vertical (3 / 1000) (fun w =>
          vertical (4 / 10) (fun z => vertical (1 + δ1) (fun ξ => K ξ w z))) := by
    apply zeroFreeAux_rows_vertical_congr (3 / 1000)
    intro tw
    let w : ℂ := (3 / 1000 : ℝ) + tw * Complex.I
    have hw : w.re = 3 / 1000 := by simp [w]
    apply zeroFreeAux_rows_vertical_congr (4 / 10)
    intro tz
    let z : ℂ := (4 / 10 : ℝ) + tz * Complex.I
    have hz : z.re = 4 / 10 := by simp [z]
    simpa [K, w, z] using
      (zeroFreeAux_rows_small_shift_xi R sd W η U HA HC hEuler ε hε Z hZ rows huRows w z hw hz)
  have hSwapOuterEnd := hSwapOuter (1 + δ1) (3 / 1000) (4 / 10) hI1wz
  have hShiftXi : tripleVertical 4 (3 / 1000) (4 / 10) K =
      tripleVertical (1 + δ1) (3 / 1000) (4 / 10) K := by
    exact hSwapOuterStart.trans (hShiftXiNested.trans hSwapOuterEnd.symm)
  have hinitial := zeroFreeAux_rows_initial_rowContribution_eq R sd W η U HA HC hEuler Z rows
  have hrowEq : rowContribution R sd W η U rows Z =
      tripleVertical (1 + δ1) (3 / 1000) (4 / 10) K := by
    simpa [K] using hinitial.trans (hShiftZ.trans (hShiftW.trans hShiftXi))
  have hqsum :
      (∑ u ∈ rows, (U.q u) ^ p) ≤ B * 2 ^ p * T ^ (α + p) := by
    calc
      _ ≤ ∑ _u ∈ rows, (2 * T) ^ p := by
        apply Finset.sum_le_sum
        intro u hu
        have hfreq := (hrows u hu).2
        change T ≤ U.q u ∧ U.q u < 2 * T at hfreq
        exact Real.rpow_le_rpow (U.q_pos u).le hfreq.2.le (by linarith [hp])
      _ = (rows.card : ℝ) * (2 * T) ^ p := by simp
      _ ≤ (B * T ^ α) * (2 * T) ^ p :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
      _ = B * 2 ^ p * T ^ (α + p) := by
        have hmul : (2 * T) ^ p = 2 ^ p * T ^ p :=
          Real.mul_rpow (by norm_num) (by linarith)
        rw [hmul]
        calc
          _ = B * 2 ^ p * (T ^ α * T ^ p) := by ring
          _ = _ := by rw [← Real.rpow_add hTpos]
  let M : ℝ := C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) *
    (B * 2 ^ p * T ^ (α + p))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hline (tξ tw tz : ℝ) :
      ‖K ((1 + δ1 : ℝ) + tξ * Complex.I)
          ((3 / 1000 : ℝ) + tw * Complex.I) ((4 / 10 : ℝ) + tz * Complex.I)‖ ≤
        M * (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) *
          (1 + |tw|) ^ (-2 : ℝ)) := by
    let ξ : ℂ := (1 + δ1 : ℝ) + tξ * Complex.I
    let w : ℂ := (3 / 1000 : ℝ) + tw * Complex.I
    let z : ℂ := (4 / 10 : ℝ) + tz * Complex.I
    have hξre : ξ.re = 1 + δ1 := by simp [ξ]
    have hwre : w.re = 3 / 1000 := by simp [w]
    have hzre : z.re = 4 / 10 := by simp [z]
    have hξim : ξ.im = tξ := by simp [ξ]
    have hwim : w.im = tw := by simp [w]
    have hzim : z.im = tz := by simp [z]
    let H : ℝ := Real.exp (-((tξ + tz) ^ 2)) *
      (1 + |tz|) ^ (-Aconv) * (1 + |tw|) ^ (-2 : ℝ)
    have hsumNorm := norm_sum_le rows (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hrow (u : U.U) (hu : u ∈ rows) :
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * (U.q u) ^ p * H := by
      have h := hcontrol Z hZ u (huRows u hu) ξ w z
        (by simpa [hξre]) (by norm_num [hξre, δ1])
        (by simpa [hwre]) (by norm_num [hwre])
        (by simpa [hzre]) (by norm_num [hzre])
      have hpq : p = 1 / 10 + ε := by rfl
      simpa [ξ, w, z, H, hξre, hwre, hzre, hξim, hwim, hzim, hpq,
        mul_assoc, mul_left_comm, mul_comm] using h
    have hsumBound :
        (∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖) ≤
          ∑ u ∈ rows,
            C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * (U.q u) ^ p * H :=
      Finset.sum_le_sum fun u hu => hrow u hu
    have hsumEq :
        (∑ u ∈ rows,
          C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * (U.q u) ^ p * H) =
            (C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * H) *
              ∑ u ∈ rows, (U.q u) ^ p := by
      calc
        _ = ∑ u ∈ rows,
            (C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * H) * (U.q u) ^ p := by
              apply Finset.sum_congr rfl
              intro u hu
              ring
        _ = _ := by rw [Finset.mul_sum]
    have hleft : 0 ≤ C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * H := by
      dsimp [H]
      positivity
    have hcoeff :
        (C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * H) *
            ∑ u ∈ rows, (U.q u) ^ p ≤ M * H := by
      calc
        _ ≤ (C0 * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * H) *
            (B * 2 ^ p * T ^ (α + p)) := mul_le_mul_of_nonneg_left hqsum hleft
        _ = M * H := by dsimp [M]; ring
    calc
      ‖K ξ w z‖ ≤ ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
        simpa [K] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
      _ ≤ _ := hcoeff
      _ = _ := by simp [H, mul_assoc, mul_left_comm, mul_comm]
  have hinnerZ (tξ tw : ℝ) :
      ‖vertical (4 / 10) (fun z => K
          ((1 + δ1 : ℝ) + tξ * Complex.I) ((3 / 1000 : ℝ) + tw * Complex.I) z)‖ ≤
        M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) * (1 + |tw|) ^ (-2 : ℝ) := by
    let gZ : ℝ → ℝ := fun tz =>
      (M * (1 + |tw|) ^ (-2 : ℝ)) *
        (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv))
    have hgZ : Integrable gZ := by
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        (zeroFreeAux_rows_integrable_shifted_gaussian_poly Aconv tξ hAconv).const_mul
          (M * (1 + |tw|) ^ (-2 : ℝ))
    have hgZ0 : ∀ tz, 0 ≤ gZ tz := by intro tz; dsimp [gZ]; positivity
    have hboundZ : ∀ tz : ℝ, ‖(fun z => K
        ((1 + δ1 : ℝ) + tξ * Complex.I) ((3 / 1000 : ℝ) + tw * Complex.I) z)
          ((4 / 10 : ℝ) + tz * Complex.I)‖ ≤ gZ tz := by
      intro tz
      have h := hline tξ tw tz
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (4 / 10)
      (fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I) ((3 / 1000 : ℝ) + tw * Complex.I) z)
      gZ hgZ hgZ0 hboundZ
    calc
      _ ≤ ∫ tz : ℝ, gZ tz := hv
      _ = (M * (1 + |tw|) ^ (-2 : ℝ)) *
          ∫ tz : ℝ, Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) := by
            dsimp [gZ]
            rw [integral_const_mul]
      _ ≤ (M * (1 + |tw|) ^ (-2 : ℝ)) *
          (Cconv * (1 + |tξ|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hconv tξ) (by positivity)
      _ = M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) * (1 + |tw|) ^ (-2 : ℝ) := by ring
  have hinnerW (tξ : ℝ) :
      ‖vertical (3 / 1000) (fun w => vertical (4 / 10) (fun z => K
          ((1 + δ1 : ℝ) + tξ * Complex.I) w z))‖ ≤
        M * Cconv * I * (1 + |tξ|) ^ (-2 : ℝ) := by
    let fW : ℂ → ℂ := fun w => vertical (4 / 10) (fun z => K
      ((1 + δ1 : ℝ) + tξ * Complex.I) w z)
    let gW : ℝ → ℝ := fun tw =>
      (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * (1 + |tw|) ^ (-2 : ℝ)
    have hgW : Integrable gW := by
      simpa [gW, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        hIint.const_mul (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ))
    have hgW0 : ∀ tw, 0 ≤ gW tw := by intro tw; dsimp [gW]; positivity
    have hboundW : ∀ tw : ℝ, ‖fW ((3 / 1000 : ℝ) + tw * Complex.I)‖ ≤ gW tw := by
      intro tw
      have h := hinnerZ tξ tw
      simpa [fW, gW, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (3 / 1000) fW gW hgW hgW0 hboundW
    calc
      _ ≤ ∫ tw : ℝ, gW tw := hv
      _ = (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * I := by
        dsimp [gW, I]
        rw [integral_const_mul]
      _ = M * Cconv * I * (1 + |tξ|) ^ (-2 : ℝ) := by ring
  have htriple :
      ‖tripleVertical (1 + δ1) (3 / 1000) (4 / 10) K‖ ≤ M * Cconv * I * I := by
    let fξ : ℂ → ℂ := fun ξ => vertical (3 / 1000) (fun w => vertical (4 / 10) (fun z =>
      K ξ w z))
    let gξ : ℝ → ℝ := fun tξ => (M * Cconv * I) * (1 + |tξ|) ^ (-2 : ℝ)
    have hgξ : Integrable gξ := by
      simpa [gξ, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        hIint.const_mul (M * Cconv * I)
    have hgξ0 : ∀ tξ, 0 ≤ gξ tξ := by intro tξ; dsimp [gξ]; positivity
    have hboundξ : ∀ tξ : ℝ,
        ‖fξ ((1 + δ1 : ℝ) + tξ * Complex.I)‖ ≤ gξ tξ := by
      intro tξ
      have h := hinnerW tξ
      simpa [fξ, gξ, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (1 + δ1) fξ gξ hgξ hgξ0 hboundξ
    change ‖vertical (1 + δ1) fξ‖ ≤ M * Cconv * I * I
    calc
      _ ≤ ∫ tξ : ℝ, gξ tξ := hv
      _ = (M * Cconv * I) * I := by
        dsimp [gξ, I]
        rw [integral_const_mul]
      _ = M * Cconv * I * I := by ring
  have hMbound : M * Cconv * I * I =
      Cpre * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (α + p) := by
    dsimp [M, Cpre]
    ring
  have hbaseNonneg :
      0 ≤ Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (α + p) := by
    positivity
  have hCprele : Cpre ≤ C := by dsimp [C]; linarith
  have htargetExp : α + p = α + 1 / 2 - 4 / 10 + ε := by
    dsimp [p]
    ring
  refine ⟨?_, ?_⟩
  · exact hrowEq
  · calc
      ‖rowContribution R sd W η U rows Z‖ =
          ‖tripleVertical (1 + δ1) (3 / 1000) (4 / 10) K‖ := by rw [hrowEq]
      _ ≤ M * Cconv * I * I := htriple
      _ = Cpre * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (α + p) := hMbound
      _ ≤ C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (α + p) := by
        calc
          _ = (Cpre * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10)) * T ^ (α + p) := by ring
          _ ≤ (C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10)) * T ^ (α + p) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCprele (Real.rpow_nonneg hZpos.le _))
              (Real.rpow_nonneg hTpos.le _)
          _ = _ := by ring
      _ = C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) *
          T ^ (α + 1 / 2 - 4 / 10 + ε) := by rw [htargetExp]
variable (ZD : ZeroDensityData η U HA)

end ZeroFree

end ArtinPrimitiveRoots.A2
