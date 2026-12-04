import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart016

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

theorem zeroFreeAux_rows_sol_principalRw_uniform (hEuler : EulerHypotheses R η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖principalRw R sd W η U HA HC Z‖ ≤ C * Z ^ (7 / 15 - 5 / 10000 : ℝ) := by
  obtain ⟨AF, Aconv, C0, Cconv, hAF, hAconv, hC0, hCconv, hconv, hcontrol⟩ :=
    zeroFreeAux_rows_principal_kernel_control R sd W η U HA HC hEuler
  let I : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)
  have hIint : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) :=
    zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  have hI0 : 0 ≤ I := by dsimp [I]; exact integral_nonneg fun t => by positivity
  let Cpre : ℝ := C0 * Cconv * I * I
  let C : ℝ := Cpre + 1
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := by linarith
  let M : ℝ := C0 * Z ^ Estar (1 + δ1) (95 / 100) (1 / 6 + δ1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let K : ℂ → ℂ → ℂ → ℂ := rowKernel R sd W η U HA HC U.one Z
  have hline (tξ tw tz : ℝ) :
      ‖K ((1 + δ1 : ℝ) + tξ * Complex.I)
          ((95 / 100 : ℝ) + tw * Complex.I)
          ((1 / 6 + δ1 : ℝ) + tz * Complex.I)‖ ≤
        M * Real.exp (-((tξ + tz) ^ 2)) *
          (1 + |tz|) ^ (-Aconv) * (1 + |tw|) ^ (-2 : ℝ) := by
    let ξ : ℂ := (1 + δ1 : ℝ) + tξ * Complex.I
    let w : ℂ := (95 / 100 : ℝ) + tw * Complex.I
    let z : ℂ := (1 / 6 + δ1 : ℝ) + tz * Complex.I
    have hξre : ξ.re = 1 + δ1 := by simp [ξ]
    have hwre : w.re = 95 / 100 := by simp [w]
    have hzre : z.re = 1 / 6 + δ1 := by simp [z]
    have hξim : ξ.im = tξ := by simp [ξ]
    have hwim : w.im = tw := by simp [w]
    have hzim : z.im = tz := by simp [z]
    have h := hcontrol Z hZ ξ w z
      (by simpa [hξre]) (by norm_num [hξre, δ1])
      (by simpa [hwre]) (by simpa [hzre])
    simpa [K, ξ, w, z, M, hξre, hwre, hzre, hξim, hwim, hzim,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hinnerZ (tξ tw : ℝ) :
      ‖vertical (1 / 6 + δ1) (fun z => K
        ((1 + δ1 : ℝ) + tξ * Complex.I) ((95 / 100 : ℝ) + tw * Complex.I) z)‖ ≤
        M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) * (1 + |tw|) ^ (-2 : ℝ) := by
    let gZ : ℝ → ℝ := fun tz =>
      (M * (1 + |tw|) ^ (-2 : ℝ)) *
        (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv))
    have hgZ : Integrable gZ := by
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        (zeroFreeAux_rows_integrable_shifted_gaussian_poly Aconv tξ hAconv).const_mul
          (M * (1 + |tw|) ^ (-2 : ℝ))
    have hgZ0 : ∀ tz, 0 ≤ gZ tz := by intro tz; dsimp [gZ]; positivity
    have hboundZ : ∀ tz : ℝ,
        ‖(fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I)
          ((95 / 100 : ℝ) + tw * Complex.I) z)
            ((1 / 6 + δ1 : ℝ) + tz * Complex.I)‖ ≤ gZ tz := by
      intro tz
      have h := hline tξ tw tz
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (1 / 6 + δ1)
      (fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I)
        ((95 / 100 : ℝ) + tw * Complex.I) z) gZ hgZ hgZ0 hboundZ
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
      ‖vertical (95 / 100) (fun w => vertical (1 / 6 + δ1) (fun z =>
        K ((1 + δ1 : ℝ) + tξ * Complex.I) w z))‖ ≤
          M * Cconv * I * (1 + |tξ|) ^ (-2 : ℝ) := by
    let fW : ℂ → ℂ := fun w => vertical (1 / 6 + δ1) (fun z =>
      K ((1 + δ1 : ℝ) + tξ * Complex.I) w z)
    let gW : ℝ → ℝ := fun tw =>
      (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * (1 + |tw|) ^ (-2 : ℝ)
    have hgW : Integrable gW := by
      simpa [gW, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        hIint.const_mul (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ))
    have hgW0 : ∀ tw, 0 ≤ gW tw := by intro tw; dsimp [gW]; positivity
    have hboundW : ∀ tw : ℝ,
        ‖fW ((95 / 100 : ℝ) + tw * Complex.I)‖ ≤ gW tw := by
      intro tw
      have h := hinnerZ tξ tw
      simpa [fW, gW, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (95 / 100) fW gW hgW hgW0 hboundW
    calc
      _ ≤ ∫ tw : ℝ, gW tw := hv
      _ = (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * I := by
        dsimp [gW, I]
        rw [integral_const_mul]
      _ = M * Cconv * I * (1 + |tξ|) ^ (-2 : ℝ) := by ring
  have htriple :
      ‖tripleVertical (1 + δ1) (95 / 100) (1 / 6 + δ1) K‖ ≤ M * Cconv * I * I := by
    let fξ : ℂ → ℂ := fun ξ => vertical (95 / 100) (fun w =>
      vertical (1 / 6 + δ1) (fun z => K ξ w z))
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
    calc
      _ ≤ ∫ tξ : ℝ, gξ tξ := hv
      _ = (M * Cconv * I) * I := by
        dsimp [gξ, I]
        rw [integral_const_mul]
      _ = M * Cconv * I * I := by ring
  have hscale : M * Cconv * I * I =
      Cpre * Z ^ Estar (1 + δ1) (95 / 100) (1 / 6 + δ1) := by
    dsimp [M, Cpre]
    ring
  have htarget : 0 ≤ Z ^ (7 / 15 - 5 / 10000 : ℝ) :=
    Real.rpow_nonneg (by linarith : 0 ≤ Z) _
  have hCprele : Cpre ≤ C := by dsimp [C]; linarith
  unfold principalRw
  change ‖tripleVertical (1 + δ1) (95 / 100) (1 / 6 + δ1) K‖ ≤
    C * Z ^ (7 / 15 - 5 / 10000 : ℝ)
  calc
    _ ≤ M * Cconv * I * I := htriple
    _ = Cpre * Z ^ Estar (1 + δ1) (95 / 100) (1 / 6 + δ1) := hscale
    _ ≤ Cpre * Z ^ (7 / 15 - 5 / 10000 : ℝ) := by
      apply mul_le_mul_of_nonneg_left ?_ hCpre
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z)
        zeroFreeAux_rows_principalRw_exponent_bound
    _ ≤ C * Z ^ (7 / 15 - 5 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_right hCprele htarget

theorem zeroFreeAux_rows_vertical_const_mul (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    vertical σ (fun z => c * f z) = c * vertical σ f := by
  unfold vertical
  rw [integral_const_mul]
  ring

theorem zeroFreeAux_rows_doubleVertical_const_mul (σξ σz : ℝ) (c : ℂ)
    (f : ℂ → ℂ → ℂ) :
    vertical σξ (fun ξ => vertical σz (fun z => c * f ξ z)) =
      c * vertical σξ (fun ξ => vertical σz (fun z => f ξ z)) := by
  have hfun : (fun ξ => vertical σz (fun z => c * f ξ z)) =
      fun ξ => c * vertical σz (fun z => f ξ z) := by
    funext ξ
    exact zeroFreeAux_rows_vertical_const_mul σz c (f ξ)
  rw [hfun]
  exact zeroFreeAux_rows_vertical_const_mul σξ c (fun ξ => vertical σz (fun z => f ξ z))

theorem zeroFreeAux_rows_sol_principalRz_uniform (hEuler : EulerHypotheses R η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖principalRz R sd W η U HA HC Z‖ ≤ C * Z ^ (7 / 15 - 5 / 10000 : ℝ) := by
  obtain ⟨AF, CG, hAF, hCG, hGrowth⟩ := zeroFreeAux_rows_principalLS_growth_off_one (HA := HA) (S := S)
  obtain ⟨Aconv, Cconv, hAconv, hCconv, hconv⟩ := zf_height_convolution
    (2 : ℝ) (by norm_num)
  let Aheight : ℝ := Aconv + AF + 2
  obtain ⟨Cht, hCht, hheight⟩ := zf_height_decay R sd W
    (1 + δ1) (1 + δ1) 1 1 (16 / 100) (16 / 100) Aheight
    (by norm_num [δ1]) (by norm_num) (by norm_num [δ1]) (by rfl)
    (by dsimp [Aheight]; linarith [hAF, hAconv])
  obtain ⟨CH, hCH, hHbound⟩ := (po_H_product R η U HC hEuler).2.2.2
    (1 : ℝ) (by norm_num)
  obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
  let Cinv : ℝ := (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re * 2 ^ S.Sf.card
  have hCinv : 0 ≤ Cinv := by
    have hζ := zeroFreeAux_rows_small_dedekindZeta_real_nonneg (F := F) (1 + δ1) (by norm_num [δ1])
    have hζ' : 0 ≤ (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using hζ
    dsimp [Cinv]
    exact mul_nonneg hζ' (by positivity)
  let Cz : ℝ := CG * 6 ^ AF / (1 / 25 : ℝ)
  have hCz : 0 < Cz := by
    dsimp [Cz]
    exact div_pos (mul_pos hCG (Real.rpow_pos_of_pos (by norm_num : 0 < (6 : ℝ)) AF))
      (by norm_num)
  let B : ℝ := Cht * Cz * CH * Cinv * 2 ^ AF
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let I : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)
  have hIint : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) :=
    zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  have hI0 : 0 ≤ I := by dsimp [I]; exact integral_nonneg fun t => by positivity
  have hxi (t : ℝ) : ((1 + δ1 : ℝ) + t * Complex.I).re = 1 + δ1 := by simp
  have hz (t : ℝ) : ((16 / 100 : ℝ) + t * Complex.I).re = 16 / 100 := by simp
  have hLSz (t : ℝ) :
      ‖HA.LS S 1 (6 * ((16 / 100 : ℝ) + t * Complex.I))‖ ≤
        Cz * (2 + |t|) ^ AF := by
    let z : ℂ := (16 / 100 : ℝ) + t * Complex.I
    have hzr : z.re = 16 / 100 := by simp [z]
    have h := hGrowth (6 * z) (by norm_num [hzr]) (by norm_num [hzr]) (by norm_num [hzr])
    have hre : (6 * z).re = 6 * z.re := by simp
    have him : |(6 * z).im| = 6 * |t| := by simp [z, abs_mul]
    rw [hre, hzr, him] at h
    have hgap : |6 * (16 / 100 : ℝ) - 1| = 1 / 25 := by norm_num
    rw [hgap] at h
    have hbase : 2 + 6 * |t| ≤ 6 * (2 + |t|) := by nlinarith [abs_nonneg t]
    have hpow : (2 + 6 * |t|) ^ AF ≤ (6 : ℝ) ^ AF * (2 + |t|) ^ AF := by
      calc
        _ ≤ (6 * (2 + |t|)) ^ AF := Real.rpow_le_rpow (by positivity) hbase hAF
        _ = (6 : ℝ) ^ AF * (2 + |t|) ^ AF := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ ≤ CG * (2 + 6 * |t|) ^ AF / (1 / 25 : ℝ) := by simpa [z] using h
      _ ≤ CG * ((6 : ℝ) ^ AF * (2 + |t|) ^ AF) / (1 / 25 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCG.le) (by norm_num)
      _ = Cz * (2 + |t|) ^ AF := by dsimp [Cz]; ring
  have hH (tξ tz : ℝ) :
      ‖HC.H U.one ![(1 + δ1 : ℝ) + tξ * Complex.I, 1,
        (16 / 100 : ℝ) + tz * Complex.I]‖ ≤ CH := by
    have hregion : eulerNeighborhood ![(1 + δ1 : ℝ) + tξ * Complex.I, 1,
        (16 / 100 : ℝ) + tz * Complex.I] := by
      right
      change (998 / 1000 - 1 / 100000 < ((1 + δ1 : ℝ) + tξ * Complex.I).re ∧
        95 / 100 - 1 / 100000 < (1 : ℂ).re ∧
        16 / 100 - 1 / 100000 < ((16 / 100 : ℝ) + tz * Complex.I).re)
      constructor
      · have hδ : 0 < δ1 := by norm_num [δ1]
        rw [hxi tξ]
        linarith
      · constructor
        · norm_num
        · rw [hz tz]
          norm_num [δ1]
    have h := hHbound U.one ![(1 + δ1 : ℝ) + tξ * Complex.I, 1,
      (16 / 100 : ℝ) + tz * Complex.I] hregion
    simpa [U.q_one] using h
  have hInv (tξ : ℝ) :
      ‖(HA.LS S η ((1 + δ1 : ℝ) + tξ * Complex.I))⁻¹‖ ≤ Cinv := by
    have hs : 1 < ((1 + δ1 : ℝ) + tξ * Complex.I).re := by rw [hxi tξ]; norm_num [δ1]
    obtain ⟨_, hrecip⟩ := zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hs
    have hre : ((1 + δ1 : ℝ) + tξ * Complex.I).re = 1 + δ1 := hxi tξ
    rw [hre] at hrecip
    simpa [Cinv] using hrecip
  let Cpre : ℝ := ‖HA.RS S‖ * B * Cconv * I
  let C : ℝ := Cpre + 1
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := by linarith
  let F0 : ℂ → ℂ → ℂ := fun ξ z =>
    (Z : ℂ) ^ ((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z) *
      Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z *
        HA.LS S 1 (6 * z) * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ
  let K : ℂ → ℂ → ℂ := fun ξ z => weightW1hat W 1 * F0 ξ z
  have hPow (ξ z : ℂ) :
      ‖(Z : ℂ) ^ ((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z)‖ =
        Z ^ (a / 2 + ξ.re - 1 + h0 * z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZpos]
    have hre : (((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z).re) =
        a / 2 + ξ.re - 1 + h0 * z.re := by
      simp <;> ring
    rw [hre]
  have hEstar (ξ z : ℂ) :
      a / 2 + ξ.re - 1 + h0 * z.re = Estar ξ.re 1 z.re := by
    simp [Estar] <;> ring
  have hKnorm (ξ z : ℂ) :
      ‖K ξ z‖ = Z ^ Estar ξ.re 1 z.re *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W 1‖ *
        ‖HA.LS S 1 (6 * z)‖ * ‖HC.H U.one ![ξ, 1, z]‖ *
        ‖(HA.LS S η ξ)⁻¹‖ := by
    dsimp [K, F0]
    rw [div_eq_mul_inv]
    simp only [norm_mul, norm_inv]
    rw [hPow, hEstar]
    ring
  have hKline (tξ tz : ℝ) :
      ‖K ((1 + δ1 : ℝ) + tξ * Complex.I)
          ((16 / 100 : ℝ) + tz * Complex.I)‖ ≤
        B * Z ^ Estar (1 + δ1) 1 (16 / 100) *
          Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) := by
    let ξ : ℂ := (1 + δ1 : ℝ) + tξ * Complex.I
    let z : ℂ := (16 / 100 : ℝ) + tz * Complex.I
    have hξr : ξ.re = 1 + δ1 := by simp [ξ]
    have hzr : z.re = 16 / 100 := by simp [z]
    have hξim : ξ.im = tξ := by simp [ξ]
    have hzim : z.im = tz := by simp [z]
    have hh : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W 1‖ ≤
        Cht * Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aheight) := by
      have h := hheight ξ (1 : ℂ) z (by rw [hξr]) (by rw [hξr])
        (by norm_num) (by norm_num) (by rw [hzr] <;> norm_num)
        (by rw [hzr] <;> norm_num)
      simpa [hξr, hzr, hξim, hzim] using h
    have hZeta := hLSz tz
    have hH' := hH tξ tz
    have hInv' := hInv tξ
    have hAeq : Aheight = AF + (Aconv + 2) := by dsimp [Aheight]; ring
    have hpoly := zeroFreeAux_rows_principal_absorb_poly tz AF (Aconv + 2) hAF
    have hpoly' : (1 + |tz|) ^ (-Aheight) * (2 + |tz|) ^ AF ≤
        2 ^ AF * (1 + |tz|) ^ (-Aconv) := by
      rw [hAeq]
      calc
        _ ≤ 2 ^ AF * (1 + |tz|) ^ (-(Aconv + 2)) := hpoly
        _ ≤ 2 ^ AF * (1 + |tz|) ^ (-Aconv) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg tz]) (by linarith [hAconv]))
            (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _)
    have hbound : ‖K ξ z‖ ≤
        Z ^ Estar ξ.re 1 z.re *
          (Cht * Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aheight)) *
          (Cz * (2 + |tz|) ^ AF) * CH * Cinv := by
      rw [hKnorm]
      rw [hξr, hzr]
      gcongr
    have htargetPow : Z ^ Estar ξ.re 1 z.re =
        Z ^ Estar (1 + δ1) 1 (16 / 100) := by
      rw [hξr, hzr]
    rw [htargetPow] at hbound
    have hB : B = Cht * Cz * CH * Cinv * 2 ^ AF := by rfl
    calc
      _ ≤ Z ^ Estar (1 + δ1) 1 (16 / 100) *
          (Cht * Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aheight)) *
          (Cz * (2 + |tz|) ^ AF) * CH * Cinv := hbound
      _ ≤ B * Z ^ Estar (1 + δ1) 1 (16 / 100) *
          Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) := by
        rw [hB]
        have hpoint : (1 + |tz|) ^ (-Aheight) * (2 + |tz|) ^ AF ≤
            2 ^ AF * (1 + |tz|) ^ (-Aconv) := hpoly'
        have hrest : 0 ≤ Z ^ Estar (1 + δ1) 1 (16 / 100) *
            Real.exp (-((tξ + tz) ^ 2)) * (Cht * Cz * CH * Cinv) := by positivity
        calc
          _ = (Z ^ Estar (1 + δ1) 1 (16 / 100) *
              Real.exp (-((tξ + tz) ^ 2)) * (Cht * Cz * CH * Cinv)) *
                ((1 + |tz|) ^ (-Aheight) * (2 + |tz|) ^ AF) := by ring
          _ ≤ (Z ^ Estar (1 + δ1) 1 (16 / 100) *
                Real.exp (-((tξ + tz) ^ 2)) * (Cht * Cz * CH * Cinv)) *
              (2 ^ AF * (1 + |tz|) ^ (-Aconv)) :=
                mul_le_mul_of_nonneg_left hpoint hrest
          _ = B * Z ^ Estar (1 + δ1) 1 (16 / 100) *
              Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) := by rw [hB]; ring
  let M : ℝ := B * Z ^ Estar (1 + δ1) 1 (16 / 100)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hinnerZ (tξ : ℝ) :
      ‖vertical (16 / 100) (fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I) z)‖ ≤
        M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) := by
    let gZ : ℝ → ℝ := fun tz => M * (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv))
    have hgZ : Integrable gZ := by
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm] using
        (zeroFreeAux_rows_integrable_shifted_gaussian_poly Aconv tξ hAconv).const_mul M
    have hgZ0 : ∀ tz, 0 ≤ gZ tz := by intro tz; dsimp [gZ]; positivity
    have hboundZ : ∀ tz : ℝ, ‖(fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I) z)
        ((16 / 100 : ℝ) + tz * Complex.I)‖ ≤ gZ tz := by
      intro tz
      simpa [gZ, M, mul_assoc, mul_left_comm, mul_comm] using hKline tξ tz
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (16 / 100)
      (fun z => K ((1 + δ1 : ℝ) + tξ * Complex.I) z) gZ hgZ hgZ0 hboundZ
    calc
      _ ≤ ∫ tz : ℝ, gZ tz := hv
      _ = M * ∫ tz : ℝ, Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-Aconv) := by
        dsimp [gZ]
        rw [integral_const_mul]
      _ ≤ M * (Cconv * (1 + |tξ|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hconv tξ) (by positivity)
      _ = M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) := by ring
  have hDoubleNorm :
      ‖vertical (1 + δ1) (fun ξ => vertical (16 / 100) (fun z => K ξ z))‖ ≤
        M * Cconv * I := by
    let fξ : ℂ → ℂ := fun ξ => vertical (16 / 100) (fun z => K ξ z)
    let gξ : ℝ → ℝ := fun tξ => M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)
    have hgξ : Integrable gξ := by
      simpa [gξ, mul_assoc, mul_left_comm, mul_comm] using hIint.const_mul (M * Cconv)
    have hgξ0 : ∀ tξ, 0 ≤ gξ tξ := by intro tξ; dsimp [gξ]; positivity
    have hboundξ : ∀ tξ : ℝ, ‖fξ ((1 + δ1 : ℝ) + tξ * Complex.I)‖ ≤ gξ tξ := by
      intro tξ
      simpa [fξ, gξ, mul_assoc, mul_left_comm, mul_comm] using hinnerZ tξ
    have hv := zeroFreeAux_rows_vertical_norm_le_integral (1 + δ1) fξ gξ hgξ hgξ0 hboundξ
    calc
      _ ≤ ∫ tξ : ℝ, gξ tξ := hv
      _ = M * Cconv * I := by dsimp [gξ, I]; rw [integral_const_mul]
  have hRzEq :
      principalRz R sd W η U HA HC Z =
        HA.RS S * vertical (1 + δ1) (fun ξ => vertical (16 / 100) (fun z => K ξ z)) := by
    have hD := zeroFreeAux_rows_doubleVertical_const_mul (1 + δ1) (16 / 100)
      (weightW1hat W 1) F0
    unfold principalRz
    calc
      _ = HA.RS S * (weightW1hat W 1 *
          vertical (1 + δ1) (fun ξ => vertical (16 / 100) (fun z => F0 ξ z))) := by ring
      _ = _ := by rw [← hD]
  have hnormRz :
      ‖principalRz R sd W η U HA HC Z‖ ≤ ‖HA.RS S‖ * M * Cconv * I := by
    calc
      _ = ‖HA.RS S‖ *
          ‖vertical (1 + δ1) (fun ξ => vertical (16 / 100) (fun z => K ξ z))‖ := by
            rw [hRzEq, norm_mul]
      _ ≤ ‖HA.RS S‖ * (M * Cconv * I) :=
        mul_le_mul_of_nonneg_left hDoubleNorm (norm_nonneg _)
      _ = ‖HA.RS S‖ * M * Cconv * I := by ring
  have hscale : ‖HA.RS S‖ * M * Cconv * I =
      Cpre * Z ^ Estar (1 + δ1) 1 (16 / 100) := by
    dsimp [Cpre, M]
    ring
  have htarget : 0 ≤ Z ^ (7 / 15 - 5 / 10000 : ℝ) :=
    Real.rpow_nonneg (by linarith : 0 ≤ Z) _
  have hCprele : Cpre ≤ C := by dsimp [C]; linarith
  calc
    _ ≤ Cpre * Z ^ Estar (1 + δ1) 1 (16 / 100) := by rw [← hscale]; exact hnormRz
    _ ≤ Cpre * Z ^ (7 / 15 - 5 / 10000 : ℝ) := by
      apply mul_le_mul_of_nonneg_left ?_ hCpre
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z)
      exact zeroFreeAux_rows_principalRz_exponent_bound
    _ ≤ C * Z ^ (7 / 15 - 5 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_right hCprele htarget


end ZeroFree

end ArtinPrimitiveRoots.A2
