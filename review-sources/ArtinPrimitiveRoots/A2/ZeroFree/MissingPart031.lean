import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart030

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
theorem zeroFreeAux_rowKernel_rectangle_difference (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : ZD.U0 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (hGood : u ∉ ZD.E T)
    (Z : ℝ) (hZ : 0 < Z) (w z : ℂ)
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10) :
    let H := T ^ ZD.ρ
    Complex.I • ((∫ y : ℝ in -H..H,
          rowKernel R sd W η U HA HC u Z ((1 + δ1 : ℝ) + y * Complex.I) w z) -
        ∫ y : ℝ in -H..H,
          rowKernel R sd W η U HA HC u Z ((998 / 1000 : ℝ) + y * Complex.I) w z) =
      (∫ x : ℝ in (998 / 1000)..(1 + δ1),
          rowKernel R sd W η U HA HC u Z (x + H * Complex.I) w z) -
        ∫ x : ℝ in (998 / 1000)..(1 + δ1),
          rowKernel R sd W η U HA HC u Z (x + (-H) * Complex.I) w z := by
  dsimp
  let a : ℝ := 998 / 1000
  let b : ℝ := 1 + δ1
  let H : ℝ := T ^ ZD.ρ
  have hT2 : 2 ≤ T := le_trans ZD.U0_two hT
  have hH : 0 < H := Real.rpow_pos_of_pos (by linarith) _
  have hab : a ≤ b := by norm_num [a, b, δ1]
  have hLeftRe : ((a : ℂ) - H * Complex.I).re = a := by simp
  have hRightRe : ((b : ℂ) + H * Complex.I).re = b := by simp
  have hLeftIm : ((a : ℂ) - H * Complex.I).im = -H := by simp
  have hRightIm : ((b : ℂ) + H * Complex.I).im = H := by simp
  let G : ℂ → ℂ := fun ξ => rowKernel R sd W η U HA HC u Z ξ w z
  have hcontξ := zeroFreeAux_rowKernel_continuous_xi (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) (ZD := ZD) hEuler u hu T hT
    hShell hGood Z hZ w z hw hz
  have hcont : ContinuousOn G
      (Set.uIcc ((a : ℂ) - H * Complex.I).re ((b : ℂ) + H * Complex.I).re ×ℂ
        Set.uIcc ((a : ℂ) - H * Complex.I).im ((b : ℂ) + H * Complex.I).im) := by
    apply hcontξ.mono
    intro ξ hξ
    rw [Complex.mem_reProdIm, hLeftRe, hRightRe, Set.uIcc_of_le hab,
      hLeftIm, hRightIm, Set.uIcc_of_le (by linarith : -H ≤ H)] at hξ
    rcases hξ with ⟨⟨hξlo, hξhi⟩, ⟨hξimlo, hξimhi⟩⟩
    have him : |ξ.im| ≤ H := abs_le.mpr ⟨hξimlo, hξimhi⟩
    have hξrange : 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
        |ξ.im| ≤ 2 * T ^ ZD.ρ := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [a] using hξlo
      · simpa [b] using hξhi
      · dsimp [H] at him ⊢
        nlinarith [hH.le, him]
    exact hξrange
  have hrect : ArtinPrimitiveRoots.A2.QSP2.rectInt G
      ((a : ℂ) - H * Complex.I) ((b : ℂ) + H * Complex.I) = 0 := by
    apply ArtinPrimitiveRoots.A2.QSP2.rectInt_eq_zero
      (s := (∅ : Set ℂ)) Set.countable_empty hcont
    intro ξ hξ
    have hcoords := hξ.1
    rw [Complex.mem_reProdIm, hLeftRe, hRightRe, hLeftIm, hRightIm,
      min_eq_left hab, max_eq_right hab,
      min_eq_left (by linarith : -H ≤ H), max_eq_right (by linarith : -H ≤ H)] at hcoords
    rcases hcoords with ⟨⟨hξlo, hξhi⟩, ⟨hξimlo, hξimhi⟩⟩
    have him : |ξ.im| ≤ H := abs_le.mpr ⟨hξimlo.le, hξimhi.le⟩
    have hξrange : 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
        |ξ.im| ≤ 2 * T ^ ZD.ρ := by
      refine ⟨?_, ?_, ?_⟩
      · exact le_of_lt (by simpa [a] using hξlo)
      · exact le_of_lt (by simpa [b] using hξhi)
      · dsimp [H] at him ⊢
        nlinarith [hH.le, him]
    exact zeroFreeAux_rowKernel_differentiable_xi (R := R) (sd := sd) (W := W)
      (η := η) (U := U) (HA := HA) (HC := HC) (ZD := ZD) hEuler u hu T hT
      hShell hGood Z hZ w z hw hz ξ hξrange
  have hdiff := ArtinPrimitiveRoots.A2.ProbeAsym.rectangle_vertical_difference hrect
  simpa [G, a, b, H] using hdiff

theorem zeroFreeAux_vertical_pair_eq_integral_prod_aux {σw σz : ℝ} (f : ℂ → ℂ → ℂ)
    (hf : Integrable (fun t : ℝ × ℝ =>
      f (σw + t.1 * Complex.I) (σz + t.2 * Complex.I)) (volume.prod volume)) :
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

def zeroFreeAux_rowKernelAt (u : U.U) (Z : ℝ) (ξ w z : ℂ) : ℂ :=
  rowKernel R sd W η U HA HC u Z ξ w z

def zeroFreeAux_rowKernelHeightFiber (u : U.U) (Z : ℝ) (ξ : ℂ) : ℝ × ℝ → ℂ :=
  fun t => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
    (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I)

def zeroFreeAux_rowKernelHeightPair (u : U.U) (Z : ℝ) (ξ : ℂ) : ℂ :=
  vertical (3 / 1000) (fun w => vertical (4 / 10)
    (fun z => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ w z))

theorem zeroFreeAux_rowKernel_pair_continuousOn (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : ZD.U0 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (hGood : u ∉ ZD.E T)
    (Z ε A1 : ℝ) (hZ : 1 ≤ Z) (hε : 0 < ε) (hA1 : 1 / ZD.ρ < A1)
    (Sξ : Set ℂ)
    (hSsubset : Sξ ⊆ {ξ : ℂ | 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
      |ξ.im| ≤ 2 * T ^ ZD.ρ})
    (hSheight : ∀ ξ ∈ Sξ, |ξ.im| ≤ T ^ ZD.ρ) :
    (∀ ξ ∈ Sξ, Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume)) ∧
      ContinuousOn (zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z) Sξ := by
  obtain ⟨AF, Ac, Adec, Cconv, CD, CP, CK, CH,
      hAF, hAc, hGap, hAcAdec, hCconv, hCD, hCP, hCK, hCH,
      hconv, hDecay, hPrincipal, hKummer, hHbound⟩ :=
    zeroFreeAux_rowKernel_good_constants (R := R) (sd := sd) (W := W) (η := η) (U := U)
      (HA := HA) (HC := HC) (ZD := ZD) hEuler ε A1 hε hA1
  have hTpos : 0 < T := by
    have hT2 : 2 ≤ T := le_trans ZD.U0_two hT
    linarith
  have hAdecPos : 0 < Adec := by
    have : 0 < AF + 3 := by linarith
    exact lt_of_lt_of_le this hGap
  have hqUpper : U.q u ≤ 2 * T := by
    have hq : T ≤ U.q u ∧ U.q u < 2 * T := by
      change u ∈ {u | T ≤ U.q u ∧ U.q u < 2 * T} at hShell
      exact hShell
    exact le_of_lt hq.2
  obtain ⟨Brec, hBrec, hrec⟩ := ZD.reciprocal (ε / 3) (by linarith)
  let Ht : ℝ := T ^ ZD.ρ
  let wLine : ℝ → ℂ := fun t => ((3 / 1000 : ℝ) : ℂ) + t * Complex.I
  let zLine : ℝ → ℂ := fun t => ((4 / 10 : ℝ) : ℂ) + t * Complex.I
  have hwLine (t : ℝ) : (wLine t).re = 3 / 1000 := by simp [wLine]
  have hzLine (t : ℝ) : (zLine t).re = 4 / 10 := by simp [zLine]
  let Etop : ℝ := Estar (1 + δ1) (3 / 1000) (4 / 10)
  let Ckernel : ℝ := CD * CP * CK * CH * Brec * 2 ^ AF *
    2 ^ (1 / 10 + ε / 3 + ε / 3)
  let Bdom : ℝ := Ckernel * Z ^ Etop * T ^ (1 / 10 + ε) * Real.exp (Ht ^ 2)
  have hEtop : ∀ ξ ∈ Sξ, Estar ξ.re (3 / 1000) (4 / 10) ≤ Etop := by
    intro ξ hξ
    have hξhi := (hSsubset hξ).2.1
    dsimp [Etop, Estar]
    linarith
  have hBdom : 0 ≤ Bdom := by positivity
  have hW : Integrable (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) := by
    have hh : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
    simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) hh)
  have hG : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hProd : Integrable (fun t : ℝ × ℝ =>
      (1 + |t.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) :=
    hW.mul_prod hG
  have hMajorant : Integrable (fun t : ℝ × ℝ =>
      Bdom * ((1 + |t.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2))) :=
    hProd.const_mul Bdom
  let Fξ : ℂ → ℝ × ℝ → ℂ := zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z
  have hFmeas : ∀ ξ ∈ Sξ, AEStronglyMeasurable (Fξ ξ) (volume.prod volume) := by
    intro ξ hξ
    have hξlo := (hSsubset hξ).1
    have hcont := zeroFreeAux_rowKernel_continuous_wz (R := R) (sd := sd) (W := W) (η := η)
      (U := U) (HA := HA) (HC := HC) hEuler u hu Z (by linarith) ξ hξlo
    have hcontF : Continuous (Fξ ξ) := by
      change Continuous (fun t : ℝ × ℝ => rowKernel R sd W η U HA HC u Z ξ
        (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
        (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I))
      simpa [Complex.ofReal_div] using hcont
    exact hcontF.aestronglyMeasurable
  have hFbound : ∀ ξ ∈ Sξ, ∀ t : ℝ × ℝ, ‖Fξ ξ t‖ ≤
      Bdom * ((1 + |t.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) := by
    intro ξ hξ t
    have hxi := hSsubset hξ
    have hInv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ Brec * T ^ (ε / 3) :=
      (hrec T hT u hShell hGood ξ hxi.1 hxi.2.2).2
    have hpEuler : eulerNeighborhood ![ξ, wLine t.1, zLine t.2] := by
      left
      refine ⟨?_, ?_, ?_⟩
      · have hlt : (998 / 1000 : ℝ) - 1 / 100000 < (998 / 1000 : ℝ) := by norm_num
        exact hlt.trans_le hxi.1
      · have hlt : (3 / 1000 : ℝ) - 1 / 100000 < (3 / 1000 : ℝ) := by norm_num
        simpa [wLine] using hlt
      · have hlt : (4 / 10 : ℝ) - 1 / 100000 < (4 / 10 : ℝ) := by norm_num
        simpa [zLine] using hlt
    have hdec := hDecay ξ (wLine t.1) (zLine t.2) hxi.1 hxi.2.1
      (hwLine t.1) (hzLine t.2)
    have hp := hPrincipal (zLine t.2) (hzLine t.2)
    have hk := hKummer u hu (wLine t.1) (by rw [hwLine]) (by rw [hwLine]; norm_num)
    have hh := hHbound u ![ξ, wLine t.1, zLine t.2] hpEuler
    have hrow := zeroFreeAux_rowKernel_shell_height_bound (R := R) (sd := sd) (W := W)
      (η := η) (U := U) (HA := HA) (HC := HC) u Z T ε ξ (wLine t.1) (zLine t.2)
      (by linarith) hTpos hε hqUpper hCD.le hCP.le hCK.le hCH.le hBrec.le hAF.le hGap
      hdec hp hk hh hInv (hwLine t.1) (hzLine t.2)
    have hZpow : Z ^ Estar ξ.re (3 / 1000) (4 / 10) ≤ Z ^ Etop :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (hEtop ξ hξ)
    have hCtop0 : 0 ≤ Ckernel * Z ^ Etop * T ^ (1 / 10 + ε) := by
      dsimp [Ckernel]
      positivity
    have himsq : ξ.im ^ 2 ≤ Ht ^ 2 := by
      have himabs : |ξ.im| ≤ Ht := hSheight ξ hξ
      have hHnonneg : 0 ≤ Ht := le_of_lt (Real.rpow_pos_of_pos hTpos _)
      have habssq : |ξ.im| ^ 2 ≤ Ht ^ 2 :=
        (sq_le_sq₀ (abs_nonneg ξ.im) hHnonneg).2 himabs
      simpa only [sq_abs] using habssq
    have hExpCoeff : Real.exp (ξ.im ^ 2) ≤ Real.exp (Ht ^ 2) :=
      Real.exp_le_exp.mpr himsq
    have hPolyZ : (1 + |(zLine t.2).im|) ^ (-Adec) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · nlinarith [abs_nonneg (zLine t.2).im]
      · linarith [hAdecPos]
    have hGauss := zeroFreeAux_gaussian_shift_bound ξ.im t.2
    have hPolyT : (1 + |t.2|) ^ (-Adec) ≤ 1 := by
      simpa [zLine] using hPolyZ
    have hExpGauss : Real.exp (ξ.im ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) ≤
        Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) :=
      mul_le_mul_of_nonneg_right hExpCoeff (Real.exp_pos _).le
    have hPolyZnn : 0 ≤ (1 + |t.2|) ^ (-Adec) := Real.rpow_nonneg (by positivity) _
    have hPolyWnn : 0 ≤ (1 + |t.1|) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hTailGrouped : Real.exp (-((ξ.im + t.2) ^ 2)) *
        ((1 + |t.2|) ^ (-Adec) * (1 + |t.1|) ^ (-3 : ℝ)) ≤
        (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) *
          (1 + |t.1|) ^ (-3 : ℝ) := by
      calc
        _ ≤ (Real.exp (ξ.im ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) *
            ((1 + |t.2|) ^ (-Adec) * (1 + |t.1|) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hGauss (mul_nonneg hPolyZnn hPolyWnn)
        _ ≤ (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) *
            ((1 + |t.2|) ^ (-Adec) * (1 + |t.1|) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hExpGauss (mul_nonneg hPolyZnn hPolyWnn)
        _ ≤ (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) *
            (1 + |t.1|) ^ (-3 : ℝ) := by
          have hG0 : 0 ≤ Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) := by positivity
          calc
            _ = ((Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) *
                (1 + |t.2|) ^ (-Adec)) * (1 + |t.1|) ^ (-3 : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPolyT hG0) hPolyWnn
            _ = _ := by ring
    have hTail : Real.exp (-((ξ.im + t.2) ^ 2)) *
        (1 + |t.2|) ^ (-Adec) * (1 + |t.1|) ^ (-3 : ℝ) ≤
        Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) *
          (1 + |t.1|) ^ (-3 : ℝ) := by
      simpa [mul_assoc] using hTailGrouped
    calc
      _ ≤ Ckernel * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + t.2) ^ 2)) * (1 + |t.2|) ^ (-Adec) *
            (1 + |t.1|) ^ (-3 : ℝ) := by
        simpa [Fξ, zeroFreeAux_rowKernelHeightFiber, zeroFreeAux_rowKernelAt, wLine, zLine, Ckernel] using hrow
      _ ≤ Ckernel * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε) *
          (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) *
            (1 + |t.1|) ^ (-3 : ℝ)) := by
        calc
          _ = (Ckernel * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε)) *
              (Real.exp (-((ξ.im + t.2) ^ 2)) *
                (1 + |t.2|) ^ (-Adec) * (1 + |t.1|) ^ (-3 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hTail (by positivity)
          _ = _ := by ring
      _ ≤ Bdom * ((1 + |t.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2)) := by
        have hpref0 : 0 ≤ Ckernel * T ^ (1 / 10 + ε) *
            (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) *
              (1 + |t.1|) ^ (-3 : ℝ)) := by
          dsimp [Ckernel]
          positivity
        calc
          _ = (Ckernel * T ^ (1 / 10 + ε) *
              (Real.exp (Ht ^ 2) * Real.exp (-(1 / 2 : ℝ) * t.2 ^ 2) *
                (1 + |t.1|) ^ (-3 : ℝ))) * Z ^ Estar ξ.re (3 / 1000) (4 / 10) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hZpow hpref0
          _ = _ := by dsimp [Bdom, Ht]; ring

  have hFiber : ∀ ξ ∈ Sξ, Integrable (Fξ ξ) (volume.prod volume) := by
    intro ξ hξ
    exact hMajorant.mono' (hFmeas ξ hξ)
      (Filter.Eventually.of_forall (hFbound ξ hξ))
  have hIntegralCont : ContinuousOn (fun ξ => ∫ t : ℝ × ℝ, Fξ ξ t) Sξ :=
    continuousOn_of_dominated hFmeas
      (fun ξ hξ => Filter.Eventually.of_forall (hFbound ξ hξ))
      hMajorant
      (Filter.Eventually.of_forall fun t =>
        (zeroFreeAux_rowKernel_continuous_xi (R := R) (sd := sd) (W := W) (η := η)
          (U := U) (HA := HA) (HC := HC) (ZD := ZD) hEuler u hu T hT hShell hGood
          Z (by linarith) (wLine t.1) (zLine t.2) (hwLine t.1) (hzLine t.2)).mono
          hSsubset)
  refine ⟨hFiber, ?_⟩
  have hPairEq : ∀ ξ ∈ Sξ,
      zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z ξ =
        (1 / (2 * Real.pi) : ℂ) ^ 2 * ∫ t : ℝ × ℝ, Fξ ξ t := by
    intro ξ hξ
    have hF : Integrable (fun t : ℝ × ℝ =>
        zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
          (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I)) (volume.prod volume) := by
      change Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume)
      exact hFiber ξ hξ
    change vertical (3 / 1000) (fun w => vertical (4 / 10)
        (fun z => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ w z)) =
      (1 / (2 * Real.pi) : ℂ) ^ 2 * ∫ t : ℝ × ℝ,
        zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ
          (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
          (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I)
    unfold vertical
    rw [integral_const_mul]
    have hIntEq :
        (∫ tw : ℝ, ∫ tz : ℝ,
          (fun z : ℂ => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ
            (((3 / 1000 : ℝ) : ℂ) + tw * Complex.I) z)
            (((4 / 10 : ℝ) : ℂ) + tz * Complex.I)) =
        ∫ t : ℝ × ℝ, zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ
          (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
          (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I) := by
      simpa only [Measure.volume_eq_prod ℝ ℝ] using
        (MeasureTheory.integral_integral
        (f := fun tw tz : ℝ =>
          (fun z : ℂ => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ
            (((3 / 1000 : ℝ) : ℂ) + tw * Complex.I) z)
            (((4 / 10 : ℝ) : ℂ) + tz * Complex.I)) hF)
    calc
      _ = (1 / (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ × ℝ, zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ
            (((3 / 1000 : ℝ) : ℂ) + t.1 * Complex.I)
            (((4 / 10 : ℝ) : ℂ) + t.2 * Complex.I)) := by
        exact congrArg (fun J : ℂ => (1 / (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi) : ℂ) * J)) hIntEq
      _ = _ := by ring
  have hScalar : ContinuousOn (fun ξ : ℂ =>
      (1 / (2 * Real.pi) : ℂ) ^ 2 * ∫ t : ℝ × ℝ, Fξ ξ t) Sξ :=
    continuousOn_const.mul hIntegralCont
  apply hScalar.congr
  intro ξ hξ
  exact hPairEq ξ hξ


end ZeroFree

end ArtinPrimitiveRoots.A2
