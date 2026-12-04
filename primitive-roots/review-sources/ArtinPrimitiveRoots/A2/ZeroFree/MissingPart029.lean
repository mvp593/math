import ArtinPrimitiveRoots.A2.Poisson.MissingPart035
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart028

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
theorem zeroFreeAux_rowKernel_height_absorbed (u : U.U) (Z : ℝ) (ξ w z : ℂ)
    (hZ : 0 < Z) {CD CP CK CH B eK eH AF Adec : ℝ}
    (hCD : 0 ≤ CD) (hCP : 0 ≤ CP) (hCK : 0 ≤ CK) (hCH : 0 ≤ CH) (hB : 0 ≤ B)
    (hAF : 0 ≤ AF) (hGap : AF + 3 ≤ Adec)
    (hDecay : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
      CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (1 + |w.im|) ^ (-Adec))
    (hPrincipal : ‖HA.LS S 1 (6 * z)‖ ≤ CP)
    (hKummer : ‖HA.LS S (U.kummer u) w‖ ≤
      CK * (U.q u) ^ (1 / 2 + eK) * (2 + |w.im|) ^ AF)
    (hH : ‖HC.H u ![ξ, w, z]‖ ≤ CH * (U.q u) ^ eH)
    (hInv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B)
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10) :
    ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
      (CD * CP * CK * CH * B * 2 ^ AF) * Z ^ Estar ξ.re w.re z.re *
        (U.q u) ^ (1 / 10 + eK + eH) * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-3 : ℝ) := by
  have hAbsorb := zeroFreeAux_absorb_kummer_height AF Adec w.im hAF hGap
  have hqpow : (U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH =
      (U.q u) ^ (1 / 10 + eK + eH) := by
    calc
      _ = (U.q u) ^ ((-z.re) + (1 / 2 + eK) + eH) := by
        rw [← Real.rpow_add (U.q_pos u), ← Real.rpow_add (U.q_pos u)]
      _ = _ := by rw [hz]; congr 1 <;> ring_nf
  have hmajor := zeroFreeAux_rowKernel_height_majorant (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) u Z ξ w z hZ
    hCD hCP hCK hCH hDecay hPrincipal hKummer hH hInv
  have hcoef0 : 0 ≤ (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
      Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) := by positivity
  have hq0 : 0 ≤ (U.q u) ^ (-z.re) *
      (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (U.q_pos u).le _)
      (Real.rpow_nonneg (U.q_pos u).le _)) (Real.rpow_nonneg (U.q_pos u).le _)
  calc
    _ ≤ Z ^ Estar ξ.re w.re z.re *
        (CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
          (1 + |w.im|) ^ (-Adec)) *
        (U.q u) ^ (-z.re) * CP *
        (CK * (U.q u) ^ (1 / 2 + eK) * (2 + |w.im|) ^ AF) *
        (CH * (U.q u) ^ eH) * B := hmajor
    _ = (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        ((1 + |w.im|) ^ (-Adec) * (2 + |w.im|) ^ AF) *
        ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH) := by ring
    _ ≤ (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (2 ^ AF * (1 + |w.im|) ^ (-3 : ℝ)) *
        ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH) := by
      calc
        _ = (((CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
            Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec)) *
            ((1 + |w.im|) ^ (-Adec) * (2 + |w.im|) ^ AF)) *
            ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH) := by ring
        _ ≤ (((CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
            Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec)) *
            (2 ^ AF * (1 + |w.im|) ^ (-3 : ℝ))) *
            ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + eK) * (U.q u) ^ eH) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAbsorb hcoef0) hq0
        _ = _ := by ring
    _ = (CD * CP * CK * CH * B * 2 ^ AF) * Z ^ Estar ξ.re w.re z.re *
        (U.q u) ^ (1 / 10 + eK + eH) * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-3 : ℝ) := by
      rw [hqpow]
      ring

theorem zeroFreeAux_rowKernel_shell_height_bound (u : U.U) (Z T ε : ℝ)
    (ξ w z : ℂ) (hZ : 0 < Z) (hT : 0 < T) (hε : 0 < ε)
    (hqUpper : U.q u ≤ 2 * T)
    {CD CP CK CH B AF Adec : ℝ}
    (hCD : 0 ≤ CD) (hCP : 0 ≤ CP) (hCK : 0 ≤ CK) (hCH : 0 ≤ CH) (hB : 0 ≤ B)
    (hAF : 0 ≤ AF) (hGap : AF + 3 ≤ Adec)
    (hDecay : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
      CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (1 + |w.im|) ^ (-Adec))
    (hPrincipal : ‖HA.LS S 1 (6 * z)‖ ≤ CP)
    (hKummer : ‖HA.LS S (U.kummer u) w‖ ≤
      CK * (U.q u) ^ (1 / 2 + ε / 3) * (2 + |w.im|) ^ AF)
    (hH : ‖HC.H u ![ξ, w, z]‖ ≤ CH * (U.q u) ^ (ε / 3))
    (hInv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B * T ^ (ε / 3))
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10) :
    ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
      (CD * CP * CK * CH * B * 2 ^ AF * 2 ^ (1 / 10 + ε / 3 + ε / 3)) *
        Z ^ Estar ξ.re w.re z.re * T ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
            (1 + |w.im|) ^ (-3 : ℝ) := by
  let α : ℝ := 1 / 10 + ε / 3 + ε / 3
  let Cbase : ℝ := CD * CP * CK * CH * B * 2 ^ AF
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hqpower : (U.q u) ^ α ≤ (2 * T) ^ α :=
    Real.rpow_le_rpow (U.q_pos u).le hqUpper hα0
  have hQ : T ^ (ε / 3) * (U.q u) ^ α ≤
      2 ^ α * T ^ (1 / 10 + ε) := by
    calc
      _ ≤ T ^ (ε / 3) * (2 * T) ^ α :=
        mul_le_mul_of_nonneg_left hqpower (Real.rpow_nonneg hT.le _)
      _ = 2 ^ α * (T ^ (ε / 3) * T ^ α) := by
        rw [Real.mul_rpow (by norm_num) hT.le]
        ring
      _ = 2 ^ α * T ^ (ε / 3 + α) := by
        rw [← Real.rpow_add hT]
      _ = _ := by
        congr 1
        dsimp [α]
        ring
  have hmain := zeroFreeAux_rowKernel_height_absorbed (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) u Z ξ w z hZ
    hCD hCP hCK hCH (by positivity : 0 ≤ B * T ^ (ε / 3)) hAF hGap
    hDecay hPrincipal hKummer hH hInv hw hz
  have hpref0 : 0 ≤ Cbase * Z ^ Estar ξ.re w.re z.re := by
    dsimp [Cbase]
    positivity
  have hdecay0 : 0 ≤ Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-3 : ℝ) := by positivity
  calc
    _ ≤ (CD * CP * CK * CH * B * T ^ (ε / 3) * 2 ^ AF) *
        Z ^ Estar ξ.re w.re z.re * (U.q u) ^ α *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
            (1 + |w.im|) ^ (-3 : ℝ) := by
      simpa [Cbase, α, mul_assoc, mul_left_comm, mul_comm] using hmain
    _ ≤ (Cbase * Z ^ Estar ξ.re w.re z.re) *
        (2 ^ α * T ^ (1 / 10 + ε)) *
          (Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
            (1 + |w.im|) ^ (-3 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hQ hpref0
      calc
        _ = (Cbase * Z ^ Estar ξ.re w.re z.re) *
            (T ^ (ε / 3) * (U.q u) ^ α) *
              (Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
                (1 + |w.im|) ^ (-3 : ℝ)) := by dsimp [Cbase]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmul hdecay0
    _ = (CD * CP * CK * CH * B * 2 ^ AF * 2 ^ α) *
        Z ^ Estar ξ.re w.re z.re * T ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
            (1 + |w.im|) ^ (-3 : ℝ) := by dsimp [Cbase]; ring
    _ = _ := by dsimp [α]

theorem zeroFreeAux_rowKernel_good_constants (hEuler : EulerHypotheses R η)
    (ε A1 : ℝ) (hε : 0 < ε) (hA1 : 1 / ZD.ρ < A1) :
    ∃ AF Ac Adec Cconv CD CP CK CH : ℝ,
      0 < AF ∧ 1 < Ac ∧ AF + 3 ≤ Adec ∧ Ac ≤ Adec ∧
      0 < Cconv ∧ 0 < CD ∧ 0 < CP ∧ 0 < CK ∧ 0 < CH ∧
      (∀ t : ℝ, ∫ v : ℝ, Real.exp (-((t + v) ^ 2)) * (1 + |v|) ^ (-Ac) ≤
        Cconv * (1 + |t|) ^ (-(A1 + 2))) ∧
      (∀ ξ w z : ℂ, 998 / 1000 ≤ ξ.re → ξ.re ≤ 1 + δ1 →
        w.re = 3 / 1000 → z.re = 4 / 10 →
        ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
          CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
            (1 + |w.im|) ^ (-Adec)) ∧
      (∀ z : ℂ, z.re = 4 / 10 → ‖HA.LS S 1 (6 * z)‖ ≤ CP) ∧
      (∀ u, u ≠ U.one → ∀ w : ℂ, 3 / 1000 ≤ w.re → w.re ≤ 4 →
        ‖HA.LS S (U.kummer u) w‖ ≤ CK * (U.q u) ^ (1 / 2 + ε / 3) *
          (2 + |w.im|) ^ AF) ∧
      (∀ u p, eulerNeighborhood p →
        ‖HC.H u p‖ ≤ CH * (U.q u) ^ (ε / 3)) := by
  obtain ⟨AF, hAF, hconvK⟩ := zeroFreeAux_kummer_incomplete_convexity_bound (R := R) (S := S)
    (η := η) (U := U) (HA := HA) hEuler
  obtain ⟨CK, hCK, hK⟩ := hconvK (ε / 3) (by linarith)
  have hA1pos : 0 < A1 := by
    have hrho : 0 < 1 / ZD.ρ := one_div_pos.mpr ZD.ρ_pos
    linarith
  obtain ⟨Ac, Cconv, hAc, hCconv, hconv⟩ := zf_height_convolution (A1 + 2) (by linarith)
  let Adec : ℝ := max (AF + 3) Ac
  have hGap : AF + 3 ≤ Adec := le_max_left _ _
  have hAcAdec : Ac ≤ Adec := le_max_right _ _
  have hAdec : 0 < Adec := by
    have : 0 < AF + 3 := by linarith
    exact lt_of_lt_of_le this hGap
  obtain ⟨CD, hCD, hDecay⟩ := zf_height_decay (R := R) (sd := sd) (W := W)
    (998 / 1000) (1 + δ1) (3 / 1000) (3 / 1000) (4 / 10) (4 / 10) Adec
    (by norm_num [δ1]) (by norm_num) (by norm_num) (by norm_num) hAdec
  obtain ⟨CP, hCP, hPrincipal⟩ := zeroFreeAux_principal_incomplete_LS_bound (S := S) (HA := HA)
  have hHprod := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  obtain ⟨CH, hCH, hH⟩ := hHprod.2.2.2 (ε / 3) (by linarith)
  refine ⟨AF, Ac, Adec, Cconv, CD, CP, CK, CH,
    hAF, hAc, hGap, hAcAdec, hCconv, hCD, hCP, hCK, hCH, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact hconv t
  · intro ξ w z hξlo hξhi hw hz
    exact hDecay ξ w z hξlo hξhi (by rw [hw]) (by rw [hw]) (by rw [hz]) (by rw [hz])
  · intro z hz
    have hz6 : (6 * z).re = 12 / 5 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
      norm_num
    exact hPrincipal (6 * z) hz6
  · intro u hu w hwlo hwhi
    exact hK u hu w hwlo hwhi
  · exact hH


end ZeroFree

end ArtinPrimitiveRoots.A2
