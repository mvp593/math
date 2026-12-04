import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart013
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart015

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

theorem zeroFreeAux_rows_principal_absorb_poly (t AF A : ℝ)
    (hAF : 0 ≤ AF) :
    (1 + |t|) ^ (-(AF + A)) * (2 + |t|) ^ AF ≤
      2 ^ AF * (1 + |t|) ^ (-A) := by
  have hx : 1 ≤ 1 + |t| := by nlinarith [abs_nonneg t]
  have hxpos : 0 < 1 + |t| := by positivity
  have hbase : 2 + |t| ≤ 2 * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hpow : (2 + |t|) ^ AF ≤ (2 * (1 + |t|)) ^ AF :=
    Real.rpow_le_rpow (by positivity) hbase hAF
  have hmul : (2 * (1 + |t|)) ^ AF = 2 ^ AF * (1 + |t|) ^ AF := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
  calc
    _ ≤ (1 + |t|) ^ (-(AF + A)) * (2 * (1 + |t|)) ^ AF :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)
    _ = 2 ^ AF * (1 + |t|) ^ (-A) := by
      rw [hmul]
      calc
        _ = 2 ^ AF *
            ((1 + |t|) ^ (-(AF + A)) * (1 + |t|) ^ AF) := by ring
        _ = 2 ^ AF * (1 + |t|) ^ (-A) := by
          rw [← Real.rpow_add hxpos]
          congr 1
          congr 1
          ring
    _ = _ := rfl

theorem zeroFreeAux_rows_principalRw_exponent_bound :
    Estar (1 + δ1) (95 / 100) (1 / 6 + δ1) ≤ 7 / 15 - 5 / 10000 := by
  norm_num [Estar, a, b, h0, δ1]

theorem zeroFreeAux_rows_principalRz_exponent_bound :
    Estar (1 + δ1) 1 (16 / 100) ≤ 7 / 15 - 5 / 10000 := by
  norm_num [Estar, a, b, h0, δ1]

theorem zeroFreeAux_rows_principal_initial_rowContribution_eq (hEuler : EulerHypotheses R η)
    (Z : ℝ) :
    rowContribution R sd W η U {U.one} Z =
      tripleVertical 4 4 2 (fun ξ w z => rowKernel R sd W η U HA HC U.one Z ξ w z) := by
  have h := zeroFreeAux_rows_initial_rowContribution_eq R sd W η U HA HC hEuler Z {U.one}
  simpa using h

theorem zeroFreeAux_rows_principal_kernel_control (hEuler : EulerHypotheses R η) :
    ∃ AF Aconv C0 Cconv : ℝ, 0 ≤ AF ∧ 1 < Aconv ∧ 0 < C0 ∧ 0 < Cconv ∧
      (∀ T : ℝ, ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) *
        (1 + |v|) ^ (-Aconv) ≤ Cconv * (1 + |T|) ^ (-2 : ℝ)) ∧
      ∀ Z : ℝ, 2 ≤ Z → ∀ ξ w z : ℂ,
        1 + δ1 ≤ ξ.re → ξ.re ≤ 4 → w.re = 95 / 100 →
        z.re = 1 / 6 + δ1 →
        ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
          C0 * Z ^ Estar ξ.re w.re z.re *
            Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
  obtain ⟨Aconv, Cconv, hAconv, hCconv, hconv⟩ :=
    zf_height_convolution (2 : ℝ) (by norm_num)
  obtain ⟨AF, CG, hAF, hCG, hGrowth⟩ :=
    zeroFreeAux_rows_principalLS_growth_off_one (HA := HA) (S := S)
  let Aheight : ℝ := Aconv + AF + 2
  obtain ⟨Cht, hCht, hheight⟩ := zf_height_decay R sd W
    (1 + δ1) 4 (95 / 100) (95 / 100) (1 / 6 + δ1) (1 / 6 + δ1) Aheight
    (by norm_num [δ1]) (by norm_num) (by norm_num [δ1]) (by norm_num [δ1])
    (by dsimp [Aheight]; linarith [hAconv, hAF])
  obtain ⟨CH, hCH, hHbound⟩ := (po_H_product R η U HC hEuler).2.2.2
    (1 : ℝ) (by norm_num)
  obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
  let Cinv : ℝ := (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re * 2 ^ S.Sf.card
  have hCinv : 0 ≤ Cinv := by
    have hζ := zeroFreeAux_rows_small_dedekindZeta_real_nonneg (F := F) (1 + δ1)
      (by norm_num [δ1])
    have hζ' : 0 ≤ (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using hζ
    dsimp [Cinv]
    exact mul_nonneg hζ' (by positivity)
  let Cz : ℝ := CG * 6 ^ AF / (6 * δ1)
  let Cw : ℝ := CG / (1 / 20 : ℝ)
  have hCz : 0 < Cz := by
    dsimp [Cz]
    have hδ : 0 < δ1 := by norm_num [δ1]
    exact div_pos (mul_pos hCG
      (Real.rpow_pos_of_pos (by norm_num : 0 < (6 : ℝ)) AF)) (mul_pos (by norm_num) hδ)
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  let Cbase : ℝ := Cht * Cz * Cw * CH * Cinv * 2 ^ (2 * AF)
  let C0 : ℝ := Cbase + 1
  have hCbase : 0 ≤ Cbase := by dsimp [Cbase]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; linarith
  have hAheight : Aheight = AF + (Aconv + 2) := by dsimp [Aheight]; ring
  refine ⟨AF, Aconv, C0, Cconv, hAF, hAconv, hC0, hCconv, hconv, ?_⟩
  intro Z hZ ξ w z hξlo hξhi hwre hzre
  have hZpos : 0 < Z := by linarith
  have hLSz : ‖HA.LS S 1 (6 * z)‖ ≤ Cz * (2 + |z.im|) ^ AF := by
    have h := hGrowth (6 * z) (by rw [show (6 * z).re = 6 * z.re by simp, hzre]; norm_num [δ1])
      (by rw [show (6 * z).re = 6 * z.re by simp, hzre]; norm_num [δ1])
      (by rw [show (6 * z).re = 6 * z.re by simp, hzre]; norm_num [δ1])
    have him : |(6 * z).im| = 6 * |z.im| := by simp [abs_mul]
    rw [him, show (6 * z).re = 6 * z.re by simp, hzre] at h
    have hgap : |6 * (1 / 6 + δ1) - 1| = 6 * δ1 := by norm_num [δ1]
    rw [hgap] at h
    have hbase : 2 + 6 * |z.im| ≤ 6 * (2 + |z.im|) := by nlinarith [abs_nonneg z.im]
    have hpow : (2 + 6 * |z.im|) ^ AF ≤
        (6 : ℝ) ^ AF * (2 + |z.im|) ^ AF := by
      calc
        _ ≤ (6 * (2 + |z.im|)) ^ AF :=
          Real.rpow_le_rpow (by positivity) hbase hAF
        _ = (6 : ℝ) ^ AF * (2 + |z.im|) ^ AF := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ ≤ CG * (2 + 6 * |z.im|) ^ AF / (6 * δ1) := by
        simpa [Cz] using h
      _ ≤ CG * ((6 : ℝ) ^ AF * (2 + |z.im|) ^ AF) / (6 * δ1) := by
        apply div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hCG.le)
          (by nlinarith [show 0 < δ1 by norm_num [δ1]])
      _ = Cz * (2 + |z.im|) ^ AF := by dsimp [Cz]; ring
  have hLSw : ‖HA.LS S 1 w‖ ≤ Cw * (2 + |w.im|) ^ AF := by
    have h := hGrowth w (by rw [hwre] <;> norm_num) (by rw [hwre] <;> norm_num)
      (by rw [hwre] <;> norm_num)
    rw [hwre] at h
    rw [show |(95 / 100 : ℝ) - 1| = (1 / 20 : ℝ) by norm_num] at h
    calc
      _ ≤ CG * (2 + |w.im|) ^ AF / (1 / 20 : ℝ) := h
      _ = Cw * (2 + |w.im|) ^ AF := by dsimp [Cw]; ring
  have hH : ‖HC.H U.one ![ξ, w, z]‖ ≤ CH := by
    have hregion : eulerNeighborhood ![ξ, w, z] := by
      right
      change (998 / 1000 - 1 / 100000 < ξ.re ∧
        95 / 100 - 1 / 100000 < w.re ∧ 16 / 100 - 1 / 100000 < z.re)
      refine ⟨?_, ?_, ?_⟩
      · have hδ : 0 < δ1 := by norm_num [δ1]
        linarith [hξlo]
      · rw [hwre]
        norm_num
      · rw [hzre]
        norm_num [δ1]
    have h := hHbound U.one ![ξ, w, z] hregion
    simpa [U.q_one] using h
  have hInv : ‖(HA.LS S η ξ)⁻¹‖ ≤ Cinv := by
    have hξone : 1 < ξ.re := by
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith [hξlo]
    obtain ⟨_, hrecip⟩ := zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hξone
    have hζmono : (NumberField.dedekindZeta F ξ.re).re ≤
        (NumberField.dedekindZeta F ((1 + δ1 : ℝ) : ℂ)).re :=
      zeroFreeAux_rows_small_dedekindZeta_real_antitone (F := F) (by norm_num [δ1]) hξlo
    have hζmono' : (NumberField.dedekindZeta F ξ.re).re ≤
        (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using hζmono
    dsimp [Cinv]
    exact hrecip.trans (mul_le_mul_of_nonneg_right hζmono' (by positivity))
  have hM := hheight ξ w z hξlo hξhi (by rw [hwre] <;> norm_num)
    (by rw [hwre] <;> norm_num) (by rw [hzre] <;> norm_num) (by rw [hzre] <;> norm_num)
  have hPoint := zeroFreeAux_rows_principal_kernel_bound_of_height_bounds R sd W η U HA HC
    Z hZpos ξ w z AF Aheight Aheight Cht Cz Cw CH Cinv
    hCht.le hCz.le hCw.le hCH.le hCinv hM hLSz hLSw hH hInv
  have hpolyZ := zeroFreeAux_rows_principal_absorb_poly z.im AF (Aconv + 2) hAF
  have hpolyW := zeroFreeAux_rows_principal_absorb_poly w.im AF (Aconv + 2) hAF
  have hbaseZ : 1 ≤ 1 + |z.im| := by nlinarith [abs_nonneg z.im]
  have hbaseW : 1 ≤ 1 + |w.im| := by nlinarith [abs_nonneg w.im]
  have hweakZ : (1 + |z.im|) ^ (-(Aconv + 2)) ≤ (1 + |z.im|) ^ (-Aconv) :=
    Real.rpow_le_rpow_of_exponent_le hbaseZ (by linarith [hAconv])
  have hweakW : (1 + |w.im|) ^ (-(Aconv + 2)) ≤ (1 + |w.im|) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbaseW (by linarith [hAconv])
  have hpolyZ' : (1 + |z.im|) ^ (-Aheight) * (2 + |z.im|) ^ AF ≤
      2 ^ AF * (1 + |z.im|) ^ (-Aconv) := by
    rw [hAheight]
    calc
      _ ≤ 2 ^ AF * (1 + |z.im|) ^ (-(Aconv + 2)) := hpolyZ
      _ ≤ 2 ^ AF * (1 + |z.im|) ^ (-Aconv) := by
        exact mul_le_mul_of_nonneg_left hweakZ (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _)
  have hpolyW' : (1 + |w.im|) ^ (-Aheight) * (2 + |w.im|) ^ AF ≤
      2 ^ AF * (1 + |w.im|) ^ (-2 : ℝ) := by
    rw [hAheight]
    calc
      _ ≤ 2 ^ AF * (1 + |w.im|) ^ (-(Aconv + 2)) := hpolyW
      _ ≤ 2 ^ AF * (1 + |w.im|) ^ (-2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hweakW (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _)
  let B0 : ℝ := Z ^ Estar ξ.re w.re z.re * Cht * Cz * Cw * CH * Cinv *
    Real.exp (-((ξ.im + z.im) ^ 2))
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have hpolyBoth :
      (1 + |z.im|) ^ (-Aheight) * (1 + |w.im|) ^ (-Aheight) *
        (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF ≤
      (2 ^ AF * (1 + |z.im|) ^ (-Aconv)) *
        (2 ^ AF * (1 + |w.im|) ^ (-2 : ℝ)) := by
    calc
      _ = ((1 + |z.im|) ^ (-Aheight) * (2 + |z.im|) ^ AF) *
          ((1 + |w.im|) ^ (-Aheight) * (2 + |w.im|) ^ AF) := by ring
      _ ≤ _ := mul_le_mul hpolyZ' hpolyW'
        (by positivity) (by positivity)
  have hscaled :
      ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
        B0 * ((1 + |z.im|) ^ (-Aheight) * (1 + |w.im|) ^ (-Aheight) *
          (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF) := by
    calc
      _ ≤ Z ^ Estar ξ.re w.re z.re * Cht * Cz * Cw * CH * Cinv *
          Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-Aheight) * (1 + |w.im|) ^ (-Aheight) *
            (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF := hPoint
      _ = _ := by dsimp [B0]; ring
  have htargetNonneg : 0 ≤
      Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by positivity
  have hCbasele : Cbase ≤ C0 := by dsimp [C0]; linarith
  calc
    ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
        B0 * ((1 + |z.im|) ^ (-Aheight) * (1 + |w.im|) ^ (-Aheight) *
          (2 + |z.im|) ^ AF * (2 + |w.im|) ^ AF) := hscaled
    _ ≤ B0 * ((2 ^ AF * (1 + |z.im|) ^ (-Aconv)) *
        (2 ^ AF * (1 + |w.im|) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpolyBoth hB0
    _ = Cbase * (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by
          have htwo : (2 : ℝ) ^ AF * (2 : ℝ) ^ AF = (2 : ℝ) ^ (2 * AF) := by
            rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
            congr 1
            ring
          calc
            _ = Cht * Cz * Cw * CH * Cinv *
                (2 ^ AF * 2 ^ AF) *
                (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
                  (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by
                    dsimp [B0]
                    ring
            _ = Cht * Cz * Cw * CH * Cinv * (2 : ℝ) ^ (2 * AF) *
                (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
                  (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by
                    rw [htwo]
            _ = _ := by dsimp [Cbase] <;> ring
    _ ≤ C0 * (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCbasele htargetNonneg
    _ = _ := by ring


end ZeroFree

end ArtinPrimitiveRoots.A2
