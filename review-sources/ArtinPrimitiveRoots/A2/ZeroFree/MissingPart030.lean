import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart029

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
theorem zeroFreeAux_rowKernel_continuous_wz (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ)
    (hξ : 998 / 1000 ≤ ξ.re) :
    Continuous (fun t : ℝ × ℝ => rowKernel R sd W η U HA HC u Z ξ
      ((3 / 1000 : ℂ) + t.1 * Complex.I) ((4 / 10 : ℂ) + t.2 * Complex.I)) := by
  let wLine : ℝ → ℂ := fun t => (3 / 1000 : ℂ) + t * Complex.I
  let zLine : ℝ → ℂ := fun t => (4 / 10 : ℂ) + t * Complex.I
  have hwLine : Continuous wLine := by fun_prop
  have hzLine : Continuous zLine := by fun_prop
  have hWeight := (po_weights_exist (R := R) (sd := sd)).2 W
  have hM : DifferentiableOn ℂ (weightM R sd W) {z | 0 < z.re} := hWeight.1
  have hW : Differentiable ℂ (weightW1hat W) := hWeight.2.1
  have hMLine : Continuous (fun t : ℝ => weightM R sd W (zLine t)) := by
    apply hM.continuousOn.comp_continuous hzLine
    intro t
    simp [zLine]
  have hMpair : Continuous (fun t : ℝ × ℝ => weightM R sd W (zLine t.2)) :=
    hMLine.comp continuous_snd
  have hWLine : Continuous (fun t : ℝ => weightW1hat W (wLine t)) :=
    hW.continuous.comp hwLine
  have hWpair : Continuous (fun t : ℝ × ℝ => weightW1hat W (wLine t.1)) :=
    hWLine.comp continuous_fst
  have hbaseX : ((Z ^ a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hZ a).ne'
  have hbaseZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hbaseY : ((Z ^ b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hZ b).ne'
  have hXexp : Continuous (fun t : ℝ × ℝ => (1 / 2 : ℂ) - zLine t.2) := by fun_prop
  have hZexp : Continuous (fun t : ℝ × ℝ => ξ + zLine t.2 - 1) := by fun_prop
  have hYexp : Continuous (fun t : ℝ × ℝ => wLine t.1 - 1) := by fun_prop
  have hXpow : Continuous (fun t : ℝ × ℝ => ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - zLine t.2)) :=
    hXexp.const_cpow (Or.inl hbaseX)
  have hZpow : Continuous (fun t : ℝ × ℝ => (Z : ℂ) ^ (ξ + zLine t.2 - 1)) :=
    hZexp.const_cpow (Or.inl hbaseZ)
  have hYpow : Continuous (fun t : ℝ × ℝ => ((Z ^ b : ℝ) : ℂ) ^ (wLine t.1 - 1)) :=
    hYexp.const_cpow (Or.inl hbaseY)
  have hExpLine : Continuous (fun t : ℝ × ℝ =>
      Complex.exp ((ξ + zLine t.2 - 1) ^ 2)) := by fun_prop
  have hMellin : Continuous (fun t : ℝ × ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ (wLine t.1) (zLine t.2)) := by
    unfold mellinWeight
    exact (((((hXpow.mul hZpow).mul hYpow).mul hExpLine).mul hMpair).mul hWpair)
  have hK : IsOfFinOrder (U.kummer u) := zeroFreeAux_kummer_finiteOrder (η := η) (U := U) u hEuler.1
  have hKne : U.kummer u ≠ 1 := by
    intro h
    exact hu ((U.kummer_principal_iff u).mp h)
  let LK : HeckeLContinuation (U.kummer u) :=
    (HA.2.2.1 (U.kummer u) hK hKne).choose
  have hLK : LK.value = HA.L (U.kummer u) :=
    (HA.2.2.1 (U.kummer u) hK hKne).choose_spec
  have hDiffK : Differentiable ℂ (HA.L (U.kummer u)) := by
    rw [← hLK]
    exact LK.differentiable
  have hDiffKS : Differentiable ℂ (HA.LS S (U.kummer u)) := by
    unfold HeckeAnalysis.LS
    exact hDiffK.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (U.kummer u))
  have hKLine : Continuous (fun t : ℝ => HA.LS S (U.kummer u) (wLine t)) :=
    hDiffKS.continuous.comp hwLine
  have hDiff1 : DifferentiableOn ℂ (HA.LS S 1) {s | s ≠ 1} := by
    have hL1 : DifferentiableOn ℂ (HA.L 1) {s | s ≠ 1} := HA.2.2.2.1
    unfold HeckeAnalysis.LS
    exact hL1.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (1 : HeckeChar F)).differentiableOn
  have hSLine : Continuous (fun t : ℝ => 6 * zLine t) := by fun_prop
  have hSNe : ∀ t : ℝ, 6 * zLine t ≠ 1 := by
    intro t ht
    have hre : (6 * zLine t).re = 12 / 5 := by simp [zLine]; norm_num
    have := congrArg Complex.re ht
    rw [hre] at this
    norm_num at this
  have hL1Line : Continuous (fun t : ℝ => HA.LS S 1 (6 * zLine t)) :=
    hDiff1.continuousOn.comp_continuous hSLine hSNe
  have hL1Pair : Continuous (fun t : ℝ × ℝ => HA.LS S 1 (6 * zLine t.2)) :=
    hL1Line.comp continuous_snd
  have hHproduct := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  have hHdiff : DifferentiableOn ℂ (HC.H u) {p | eulerNeighborhood p} := hHproduct.2.1 u
  let pLine : ℝ × ℝ → Triple := fun t => ![ξ, wLine t.1, zLine t.2]
  have hpLine : Continuous pLine := by fun_prop
  have hELine : ∀ t : ℝ × ℝ, eulerNeighborhood (pLine t) := by
    intro t
    left
    constructor
    · dsimp [pLine]
      simp
      linarith
    · constructor <;> dsimp [pLine, wLine, zLine] <;> simp <;> norm_num
  have hHLine : Continuous (fun t : ℝ × ℝ => HC.H u (pLine t)) :=
    hHdiff.continuousOn.comp_continuous hpLine hELine
  have hKPair : Continuous (fun t : ℝ × ℝ =>
      HA.LS S (U.kummer u) (wLine t.1)) := hKLine.comp continuous_fst
  have hqBase : (U.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (U.q_pos u).ne'
  have hqExp : Continuous (fun t : ℝ × ℝ => -(zLine t.2)) := by fun_prop
  have hqLine : Continuous (fun t : ℝ × ℝ => (U.q u : ℂ) ^ (-(zLine t.2))) :=
    hqExp.const_cpow (Or.inl hqBase)
  unfold rowKernel
  simp only [div_eq_mul_inv]
  exact (((((hMellin.mul hqLine).mul hL1Pair).mul hKPair).mul hHLine).mul
    continuous_const)

theorem zeroFreeAux_rowKernel_continuous_xi (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : ZD.U0 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (hGood : u ∉ ZD.E T)
    (Z : ℝ) (hZ : 0 < Z) (w z : ℂ)
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10) :
    ContinuousOn (fun ξ => rowKernel R sd W η U HA HC u Z ξ w z)
      {ξ : ℂ | 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
        |ξ.im| ≤ 2 * T ^ ZD.ρ} := by
  let Ξ : Set ℂ := {ξ : ℂ | 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
    |ξ.im| ≤ 2 * T ^ ZD.ρ}
  have hrow : rowTwist η U u ≠ 1 := by
    intro heq
    exact hGood (ZD.covers T hT u hShell (Or.inl heq))
  have hrowEq : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have hrowFin : IsOfFinOrder (rowTwist η U u) := by
    rw [hrowEq]
    exact U.omega_finiteOrder u
  let Lr : HeckeLContinuation (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose
  have hLr : Lr.value = HA.L (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose_spec
  have hDiffLr : Differentiable ℂ (HA.L (rowTwist η U u)) := by
    rw [← hLr]
    exact Lr.differentiable
  have hDiffLSr : Differentiable ℂ (HA.LS S (rowTwist η U u)) := by
    unfold HeckeAnalysis.LS
    exact hDiffLr.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (rowTwist η U u))
  have hLSCont : ContinuousOn (fun ξ => HA.LS S (rowTwist η U u) ξ) Ξ :=
    hDiffLSr.continuous.continuousOn
  obtain ⟨Crec, hCrec, hrec⟩ := ZD.reciprocal 1 (by norm_num)
  have hLSNe : ∀ ξ ∈ Ξ, HA.LS S (rowTwist η U u) ξ ≠ 0 := by
    intro ξ hξ
    exact (hrec T hT u hShell hGood ξ hξ.1 hξ.2.2).1
  have hLSInv : ContinuousOn (fun ξ => (HA.LS S (rowTwist η U u) ξ)⁻¹) Ξ :=
    hLSCont.inv₀ hLSNe
  have hHP := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  have hHdiff : DifferentiableOn ℂ (HC.H u) {p | eulerNeighborhood p} := hHP.2.1 u
  let pLine : ℂ → Triple := fun ξ => ![ξ, w, z]
  have hpLine : ContinuousOn pLine Ξ := by fun_prop
  have hELine : ∀ ξ ∈ Ξ, eulerNeighborhood (pLine ξ) := by
    intro ξ hξ
    left
    refine ⟨?_, ?_, ?_⟩
    · dsimp [pLine]
      simp
      linarith [hξ.1]
    · dsimp [pLine]
      simp [hw]
    · dsimp [pLine]
      simp [hz]
  have hHLine : ContinuousOn (fun ξ => HC.H u ![ξ, w, z]) Ξ := by
    have hTmp : ContinuousOn (fun ξ => HC.H u (pLine ξ)) Ξ :=
      hHdiff.continuousOn.comp hpLine hELine
    convert hTmp using 1
  have hbaseZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hExpo : ContinuousOn (fun ξ => ξ + z - 1) Ξ := by fun_prop
  have hCpow : ContinuousOn (fun ξ => (Z : ℂ) ^ (ξ + z - 1)) Ξ :=
    hExpo.const_cpow (Or.inl hbaseZ)
  have hExp : ContinuousOn (fun ξ => Complex.exp ((ξ + z - 1) ^ 2)) Ξ := by fun_prop
  have hMellin : ContinuousOn (fun ξ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) Ξ := by
    unfold mellinWeight
    exact ((((continuousOn_const.mul hCpow).mul continuousOn_const).mul hExp).mul
      continuousOn_const).mul continuousOn_const
  have hNum : ContinuousOn (fun ξ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
        (U.q u : ℂ) ^ (-z) * HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w *
          HC.H u ![ξ, w, z] * (HA.LS S (rowTwist η U u) ξ)⁻¹) Ξ := by
    fun_prop
  unfold rowKernel
  simp only [div_eq_mul_inv]
  exact hNum

theorem zeroFreeAux_rowKernel_differentiable_xi (hEuler : EulerHypotheses R η)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : ZD.U0 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (hGood : u ∉ ZD.E T)
    (Z : ℝ) (hZ : 0 < Z) (w z : ℂ)
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10)
    (ξ : ℂ) (hξ : 998 / 1000 ≤ ξ.re ∧ ξ.re ≤ 1 + δ1 ∧
      |ξ.im| ≤ 2 * T ^ ZD.ρ) :
    DifferentiableAt ℂ (fun ξ => rowKernel R sd W η U HA HC u Z ξ w z) ξ := by
  have hrow : rowTwist η U u ≠ 1 := by
    intro heq
    exact hGood (ZD.covers T hT u hShell (Or.inl heq))
  have hrowEq : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have hrowFin : IsOfFinOrder (rowTwist η U u) := by
    rw [hrowEq]
    exact U.omega_finiteOrder u
  let Lr : HeckeLContinuation (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose
  have hLr : Lr.value = HA.L (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose_spec
  have hDiffLr : Differentiable ℂ (HA.L (rowTwist η U u)) := by
    rw [← hLr]
    exact Lr.differentiable
  have hDiffLSr : Differentiable ℂ (HA.LS S (rowTwist η U u)) := by
    unfold HeckeAnalysis.LS
    exact hDiffLr.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (rowTwist η U u))
  obtain ⟨Crec, hCrec, hrec⟩ := ZD.reciprocal 1 (by norm_num)
  have hden : HA.LS S (rowTwist η U u) ξ ≠ 0 :=
    (hrec T hT u hShell hGood ξ hξ.1 hξ.2.2).1
  have hInv : DifferentiableAt ℂ
      (fun ξ => (HA.LS S (rowTwist η U u) ξ)⁻¹) ξ :=
    hDiffLSr.differentiableAt.inv hden
  have hHprod := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  have hHdiff : DifferentiableOn ℂ (HC.H u) {p | eulerNeighborhood p} := hHprod.2.1 u
  have hcoord0 : Continuous fun p : Triple => (p 0).re := by fun_prop
  have hcoord1 : Continuous fun p : Triple => (p 1).re := by fun_prop
  have hcoord2 : Continuous fun p : Triple => (p 2).re := by fun_prop
  have hO0 : IsOpen {p : Triple | 998 / 1000 - 1 / 100000 < (p 0).re} :=
    isOpen_lt continuous_const hcoord0
  have hO1 : IsOpen {p : Triple | 3 / 1000 - 1 / 100000 < (p 1).re} :=
    isOpen_lt continuous_const hcoord1
  have hO2 : IsOpen {p : Triple | 4 / 10 - 1 / 100000 < (p 2).re} :=
    isOpen_lt continuous_const hcoord2
  have hO3 : IsOpen {p : Triple | 95 / 100 - 1 / 100000 < (p 1).re} :=
    isOpen_lt continuous_const hcoord1
  have hO4 : IsOpen {p : Triple | 16 / 100 - 1 / 100000 < (p 2).re} :=
    isOpen_lt continuous_const hcoord2
  have hEopen : IsOpen {p : Triple | eulerNeighborhood p} := by
    change IsOpen
      ({p : Triple | 998 / 1000 - 1 / 100000 < (p 0).re ∧
        3 / 1000 - 1 / 100000 < (p 1).re ∧ 4 / 10 - 1 / 100000 < (p 2).re} ∪
       {p : Triple | 998 / 1000 - 1 / 100000 < (p 0).re ∧
        95 / 100 - 1 / 100000 < (p 1).re ∧ 16 / 100 - 1 / 100000 < (p 2).re})
    exact (hO0.inter (hO1.inter hO2)).union (hO0.inter (hO3.inter hO4))
  have hE : eulerNeighborhood ![ξ, w, z] := by
    have hξ' : 998 / 1000 - 1 / 100000 < ξ.re := by
      have hlt : ((998 / 1000 : ℝ) - 1 / 100000) < (998 / 1000 : ℝ) := by norm_num
      exact hlt.trans_le hξ.1
    have hw' : 3 / 1000 - 1 / 100000 < w.re := by rw [hw]; norm_num
    have hz' : 4 / 10 - 1 / 100000 < z.re := by rw [hz]; norm_num
    left
    exact ⟨by simpa using hξ', by simpa using hw', by simpa using hz'⟩
  have hHAt : DifferentiableAt ℂ (HC.H u) ![ξ, w, z] :=
    hHdiff.differentiableAt (hEopen.mem_nhds hE)
  have hPLine : DifferentiableAt ℂ (fun ξ : ℂ => ![ξ, w, z]) ξ := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hHline : DifferentiableAt ℂ (fun ξ => HC.H u ![ξ, w, z]) ξ := by
    have hcomp : DifferentiableAt ℂ ((HC.H u) ∘ fun ξ : ℂ => ![ξ, w, z]) ξ :=
      (hHAt.hasFDerivAt.comp ξ hPLine.hasFDerivAt).differentiableAt
    simpa only [Function.comp_def] using hcomp
  have hbaseZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hExpo : DifferentiableAt ℂ (fun ξ : ℂ => ξ + z - 1) ξ := by fun_prop
  have hCpow : DifferentiableAt ℂ (fun ξ : ℂ => (Z : ℂ) ^ (ξ + z - 1)) ξ :=
    hExpo.const_cpow (Or.inl hbaseZ)
  have hExp : DifferentiableAt ℂ
      (fun ξ : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) ξ := by fun_prop
  have hMellin : DifferentiableAt ℂ
      (fun ξ : ℂ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) ξ := by
    unfold mellinWeight
    exact (((((differentiableAt_const _).mul hCpow).mul
      (differentiableAt_const _)).mul hExp).mul
      (differentiableAt_const _)).mul (differentiableAt_const _)
  have hqPow : DifferentiableAt ℂ (fun ξ : ℂ => (U.q u : ℂ) ^ (-z)) ξ :=
    differentiableAt_const _
  have hLS1 : DifferentiableAt ℂ (fun ξ : ℂ => HA.LS S 1 (6 * z)) ξ :=
    differentiableAt_const _
  have hKummer : DifferentiableAt ℂ
      (fun ξ : ℂ => HA.LS S (U.kummer u) w) ξ := differentiableAt_const _
  have hnum : DifferentiableAt ℂ (fun ξ : ℂ =>
      (((mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z)) *
        HA.LS S 1 (6 * z)) * HA.LS S (U.kummer u) w) * HC.H u ![ξ, w, z]) ξ :=
    (((hMellin.mul hqPow).mul hLS1).mul hKummer).mul hHline
  unfold rowKernel
  simp only [div_eq_mul_inv]
  exact hnum.mul hInv


end ZeroFree

end ArtinPrimitiveRoots.A2
