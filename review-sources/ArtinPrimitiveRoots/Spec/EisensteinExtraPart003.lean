import ArtinPrimitiveRoots.Spec.EisensteinExtraPart002

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

def specIdentifyRadialProfile (τ : ℝ → ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (τ (Real.exp u) : ℂ) * Complex.exp (a * (u : ℂ))

theorem specIdentifyRadialProfile_log (τ : ℝ → ℝ) (a : ℂ) {h : ℝ} (hh : 0 < h) :
    specIdentifyRadialProfile τ a (Real.log h) = (τ h : ℂ) * (h : ℂ) ^ a := by
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [specIdentifyRadialProfile, Real.exp_log hh, Complex.cpow_def_of_ne_zero hne,
    Complex.ofReal_log hh.le]
  congr 1
  rw [mul_comm a (Complex.log (h : ℂ))]

theorem specEisAux_specIdentifyRadialProfile_contDiff (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (specIdentifyRadialProfile τ a) := by
  have hτ' : ContDiff ℝ ∞ (fun u : ℝ => τ (Real.exp u)) := hτ.comp Real.contDiff_exp
  have hreal : ContDiff ℝ ∞ (fun u : ℝ => (τ (Real.exp u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hτ'
  have harg : ContDiff ℝ ∞ (fun u : ℝ => a * (u : ℂ)) := by
    have h := (Complex.ofRealCLM.smulRight a).contDiff (n := ∞)
    convert h using 1 <;> ext u <;> simp [Complex.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
  have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp (a * (u : ℂ))) :=
    Complex.contDiff_exp.comp harg
  change ContDiff ℝ ∞ (fun u : ℝ => (τ (Real.exp u) : ℂ) * Complex.exp (a * (u : ℂ)))
  exact hreal.mul hexp

theorem specIdentify_posSet_open : IsOpen (posSet F) := by
  rw [posSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun w => by
    have hcont : Continuous (fun p : Coord F => (p w).2) :=
      continuous_snd.comp (continuous_apply w)
    exact isOpen_lt continuous_const hcont

theorem specEisAux_specIdentify_heightAction_smooth (b : SL(2,F)) :
    ContDiffOn ℝ ∞ (fun p : Coord F => normHeight F (b • ptX F p)) (posSet F) := by
  classical
  let denom (p : Coord F) (w : InfinitePlace F) : ℝ :=
    Complex.normSq (w.embedding (b 1 0) * (p w).1 + w.embedding (b 1 1)) +
      Complex.normSq (w.embedding (b 1 0)) * (p w).2 ^ 2
  let H (p : Coord F) : ℝ := ∏ w : InfinitePlace F, (p w).2 / denom p w
  have hbrow : b 1 0 ≠ 0 ∨ b 1 1 ≠ 0 := by
    by_contra h
    push_neg at h
    have hdet := b.property
    rw [Matrix.det_fin_two] at hdet
    rw [h.1, h.2] at hdet
    norm_num at hdet
  have hden (p : Coord F) (hp : p ∈ posSet F) (w : InfinitePlace F) : 0 < denom p w := by
    by_cases hc : b 1 0 = 0
    · have hd : b 1 1 ≠ 0 := by
        intro hd0
        exact hbrow.elim (fun h => h hc) (fun h => h hd0)
      have hwd : w.embedding (b 1 1) ≠ 0 := (map_ne_zero (w.embedding)).2 hd
      have hnorm : 0 < Complex.normSq (w.embedding (b 1 1)) := by
        rw [Complex.normSq_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hwd)
      simpa [denom, hc] using hnorm
    · have hwc : w.embedding (b 1 0) ≠ 0 := (map_ne_zero (w.embedding)).2 hc
      have hnorm : 0 < Complex.normSq (w.embedding (b 1 0)) := by
        rw [Complex.normSq_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hwc)
      have hy : 0 < (p w).2 ^ 2 := pow_pos (hp w) 2
      unfold denom
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos hnorm hy)
  have hHpos (p : Coord F) (hp : p ∈ posSet F) : 0 < H p := by
    apply Finset.prod_pos
    intro w hw
    exact div_pos (hp w) (hden p hp w)
  have hformula (p : Coord F) (hp : p ∈ posSet F) :
      normHeight F (b • ptX F p) = H p := by
    have hG := (G2_x_action (F := F)).1 b (fun w => (p w).1) (fun w => (p w).2) hp
    change normHeight F (b • ptX' F (fun w => (p w).1) (fun w => (p w).2)) = H p
    change normHeight F (b • ptX' F (fun w => (p w).1) (fun w => (p w).2)) = H p at hG
    exact hG
  have hdenomCont (w : InfinitePlace F) :
      ContDiff ℝ ∞ (fun p : Coord F => denom p w) := by
    let l : Coord F → ℂ := fun p =>
      w.embedding (b 1 0) * (p w).1 + w.embedding (b 1 1)
    have hleft : ContDiff ℝ ∞ l := by fun_prop
    have hleftRe : ContDiff ℝ ∞ (fun p => (l p).re) := Complex.reCLM.contDiff.comp hleft
    have hleftIm : ContDiff ℝ ∞ (fun p => (l p).im) := Complex.imCLM.contDiff.comp hleft
    have hleftSq : ContDiff ℝ ∞ (fun p : Coord F => Complex.normSq (l p)) := by
      have hsum : ContDiff ℝ ∞ (fun p : Coord F =>
          (l p).re * (l p).re + (l p).im * (l p).im) :=
        (hleftRe.mul hleftRe).add (hleftIm.mul hleftIm)
      simpa only [Complex.normSq_apply] using hsum
    have hrightSq : ContDiff ℝ ∞
        (fun p : Coord F => Complex.normSq (w.embedding (b 1 0)) * (p w).2 ^ 2) := by
      fun_prop
    change ContDiff ℝ ∞ (fun p => Complex.normSq (l p) +
      Complex.normSq (w.embedding (b 1 0)) * (p w).2 ^ 2)
    exact hleftSq.add hrightSq
  have hfracCont (w : InfinitePlace F) :
      ContDiffOn ℝ ∞ (fun p : Coord F => (p w).2 / denom p w) (posSet F) := by
    have hnum : ContDiff ℝ ∞ (fun p : Coord F => (p w).2) := by fun_prop
    exact hnum.contDiffOn.div (hdenomCont w).contDiffOn fun p hp => (hden p hp w).ne'
  have hHdiff : ContDiffOn ℝ ∞ H (posSet F) := by
    unfold H
    exact contDiffOn_prod (fun w _ => hfracCont w)
  unfold H at hHdiff
  exact hHdiff.congr fun p hp => hformula p hp

theorem specEisAux_specIdentify_seedTerm_smooth_action
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ σ' : SL(2,F)) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (s : ℂ) (q : CuspCosets F Γ σ) :
    IsSmoothX F (fun x => seedTerm F Γ σ τ s (σ' • x) q) := by
  classical
  let a : ℂ := 1 + 2 * s
  let γ : SL(2,𝓞 F) := (q.out : Γ)
  let b : SL(2,F) := σ⁻¹ * toSLF F γ * σ'
  let H : Coord F → ℝ := fun p => normHeight F (b • ptX F p)
  have hHdiff : ContDiffOn ℝ ∞ H (posSet F) := by
    simpa [H] using specEisAux_specIdentify_heightAction_smooth b
  have hHpos (p : Coord F) (hp : p ∈ posSet F) : 0 < H p := by
    unfold H normHeight
    apply Finset.prod_pos
    intro w hw
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos ((b • ptX F p) w)
  have hlogH : ContDiffOn ℝ ∞ (fun p => Real.log (H p)) (posSet F) :=
    hHdiff.log fun p hp => (hHpos p hp).ne'
  have hprofile : ContDiffOn ℝ ∞
    (fun p => specIdentifyRadialProfile τ a (Real.log (H p))) (posSet F) :=
    (specEisAux_specIdentifyRadialProfile_contDiff τ a hτ).comp_contDiffOn hlogH
  have hEq (p : Coord F) (hp : p ∈ posSet F) :
      seedTerm F Γ σ τ s (σ' • ptX F p) q =
        specIdentifyRadialProfile τ a (Real.log (H p)) := by
    have hact : σ⁻¹ • ((γ : SL(2,𝓞 F)) • (σ' • ptX F p)) = b • ptX F p := by
      change σ⁻¹ • ((toSLF F γ) • (σ' • ptX F p)) = _
      rw [← mul_smul, ← mul_smul]
    unfold seedTerm
    change (τ (normHeight F (σ⁻¹ •
      ((γ : SL(2,𝓞 F)) • (σ' • ptX F p))) : ℝ) : ℂ) *
        ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • (σ' • ptX F p))) : ℝ) : ℂ) ^ a = _
    rw [hact]
    change (τ (H p) : ℂ) * (H p : ℂ) ^ a = _
    exact (specIdentifyRadialProfile_log τ a (hHpos p hp)).symm
  unfold IsSmoothX
  change ContDiffOn ℝ ∞
    (fun p => seedTerm F Γ σ τ s (σ' • ptX F p) q) (posSet F)
  exact hprofile.congr fun p hp => hEq p hp

theorem specEisAux_specIdentify_seedHighCosets_finite
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ σ' : SL(2,F)) (τ : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hτ : IsCuspCutoff A τ) (s : ℂ) (y : X F) :
    ∃ Q : Set (CuspCosets F Γ σ), Q.Finite ∧
      ∃ U : Set (X F), IsOpen U ∧ y ∈ U ∧
        ∀ x ∈ U, ∀ q ∉ Q, seedTerm F Γ σ τ s (σ' • x) q = 0 := by
  classical
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, hex⟩
  obtain ⟨e, he, hesym⟩ := hex
  have hcoord : Continuous (coordsX F) := by
    have heq : coordsX F = fun z => (e.symm z).1 := by
      funext z
      exact (hesym z).symm
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  let p : Coord F := coordsX F y
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (y w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (y w)
  obtain ⟨ε, hε, hεball⟩ := (Metric.isOpen_iff.mp
    (specIdentify_posSet_open (F := F)) p hp)
  let r : ℝ := ε / 2
  let Kcoord : Set (Coord F) := Metric.closedBall p r
  have hKcoord : IsCompact Kcoord := isCompact_closedBall p r
  have hKcoordPos : Kcoord ⊆ posSet F := by
    intro p' hp'
    apply hεball
    have hclosed : dist p' p ≤ r := by simpa [Kcoord] using hp'
    have hrε : r < ε := by dsimp [r]; linarith
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hclosed hrε)
  let fPos : Kcoord → {p : Coord F // p ∈ posSet F} := fun p' =>
    ⟨p'.1, hKcoordPos p'.2⟩
  have hfPos : Continuous fPos :=
    Continuous.subtype_mk continuous_subtype_val (fun p' => hKcoordPos p'.2)
  have hmap : Continuous (fun p' : Kcoord => σ' • ptX F p'.1) := by
    obtain ⟨eAct, hAct, _⟩ := (G2_x_action (F := F)).2.2.2.1 (toInf F σ')
    have hActCont : Continuous (fun z : X F => σ' • z) := by
      have heq : (fun z : X F => σ' • z) = eAct := by
        funext z
        calc
          σ' • z = actAtPlaces F (toInf F σ') z := by rfl
          _ = eAct z := (hAct z).symm
      rw [heq]
      exact eAct.continuous
    exact hActCont.comp ((e.continuous.comp hfPos).congr fun p' => by
      simpa [fPos] using he (fPos p'))
  let Kact : Set (X F) := Set.range (fun p' : Kcoord => σ' • ptX F p'.1)
  have hKact : IsCompact Kact := by
    change IsCompact (Set.range (fun p' : Kcoord => σ' • ptX F p'.1))
    exact isCompact_range hmap
  let Q : Set (CuspCosets F Γ σ) :=
    {q | ∃ z ∈ Kact, A ≤ normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))}
  have hQ : Q.Finite :=
    (R10_cusp_separation (F := F) Γ).2.2 σ Kact hKact A hA
  let U : Set (X F) := coordsX F ⁻¹' Metric.ball p r
  have hUopen : IsOpen U := Metric.isOpen_ball.preimage hcoord
  have hyU : y ∈ U := by
    change coordsX F y ∈ Metric.ball p r
    dsimp [p, r]
    rw [Metric.mem_ball, dist_self]
    linarith [hε]
  refine ⟨Q, hQ, U, hUopen, hyU, ?_⟩
  intro x hx q hq
  have hp' : coordsX F x ∈ Kcoord := by
    change coordsX F x ∈ Metric.closedBall p r
    exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hx))
  have hz : σ' • x ∈ Kact := by
    refine ⟨⟨coordsX F x, hp'⟩, ?_⟩
    change σ' • ptX F (coordsX F x) = σ' • x
    rw [hptCoord x]
  have hnotHigh : ¬ A ≤ normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • (σ' • x))) := by
    intro hhigh
    exact hq ⟨σ' • x, hz, hhigh⟩
  have hheight : normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • (σ' • x))) ≤ A := le_of_not_ge hnotHigh
  unfold seedTerm
  simp [hτ.2.2.1 _ hheight]



end ArtinPrimitiveRoots.A1.Spec
