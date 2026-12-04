import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part012

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_seedExpPoly_contDiffOn
    (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hb : ContDiffOn ℝ ∞ b (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (hell : ContDiffOn ℝ ∞ ell (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (n : ℕ) (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F) (a : ℂ) :
    ContDiffOn ℝ ∞ (seedAux_seedExpPoly b ell n v a) (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
  unfold seedAux_seedExpPoly
  apply ContDiffOn.sum
  intro k hk
  exact contDiffOn_const.mul (seedAux_seedExpCoeff_contDiffOn b ell hb hell n v k)

set_option maxHeartbeats 1000000 in
theorem seedAux_seedExpProfile_iteratedFDeriv
    (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hb : ContDiffOn ℝ ∞ b (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (hell : ContDiffOn ℝ ∞ ell (ArtinPrimitiveRoots.A1.Spec.posSet F))
    (a : ℂ) :
    ∀ n (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F)
      (p : ArtinPrimitiveRoots.A1.Spec.Coord F),
      p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F →
      iteratedFDeriv ℝ n (fun x => b x * Complex.exp (a * ell x)) p v =
        Complex.exp (a * ell p) * seedAux_seedExpPoly b ell n v a p := by
  intro n
  induction n with
  | zero =>
      intro v p hp
      simp [seedAux_seedExpPoly, seedAux_seedExpCoeff] <;> ring
  | succ n ih =>
      intro v p hp
      let f : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ :=
        fun x => b x * Complex.exp (a * ell x)
      have hf : ContDiffOn ℝ ∞ f (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
        have harg : ContDiffOn ℝ ∞ (fun x => a * ell x)
            (ArtinPrimitiveRoots.A1.Spec.posSet F) := contDiffOn_const.mul hell
        have hexp : ContDiffOn ℝ ∞ (fun x => Complex.exp (a * ell x))
            (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
          Complex.contDiff_exp.comp_contDiffOn harg
        exact hb.mul hexp
      have hfAt := hf.contDiffAt
        (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
        hfAt.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
      have hnear :
          (fun x => iteratedFDeriv ℝ n f x (Fin.tail v)) =ᶠ[𝓝 p]
            (fun x => Complex.exp (a * ell x) *
              seedAux_seedExpPoly b ell n (Fin.tail v) a x) := by
        filter_upwards [ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp]
          with x hx
        exact ih (Fin.tail v) x hx
      have hpoly : ContDiffOn ℝ ∞ (seedAux_seedExpPoly b ell n (Fin.tail v) a)
          (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
        seedAux_seedExpPoly_contDiffOn b ell hb hell n (Fin.tail v) a
      have hpolyAt := hpoly.contDiffAt
        (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
      have hargDiff : DifferentiableAt ℝ (fun x => a * ell x) p := by
        have hEllAt := hell.contDiffAt
          (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
        exact (differentiableAt_const a).mul (hEllAt.differentiableAt (by simp))
      have hexpDiff : DifferentiableAt ℝ (fun x => Complex.exp (a * ell x)) p :=
        Complex.differentiableAt_exp.comp p hargDiff
      have hmul := fderiv_fun_mul hexpDiff (hpolyAt.differentiableAt (by simp))
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' hdiff,
        hnear.fderiv_eq, hmul]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [seedAux_seedComplexExp_comp_fderiv ell hell a p hp (v 0)]
      rw [seedAux_seedExpPoly_succ b ell hb hell n v a p hp]
      ring_nf

theorem seedAux_seedTerm_smooth_action
    (Γ : Subgroup SL(2,𝓞 F)) (σ bσ : SL(2,F))
    (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) (s : ℂ)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (fun z => ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s (bσ • z) q) := by
  let b : SL(2,F) := σ⁻¹ *
    ArtinPrimitiveRoots.A1.Spec.toSLF F ((q.out : Γ) : SL(2,𝓞 F))
    * bσ
  let a : ℂ := 1 + 2 * s
  let H : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ := fun p =>
    ArtinPrimitiveRoots.A1.Spec.normHeight F (b • ArtinPrimitiveRoots.A1.Spec.ptX F p)
  have hH : ContDiffOn ℝ ∞ H (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
    seedAux_seedHeight_action_smooth b
  have hHpos (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
      (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) : 0 < H p := by
    dsimp [H]
    exact seedAux_seedNormHeight_pos _
  have hlog : ContDiffOn ℝ ∞ (fun p => Real.log (H p))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
    hH.log fun p hp => (hHpos p hp).ne'
  have hprofile : ContDiffOn ℝ ∞
      (fun p => seedAux_seedLogProfile τ a (Real.log (H p)))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) :=
    (seedAux_seedLogProfile_contDiff τ a hτ).comp_contDiffOn hlog
  have hAct (z : ArtinPrimitiveRoots.A1.Spec.X F) :
      b • z = σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • (bσ • z)) := by
    calc
      b • z = (σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F
          ((q.out : Γ) : SL(2,𝓞 F)) * bσ) • z := rfl
      _ = σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • (bσ • z)) := by
        rw [mul_smul, mul_smul]
        rfl
  change ContDiffOn ℝ ∞
    (fun p => ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
      (bσ • ArtinPrimitiveRoots.A1.Spec.ptX F p) q)
    (ArtinPrimitiveRoots.A1.Spec.posSet F)
  apply hprofile.congr
  intro p hp
  have hEqHeight : H p = ArtinPrimitiveRoots.A1.Spec.normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • (bσ • ArtinPrimitiveRoots.A1.Spec.ptX F p))) := by
    dsimp [H]
    rw [← hAct]
  unfold ArtinPrimitiveRoots.A1.Spec.seedTerm
  rw [← hEqHeight]
  simpa [a] using (seedAux_seedLogProfile_log τ a (hHpos p hp)).symm

theorem seedAux_seedHighCosets_finite
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) :
    ∃ Q : Set (ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ), Q.Finite ∧
      (∀ q, A ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F p)) → q ∈ Q) ∧
      ∃ U : Set (ArtinPrimitiveRoots.A1.Spec.Coord F), IsOpen U ∧ p ∈ U ∧
        U ⊆ ArtinPrimitiveRoots.A1.Spec.posSet F ∧
        ∀ x ∈ U, ∀ q ∉ Q,
          ArtinPrimitiveRoots.A1.Spec.normHeight F
            (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F x)) ≤ A := by
  classical
  rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩
  obtain ⟨e, he, hesym⟩ := hex
  obtain ⟨ε, hε, hεball⟩ := (Metric.isOpen_iff.mp
    (seedAux_posSet_isOpen (F := F)) p hp)
  let r : ℝ := ε / 2
  let Kcoord : Set (ArtinPrimitiveRoots.A1.Spec.Coord F) := Metric.closedBall p r
  have hKcoord : IsCompact Kcoord := isCompact_closedBall p r
  have hKcoordPos : Kcoord ⊆ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro p' hp'
    apply hεball
    have hclosed : dist p' p ≤ r := by simpa [Kcoord] using hp'
    have hrε : r < ε := by dsimp [r]; linarith
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hclosed hrε)
  let fPos : Kcoord → {p : ArtinPrimitiveRoots.A1.Spec.Coord F //
      p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F} := fun p' => ⟨p'.1, hKcoordPos p'.2⟩
  have hfPos : Continuous fPos :=
    Continuous.subtype_mk continuous_subtype_val (fun p' => hKcoordPos p'.2)
  have hmap : Continuous (fun p' : Kcoord =>
      ArtinPrimitiveRoots.A1.Spec.ptX F p'.1) := by
    exact e.continuous.comp hfPos |>.congr fun p' => by
      simpa [fPos] using he (fPos p')
  let Kx : Set (ArtinPrimitiveRoots.A1.Spec.X F) :=
    Set.range (fun p' : Kcoord => ArtinPrimitiveRoots.A1.Spec.ptX F p'.1)
  have hKx : IsCompact Kx := by
    change IsCompact (Set.range (fun p' : Kcoord =>
      ArtinPrimitiveRoots.A1.Spec.ptX F p'.1))
    exact isCompact_range hmap
  let Q : Set (ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :=
    {q | ∃ z ∈ Kx, A ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))}
  have hQ : Q.Finite :=
    (ArtinPrimitiveRoots.A1.Spec.R10_cusp_separation (F := F) Γ).2.2 σ Kx hKx A hA
  have hpKcoord : p ∈ Kcoord := by
    change dist p p ≤ r
    rw [dist_self]
    exact le_of_lt (by dsimp [r]; linarith [hε])
  have hpK : ArtinPrimitiveRoots.A1.Spec.ptX F p ∈ Kx := ⟨⟨p, hpKcoord⟩, rfl⟩
  let U : Set (ArtinPrimitiveRoots.A1.Spec.Coord F) := Metric.ball p r
  refine ⟨Q, hQ, ?_, U, Metric.isOpen_ball,
    Metric.mem_ball_self (by dsimp [r]; linarith [hε]), ?_, ?_⟩
  · intro q hhigh
    exact ⟨ArtinPrimitiveRoots.A1.Spec.ptX F p, hpK, hhigh⟩
  · intro x hx
    apply hKcoordPos
    change x ∈ Metric.closedBall p r
    exact Metric.mem_closedBall.mpr (le_of_lt hx)
  ·
    intro x hx q hq
    have hxK : x ∈ Kcoord := by
      change x ∈ Metric.closedBall p r
      exact Metric.mem_closedBall.mpr (le_of_lt hx)
    have hpt : ArtinPrimitiveRoots.A1.Spec.ptX F x ∈ Kx := ⟨⟨x, hxK⟩, rfl⟩
    have hnot : ¬ A ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F x)) := by
      intro hhigh
      exact hq ⟨ArtinPrimitiveRoots.A1.Spec.ptX F x, hpt, hhigh⟩
    exact le_of_not_ge hnot



end ArtinPrimitiveRoots.Proofs.spec_seed_p
