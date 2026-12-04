import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part004

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_localTermDerivativeBound
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (p : seedAux_PosCoord (F := F)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
      ∀ x : ArtinPrimitiveRoots.A1.Spec.Coord F,
        x ∈ Metric.ball p.1 (seedAux_localCutoff p).bump.rIn →
        ‖iteratedFDeriv ℝ n
          (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
            (ArtinPrimitiveRoots.A1.Spec.ptX F y) q) x‖ ≤ C * ‖seedAux_rowScalar Γ σ s q‖ := by
  obtain ⟨C, hC, hbound⟩ := seedAux_localizedDerivativeConstant Γ σ s hs p n
  refine ⟨C, hC, ?_⟩
  intro q x hx
  have hEq := seedAux_localTerm_eventually_eq_weighted Γ σ s p x hx q
  have hDerEq := hEq.iteratedFDeriv ℝ n
  rw [hDerEq.eq_of_nhds]
  exact hbound q x

theorem seedAux_eisSeries_isSmooth
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s) := by
  change ContDiffOn ℝ ∞
    (fun p => ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F p)) (ArtinPrimitiveRoots.A1.Spec.posSet F)
  intro p hp
  exact (seedAux_eisSeries_contDiffAt Γ σ s hs ⟨p,hp⟩).contDiffWithinAt

theorem seedAux_rowScalar_finset_summable
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (t : Finset (seedAux_PosCoord (F := F))) (C : seedAux_PosCoord (F := F) → ℝ) :
    Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ =>
      t.sum (fun p => C p * ‖seedAux_rowScalar Γ σ s q‖)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
      simpa [Finset.sum_insert, hp] using
        ((seedAux_rowScalar_summable Γ σ s hs).mul_left (C p)).add ih

theorem seedAux_eisTerm_derivative_majorant
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (K : Set (ArtinPrimitiveRoots.A1.Spec.Coord F))
    (hK : IsCompact K) (hKpos : K ⊆ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (n : ℕ) (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F) :
    ∃ m : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℝ, Summable m ∧
      ∀ q p, p ∈ K →
        ‖iteratedFDeriv ℝ n
          (fun p => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
            (ArtinPrimitiveRoots.A1.Spec.ptX F p) q) p v‖ ≤ m q := by
  classical
  by_cases hKempty : K = ∅
  · subst K
    refine ⟨fun _ => 0, summable_zero, ?_⟩
    intro q p hp
    simpa using hp
  let U : seedAux_PosCoord (F := F) → Set (ArtinPrimitiveRoots.A1.Spec.Coord F) := fun p =>
    Metric.ball p.1 (seedAux_localCutoff p).bump.rIn
  have hUopen (p : seedAux_PosCoord (F := F)) : IsOpen (U p) := Metric.isOpen_ball
  have hcover : K ⊆ ⋃ p : seedAux_PosCoord (F := F), U p := by
    intro x hx
    let p : seedAux_PosCoord (F := F) := ⟨x, hKpos hx⟩
    refine Set.mem_iUnion.2 ⟨p, ?_⟩
    exact Metric.mem_ball_self (seedAux_localCutoff p).bump.rIn_pos
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcover
  have hchoose : ∀ p : seedAux_PosCoord (F := F), ∃ C : ℝ, 0 ≤ C ∧
      ∀ q x, x ∈ U p →
        ‖iteratedFDeriv ℝ n
          (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
            (ArtinPrimitiveRoots.A1.Spec.ptX F y) q) x‖ ≤ C * ‖seedAux_rowScalar Γ σ s q‖ := by
    intro p
    exact seedAux_localTermDerivativeBound Γ σ s hs p n
  choose C hC hBound using hchoose
  let V : ℝ := ∏ i : Fin n, ‖v i‖
  let m : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℝ := fun q =>
    V * t.sum (fun p => C p * ‖seedAux_rowScalar Γ σ s q‖)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.prod_nonneg fun i hi => norm_nonneg _
  have hsum := seedAux_rowScalar_finset_summable Γ σ s hs t C
  refine ⟨m, ?_, ?_⟩
  · simpa [m] using hsum.mul_left V
  · intro q x hxK
    rcases Set.mem_iUnion₂.1 (ht hxK) with ⟨p, hpt, hxU⟩
    let D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ :=
      iteratedFDeriv ℝ n
        (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F y) q) x
    have hD := hBound p q x hxU
    have hEval : ‖D v‖ ≤ ‖D‖ * V := by
      simpa [D, V] using D.le_opNorm v
    have hterm : C p * ‖seedAux_rowScalar Γ σ s q‖ ≤
        t.sum (fun p' => C p' * ‖seedAux_rowScalar Γ σ s q‖) := by
      simpa using (Finset.single_le_sum
        (f := fun p' : seedAux_PosCoord (F := F) => C p' * ‖seedAux_rowScalar Γ σ s q‖)
        (s := t) (fun p' hp' => mul_nonneg (hC p') (norm_nonneg _)) hpt)
    calc
      ‖iteratedFDeriv ℝ n
          (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
            (ArtinPrimitiveRoots.A1.Spec.ptX F y) q) x v‖ ≤ ‖D‖ * V := hEval
      _ ≤ (C p * ‖seedAux_rowScalar Γ σ s q‖) * V :=
        mul_le_mul_of_nonneg_right hD hV
      _ = V * (C p * ‖seedAux_rowScalar Γ σ s q‖) := by ring
      _ ≤ V * t.sum (fun p' => C p' * ‖seedAux_rowScalar Γ σ s q‖) :=
        mul_le_mul_of_nonneg_left hterm hV
      _ = m q := by rfl

theorem seedAux_posSet_isOpen : IsOpen (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
  rw [ArtinPrimitiveRoots.A1.Spec.posSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun w => by
    exact isOpen_lt continuous_const
      (continuous_snd.comp (continuous_apply w))

def seedAux_coordY (w : InfinitePlace F) (p : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℝ :=
  (p w).2

def seedAux_coordYCLM (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.Coord F →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := InfinitePlace F) w)

theorem seedAux_coordY_smooth (w : InfinitePlace F) :
    ContDiff ℝ ∞ (seedAux_coordY (F := F) w) := by
  fun_prop [seedAux_coordY]

theorem seedAux_coordY_deriv (v w : InfinitePlace F) (j : Fin 3)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    fderiv ℝ (seedAux_coordY (F := F) v) p
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) =
      if v = w ∧ j = 2 then 1 else 0 := by
  have hlin : seedAux_coordY (F := F) v = seedAux_coordYCLM (F := F) v := by rfl
  rw [hlin, (seedAux_coordYCLM (F := F) v).hasFDerivAt.fderiv]
  fin_cases j <;> by_cases hvw : v = w <;>
    simp [seedAux_coordYCLM, ArtinPrimitiveRoots.A1.Spec.placeDirection, Pi.single,
      Function.update, hvw, eq_comm]

def seedAux_coordHeightProduct (t : Finset (InfinitePlace F))
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℝ :=
  ∏ w ∈ t, seedAux_coordY (F := F) w p

theorem seedAux_coordHeightProduct_smooth (t : Finset (InfinitePlace F)) :
    ContDiff ℝ ∞ (seedAux_coordHeightProduct (F := F) t) := by
  unfold seedAux_coordHeightProduct
  exact contDiff_prod (fun w hw => seedAux_coordY_smooth w)

def seedAux_coordHessian (f : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ)
    (p v w : ArtinPrimitiveRoots.A1.Spec.Coord F) : ℝ :=
  (fderiv ℝ (fun y => fderiv ℝ f y) p v) w

theorem seedAux_coordHessian_eq_iteratedFDeriv
    (f : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ) (p v w : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    seedAux_coordHessian (F := F) f p v w = iteratedFDeriv ℝ 2 f p ![v,w] := by
  rw [seedAux_coordHessian, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rw [show Fin.init ![v,w] 0 = v from rfl]
  rw [show ![v,w] (Fin.last 1) = w from rfl]

theorem seedAux_coordHessian_mul {f g : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p v w : ArtinPrimitiveRoots.A1.Spec.Coord F) :
    seedAux_coordHessian (F := F) (fun x => f x * g x) p v w =
      f p * seedAux_coordHessian (F := F) g p v w +
        g p * seedAux_coordHessian (F := F) f p v w +
        fderiv ℝ f p v * fderiv ℝ g p w +
        fderiv ℝ g p v * fderiv ℝ f p w := by
  have hf' (x : ArtinPrimitiveRoots.A1.Spec.Coord F) :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hg' (x : ArtinPrimitiveRoots.A1.Spec.Coord F) :=
    (hg.differentiable (by simp) x).hasFDerivAt
  have hG : (fun y => fderiv ℝ (fun z => f z * g z) y) =
      (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) := by
    funext y
    exact ((hf' y).mul (hg' y)).fderiv
  have hfd : Differentiable ℝ (fun y => fderiv ℝ f y) :=
    (hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hgd : Differentiable ℝ (fun y => fderiv ℝ g y) :=
    (hg.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp)
  have hd := ((hf' p).smul (hgd p).hasFDerivAt).add
    ((hg' p).smul (hfd p).hasFDerivAt)
  unfold seedAux_coordHessian
  change ((fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y) p) v) w = _
  rw [hG]
  change ((fderiv ℝ ((f • fun y => fderiv ℝ g y) +
    g • fun y => fderiv ℝ f y) p) v) w = _
  rw [hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring_nf



end ArtinPrimitiveRoots.Proofs.spec_seed_p
