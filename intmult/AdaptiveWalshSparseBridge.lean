/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshKernelFactorization
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot KernelPass KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier KernelEndpointCross KernelNormalization Module Matrix SynchronizedPadding
open scoped Classical
noncomputable section
variable {A : ℕ}

/-- Additive chart changes over a prime residue ring need no translation. -/
private def binaryLinear {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod 2) X] [Module (ZMod 2) Y] (e : X ≃+ Y) : X ≃ₗ[ZMod 2] Y :=
  { e with map_smul' := ZMod.map_smul e }

private def bridgeAdd {S T P H U : Type} [AddCommGroup S] [AddCommGroup T]
    [AddCommGroup P] [AddCommGroup H] [AddCommGroup U]
    (s : S ≃+ P × U) (t : T ≃+ H × U) : P × T ≃+ H × S :=
  { endpointBridgeEquiv s.toEquiv t.toEquiv with
    map_add' := by
      intro x y
      change ((t (x.2 + y.2)).1, s.symm (x.1 + y.1, (t (x.2 + y.2)).2)) = _
      simp only [map_add]
      change (_, s.symm ((x.1, (t x.2).2) + (y.1, (t y.2).2))) = _
      rw [map_add]
      rfl }

/-- The diagonal of a bilinear form is encoded by its basis-pair coefficients. -/
def freePhaseEval {A : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2)) (x : Bits A) : ZMod 2 :=
  x ⬝ᵥ (q *ᵥ x)

private theorem freePhaseEval_bilin {A : ℕ} (B : LinearMap.BilinForm (ZMod 2) (Bits A)) (x : Bits A) :
    freePhaseEval B.toMatrix' x = B x x := by
  rw [freePhaseEval, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']

private def linearRepresentative {E H C S : Type} [AddCommGroup E] [AddCommGroup H] [AddCommGroup C]
    [AddCommGroup S] [Module (ZMod 2) E] [Module (ZMod 2) H] [Module (ZMod 2) C]
    [Module (ZMod 2) S] (chart : (H × (ZMod 2 × C)) ≃ₗ[ZMod 2] E)
    (l : S →ₗ[ZMod 2] ZMod 2) (r : S →ₗ[ZMod 2] C) : S →ₗ[ZMod 2] E :=
  chart.toLinearMap.comp ((0 : S →ₗ[ZMod 2] H).prod (l.prod r))

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 2048 in
private theorem normalizedFree_routed {E U J : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype U] [Fintype J]
    (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2)
    (D : ℕ) (B : LinearMap.BilinForm (ZMod 2) E) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (H : Submodule (ZMod 2) E) (hd : finrank (ZMod 2) (H.orthogonalBilin B) + finrank (ZMod 2) H = D)
    {v₁ v₂ w₁ w₂ : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)}
    (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H)
    (Z₁ : AuxiliarySlice w₁ (H.orthogonalBilin B)) (Z₂ : AuxiliarySlice w₂ (H.orthogonalBilin B))
    [Fintype X₁.C] [Fintype X₂.C] [Fintype Z₁.C] [Fintype Z₂.C]
    (hv : ∀ x y, B x y = (v₁ x).1 * (v₂ y).1 + ∑ u, (v₁ x).2 u * (v₂ y).2 u)
    (hw : ∀ x y, B x y = (w₁ x).1 * (w₂ y).1 + ∑ u, (w₁ x).2 u * (w₂ y).2 u)
    (j : J) :
    ∃ (route : Bits A ≃ₗ[ZMod 2] Bits A) (q : Matrix (Fin A) (Fin A) (ZMod 2)),
      ((primeCommonKernel (C := Fin 1) binaryRoot B 1 D).submatrix
        (primeCommonQueryChart j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂))
        (primeCommonQueryChart j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂))).submatrix e e =
      (((2:ℂ)⁻¹ ^ finrank (ZMod 2) (H.orthogonalBilin B)) •
        primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 Z₁ Z₂).submatrix e e *
      (show Local A from fun o i => if route o = i then character (freePhaseEval q o) else 0) * (((2:ℂ)⁻¹ ^ finrank (ZMod 2) H) •
        primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e := by
  let P := H.orthogonalBilin B
  let xv := endpointLabelAddChart (C := Fin 1) (J := J) X₁ X₂
  let zw := endpointLabelAddChart (C := Fin 1) (J := J) Z₁ Z₂
  let cv := primeCommonQueryChart (C := Fin 1) j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)
  let cw := primeCommonQueryChart (C := Fin 1) j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂)
  let X := cv ∘ xv
  let Z := cw ∘ zw
  let bH := (finBasis (ZMod 2) H).equivFun
  let bP := (finBasis (ZMod 2) P).equivFun
  obtain ⟨s,t,r,hs,ht,hc⟩ := exists_endpointLabelCross_add (f := 1) B hB hsym H X₁ X₂ Z₁ Z₂ j
  let dot {n : ℕ} (x y : PrimeCommonPair 2 1 n) := ∑ c, ∑ k, (x.1 c k*y.1 c k + x.2 c k*y.2 c k)
  have hf := primeCommonKernel_free_factor binaryRoot B 1 D X Z s.toEquiv t.toEquiv
    (fun q h => dot h q) (fun p μ => dot μ p) r
    (endpointLabelCoordinateAux X₁ X₂ bH) (endpointLabelCoordinateAux Z₁ Z₂ bP)
    (fun v => endpointLabelDistExponent j v.1) (fun v => endpointLabelDistExponent j v.1)
    (fun i => (hs i.2).symm) (fun o => (ht o.2).symm)
    (endpointLabelCoordinateChart_self X₁ X₂ bH j B hv)
    (endpointLabelCoordinateChart_self Z₁ Z₂ bP j B hw) hc
  let phase := fun (o : PrimeCommonPair 2 1 (finrank (ZMod 2) P) ×
      EndpointLabelResidualIndex (Fin 1) J (ZMod 2) Z₁.C Z₂.C) =>
    let u := s.symm (o.1, (t o.2).2)
    (↑((1 : (ZMod 2)ˣ)⁻¹) : ZMod 2) * (r u o.2 - endpointLabelDistExponent j u.1 - endpointLabelDistExponent j o.2.1)
  let M := Matrix.reindex zw.toEquiv xv.toEquiv (endpointBridge s.toEquiv t.toEquiv (character ∘ phase))
  let route := e.trans ((binaryLinear zw).symm.trans
    ((binaryLinear (bridgeAdd s t)).trans ((binaryLinear xv).trans e.symm)))
  -- Residual maps are projections of the actual bridge in its read direction.
  let out := e.trans (binaryLinear zw).symm
  let inp := out.trans (binaryLinear (bridgeAdd s t))
  let src := LinearMap.snd _ _ _ ∘ₗ inp.toLinearMap
  let dst := LinearMap.snd _ _ _ ∘ₗ out.toLinearMap
  let s₁ : Bits A →ₗ[ZMod 2] ZMod 2 := {
    toFun x := (src x).1.1 0 j
    map_add' x y := by rw [map_add src]; rfl
    map_smul' c x := by rw [map_smul src]; rfl }
  let s₂ : Bits A →ₗ[ZMod 2] ZMod 2 := {
    toFun x := (src x).1.2 0 j
    map_add' x y := by rw [map_add src]; rfl
    map_smul' c x := by rw [map_smul src]; rfl }
  let t₁ : Bits A →ₗ[ZMod 2] ZMod 2 := {
    toFun x := (dst x).1.1 0 j
    map_add' x y := by rw [map_add dst]; rfl
    map_smul' c x := by rw [map_smul dst]; rfl }
  let t₂ : Bits A →ₗ[ZMod 2] ZMod 2 := {
    toFun x := (dst x).1.2 0 j
    map_add' x y := by rw [map_add dst]; rfl
    map_smul' c x := by rw [map_smul dst]; rfl }
  let r₁ : Bits A →ₗ[ZMod 2] X₁.C := {
    toFun x := (src x).2.1 0
    map_add' x y := by rw [map_add src]; rfl
    map_smul' c x := by rw [map_smul src]; rfl }
  let r₂ : Bits A →ₗ[ZMod 2] X₂.C := {
    toFun x := (src x).2.2 0
    map_add' x y := by rw [map_add src]; rfl
    map_smul' c x := by rw [map_smul src]; rfl }
  let u₁ : Bits A →ₗ[ZMod 2] Z₁.C := {
    toFun x := (dst x).2.1 0
    map_add' x y := by rw [map_add dst]; rfl
    map_smul' c x := by rw [map_smul dst]; rfl }
  let u₂ : Bits A →ₗ[ZMod 2] Z₂.C := {
    toFun x := (dst x).2.2 0
    map_add' x y := by rw [map_add dst]; rfl
    map_smul' c x := by rw [map_smul dst]; rfl }
  let sx₁ := linearRepresentative X₁.chart s₁ r₁
  let sx₂ := linearRepresentative X₂.chart s₂ r₂
  let tz₁ := linearRepresentative Z₁.chart t₁ u₁
  let tz₂ := linearRepresentative Z₂.chart t₂ u₂
  let scalar : LinearMap.BilinForm (ZMod 2) (ZMod 2) := LinearMap.mul _ _
  let F := B.comp sx₁ tz₂ + B.comp tz₁ sx₂ - scalar.comp s₁ s₂ - scalar.comp t₁ t₂
  have hphase (x : Bits A) : freePhaseEval F.toMatrix' x = phase (zw.symm (e x)) := by
    have hr := hc (0, src x) (0, dst x)
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, zero_add] at hr
    rw [freePhaseEval_bilin]
    change F x x = (↑((1 : (ZMod 2)ˣ)⁻¹) : ZMod 2) *
      (r (src x) (dst x) - endpointLabelDistExponent j (src x).1 - endpointLabelDistExponent j (dst x).1)
    rw [← hr]
    simp only [F, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.BilinForm.comp_apply,
      sx₁, sx₂, tz₁, tz₂, linearRepresentative, scalar, s₁, s₂, t₁, t₂,
      inv_one, Units.val_one, one_mul, endpointLabelDistExponent, Fin.sum_univ_one,
      endpointCrossPair, endpointLabelFinChart, endpointLabelCoordinateChart_common,
      endpointLabelColumnChart_symm_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
    rfl
  refine ⟨route, F.toMatrix', ?_⟩

  have hroute : (show Local A from fun o i => if route o = i then character (freePhaseEval F.toMatrix' o) else 0) =
      M.submatrix e e := by
    ext o i
    rw [hphase]
    have he : route o = i ↔ endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)) = xv.symm (e i) := by
      change e.toEquiv.symm (xv (endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)))) = i ↔ _
      rw [Equiv.symm_apply_eq, AddEquiv.eq_symm_apply]
      rfl
    simp only [Matrix.submatrix_apply, M, Matrix.reindex_apply, endpointBridge, Function.comp_apply, he]
    change (if endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)) = xv.symm (e i) then _ else _) =
      (if endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)) = xv.symm (e i) then _ else _)
    rfl
  rw [hroute]
  let T := primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 Z₁ Z₂
  let S := primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂
  let n := (2:ℂ)⁻¹ ^ D
  have he : (primeCommonKernel binaryRoot B 1 D).submatrix cw cv = T * (n • M) * S := by
    let mid := endpointBridge s.toEquiv t.toEquiv (fun o => n * character (phase o))
    have hM : n • M = Matrix.reindex zw.toEquiv xv.toEquiv mid := by
      ext o i
      simp only [M, mid, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, endpointBridge, Function.comp_apply, mul_ite, mul_zero]
    rw [hM]
    apply endpointFactor_reindex xv.toEquiv zw.toEquiv
    extract_lets b F G w src dst at hf
    convert! hf using 1
    congr! 3
    · funext o
      simp only [w, Fintype.card_fin, one_mul, n, character, phase, b, invOf_eq_inv]
      rfl
    · ext o i
      by_cases hi : o = i
      · subst i; simp only [Matrix.diagonal_apply_eq]; rfl
      · simp [hi]
  change ((primeCommonKernel binaryRoot B 1 D).submatrix cw cv).submatrix e.toEquiv e.toEquiv =
    ((2:ℂ)⁻¹^finrank (ZMod 2) P • T).submatrix e.toEquiv e.toEquiv * M.submatrix e.toEquiv e.toEquiv *
    ((2:ℂ)⁻¹^finrank (ZMod 2) H • S).submatrix e.toEquiv e.toEquiv
  rw [Matrix.submatrix_mul_equiv _ _ _ e.toEquiv _, Matrix.submatrix_mul_equiv _ _ _ e.toEquiv _, he]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, n]
  rw [mul_comm ((2 : ℂ)⁻¹ ^ _), ← pow_add, hd]


open private dim_add H P sourceM targetM sourceReal targetReal middleReal from
  OAI.Computability.NearSquareRoot.KernelPassFreeGeometry
open private character_if from OAI.Computability.NearSquareRoot.KernelPassFactors
open private readChart Residual from OAI.Computability.NearSquareRoot.KernelPassEndpoints
open private pairBits pair_dot from OAI.Computability.NearSquareRoot.KernelPassEndpointPair
open private split_realizes from OAI.Computability.NearSquareRoot.KernelPassPartial

private theorem unit_of_sq {M : Local A} (h : M * M = 1) : IsUnit M :=
  ⟨⟨M, M, h, h⟩, rfl⟩

private theorem submatrix_unit {M : Local A} (u : IsUnit M) (e : Bits A ≃ Bits A) :
    IsUnit (M.submatrix e e) := by
  obtain ⟨u, rfl⟩ := u
  refine ⟨⟨(↑u : Local A).submatrix e e, (↑u⁻¹ : Local A).submatrix e e, ?_, ?_⟩, rfl⟩ <;>
    rw [(Matrix.submatrix_mul_equiv _ _ e _ _)] <;> simp

private theorem bit_sq : bitWalsh * bitWalsh = 1 := by
  ext x y
  rw [Matrix.mul_apply, show Finset.univ = ({0,1} : Finset (ZMod 2)) by decide]
  have hx : x = 0 ∨ x = 1 := by fin_cases x; exact Or.inl rfl; exact Or.inr rfl
  have hy : y = 0 ∨ y = 1 := by fin_cases y; exact Or.inl rfl; exact Or.inr rfl
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [bitWalsh, walsh_character, character_if, Matrix.one_apply, ← pow_two, normalization_pair]

private theorem partialChart_unit {d : ℕ} {R : Type} [AddCommGroup R] [Module (ZMod 2) R]
    [FiniteDimensional (ZMod 2) R] (e : Bits A ≃ₗ[ZMod 2] Bits d × R) :
    IsUnit (partialChart e e) := by
  let r := finrank (ZMod 2) R
  have eq : A = d + r := by simpa [r, finrank_prod] using e.finrank_eq
  subst A
  let b := (finBasis (ZMod 2) R).equivFun
  let c := (e.trans ((LinearEquiv.refl (ZMod 2) (Bits d)).prodCongr b)).trans (splitBits d r).symm
  let M : Local (d+r) := tensorMatrix (fun a : Fin (d+r) =>
    if a.val < d then bitWalsh else 1)
  have he : M.submatrix c c = partialChart e e := by
    ext y x
    have hy : splitBits d r (c y) = ((e y).1, b (e y).2) := (splitBits d r).apply_symm_apply _
    have hx : splitBits d r (c x) = ((e x).1, b (e x).2) := (splitBits d r).apply_symm_apply _
    change (∏ a : Fin (d+r), (if a.val < d then bitWalsh else 1) (c y a) (c x a)) = _
    rw [Fin.prod_univ_add]
    simp only [Fin.val_castAdd, Fin.isLt, ite_true, Fin.val_natAdd, show ∀ j : Fin r, ¬ d+j.val < d by omega, ite_false]
    have hw := KernelNormalization.axis_character (fun i => c y (Fin.castAdd r i)) (fun i => c x (Fin.castAdd r i))
    rw [show (∏ i : Fin d, bitWalsh (c y (Fin.castAdd r i)) (c x (Fin.castAdd r i))) = _ from hw]
    change _ = if (e y).2 = (e x).2 then _ else _
    change (SynchronizedPair.w : ℂ)^d * character ((splitBits d r (c y)).1 ⬝ᵥ (splitBits d r (c x)).1) * _ = _
    rw [hy, hx]
    have hr (j : Fin r) (z : Bits (d+r)) : c z (Fin.natAdd d j) = b (e z).2 j :=
      congrFun (congrArg Prod.snd ((splitBits d r).apply_symm_apply ((e z).1, b (e z).2))) j
    by_cases h : (e y).2 = (e x).2
    · have hr' (j : Fin r) : c y (Fin.natAdd d j) = c x (Fin.natAdd d j) := by rw [hr, hr, h]
      simp [Matrix.one_apply, hr', h]
    · have hn : b (e y).2 ≠ b (e x).2 := fun eq => h (b.injective eq)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hr, hj])]
      simp [h]
  rw [← he]
  apply submatrix_unit _ c.toEquiv
  apply unit_of_sq
  dsimp only [M]
  rw [← tensorMatrix_mul, ← tensorMatrix_one]
  congr 1
  funext a
  by_cases h : a.val < d
  · simpa only [h, ite_true] using bit_sq
  · simp [h]

private theorem diag_unit (φ : Bits A → ZMod 2) :
    IsUnit (diagonal fun x => character (φ x)) := by
  apply unit_of_sq
  rw [diagonal_mul_diagonal]
  ext y x
  by_cases h : y = x
  · subst x
    simp only [diagonal_apply_eq, one_apply_eq, character_if]
    split <;> norm_num
  · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

set_option synthInstance.maxSize 2048 in
private theorem endpoint_units {J U E : Type} [Fintype J] [Fintype U] [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {v₁ v₂ : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)} {H : Submodule (ZMod 2) E}
    (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H) [Fintype X₁.C] [Fintype X₂.C]
    (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2) :
    IsUnit ((((2 : ℂ)⁻¹ ^ finrank (ZMod 2) H) •
      primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e) ∧
    IsUnit ((((2 : ℂ)⁻¹ ^ finrank (ZMod 2) H) •
      primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e) := by
  let d := finrank (ZMod 2) H
  let c := readChart X₁ X₂ e
  let b := c.trans ((pairBits d).prodCongr (LinearEquiv.refl _ _))
  let φ (t : Bits A) := -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux X₁ X₂ (finBasis (ZMod 2) H).equivFun (c t)
  let F := endpointPartial (endpointPairFourier (f := 1) (h := d) binaryRoot (1 : (ZMod 2)ˣ)) (Residual (J := J) X₁ X₂)
  have hp (y x : Bits A) : (2 : ℂ)⁻¹^d * F (c y) (c x) = partialChart b b y x := by
    unfold partialChart
    simp only [b, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    rw [show (SynchronizedPair.w : ℂ)^(d+d) = (2 : ℂ)⁻¹^d by rw [← two_mul, even_child_normalization], pair_dot]
    by_cases h : (c y).2 = (c x).2 <;> simp [F, endpointPartial, endpointPairFourier, character, h, eq_comm]
  have hs : (((2 : ℂ)⁻¹ ^ d) • primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e =
      partialChart b b * diagonal (fun t => character (φ t)) := by
    ext y x
    rw [mul_diagonal, ← hp, mul_assoc]
    simp only [primeSourceEndpoint, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, mul_diagonal]
    congr 2
  have ht : (((2 : ℂ)⁻¹ ^ d) • primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e =
      diagonal (fun t => character (φ t)) * partialChart b b := by
    ext y x
    rw [diagonal_mul, ← hp, mul_left_comm]
    simp only [primeTargetEndpoint, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, diagonal_mul]
    congr 2
  exact ⟨hs ▸ (partialChart_unit b).mul (diag_unit φ), ht ▸ (diag_unit φ).mul (partialChart_unit b)⟩

/-- The chart's read address at every exposed binary column. -/
def freeBridgeRoute {A h : ℕ} (e : Bits A ≃ Bits A) (y : Addr A h) : Addr A h :=
  (expose h).symm (e ∘ expose h y)

/-- Product of the signs on the exposed columns, including the empty product. -/
def freeBridgeSign {A h : ℕ} (φ : Bits A → ZMod 2) (y : Addr A h) : ℚ :=
  ∏ c : Fin h × Fin 2, if φ (expose h y c) = 0 then 1 else -1

private theorem routed_lift (h : ℕ) (e : Bits A ≃ Bits A) (φ : Bits A → ZMod 2) (y x : Addr A h) :
    lift h (show Local A from fun o i => if e o = i then character (φ o) else 0) y x =
      (algebraMap ℚ ℂ) (if freeBridgeRoute e y = x then freeBridgeSign φ y else 0) := by
  change (∏ c : Fin h × Fin 2, if e (expose h y c) = expose h x c then _ else _) = _
  have he : freeBridgeRoute e y = x ↔ ∀ c, e (expose h y c) = expose h x c := by
    rw [freeBridgeRoute, Equiv.symm_apply_eq, funext_iff]
    rfl
  by_cases hh : freeBridgeRoute e y = x
  · rw [ite_eq_left hh, freeBridgeSign, map_prod]
    apply Finset.prod_congr rfl
    intro c _
    rw [ite_eq_left (he.mp hh c), character_if]
    split <;> simp
  · obtain ⟨c,hc⟩ := not_forall.mp (fun h => hh (he.mpr h))
    rw [ite_eq_right hh, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
private theorem selected_middle_routed {L b m : ℕ} (G : BitRoutingGeometry 2 L b) (R : Free L b)
    (e : Bits A ≃ₗ[ZMod 2] G.RowAddress m 1) (j : Fin m) {w v : Label L b}
    (hw : w ∈ bitTargets R.val) (hv : v ∈ bitSources R.val) :
    ∃ (route : Bits A ≃ₗ[ZMod 2] Bits A) (q : Matrix (Fin A) (Fin A) (ZMod 2)),
      ∀ h y x, oneRow (((freeGeometry G R e (1,0)).middle j w v).eval h) y x =
        if freeBridgeRoute route.toEquiv y = x then freeBridgeSign (freePhaseEval q) y else 0 := by
  let X₁ := G.sourceSlice R.val R.property hv false
  let X₂ := G.sourceSlice R.val R.property hv true
  let Z₁ := G.targetSlice R.val hw false
  let Z₂ := G.targetSlice R.val hw true
  obtain ⟨route,q,hfactor⟩ := normalizedFree_routed e G.D G.form G.nondegenerate G.symm
    (H G R) (dim_add G R) X₁ X₂ Z₁ Z₂ (G.labelCharts v).pair (G.labelCharts w).pair j
  let phase := freePhaseEval q
  refine ⟨route, q, ?_⟩
  let S := sourceM G R e hv
  let T := targetM G R e hw
  let B : Local A := fun o i => if route o = i then character (phase o) else 0
  have he : T * B * S = (G.transfer binaryRoot 1 1 j w v).submatrix e e := hfactor.symm
  have hS : IsUnit S := (endpoint_units X₁ X₂ e).1
  have hT : IsUnit T := (endpoint_units Z₁ Z₂ e).2
  intro h y x
  let C := (fun (M : Matrix (Addr A h) (Addr A h) ℚ) => Matrix.map M (algebraMap ℚ ℂ))
  have hprod := (middleReal G R e j hw hv).choose_spec.2 h
  have hcastB : lift h B = C (fun o i => if freeBridgeRoute route o = i then freeBridgeSign phase o else 0) :=
    Matrix.ext (routed_lift h route.toEquiv phase)
  have hcastTransfer : lift h ((G.transfer binaryRoot 1 1 j w v).submatrix e e) =
      lift h T * lift h B * lift h S := by rw [← he, lift_mul, lift_mul]
  let TT := oneRow ((targetReal G R e hw).choose.eval h)
  let SS := oneRow ((sourceReal G R e hv).choose.eval h)
  let BB : Matrix (Addr A h) (Addr A h) ℚ := fun o i =>
    if freeBridgeRoute route o = i then freeBridgeSign phase o else 0
  have ht' : C TT = lift h T := (targetReal G R e hw).choose_spec.2 h
  have hs' : C SS = lift h S := (sourceReal G R e hv).choose_spec.2 h
  have hab : C (TT * BB * SS) = lift h T * lift h B * lift h S := by
    change Matrix.map (_ * _ * _) (algebraMap ℚ ℂ) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ht' hcastB.symm) hs'
  have hrat : rationalLift h ((G.transfer binaryRoot 1 1 j w v).submatrix e e) = TT * BB * SS := by
    ext o i
    change rationalPart (lift h ((G.transfer binaryRoot 1 1 j w v).submatrix e e) o i) = _
    rw [hcastTransfer, ← hab]
    exact rationalPart_cast _
  have hc := congrArg C (hprod.trans hrat)
  change Matrix.map (_ * _ * _) (algebraMap ℚ ℂ) = _ at hc
  rw [Matrix.map_mul, Matrix.map_mul] at hc
  have hc' : lift h T * C (oneRow ((middleReal G R e j hw hv).choose.eval h)) * lift h S =
      lift h T * lift h B * lift h S :=
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ht'.symm rfl) hs'.symm).trans (hc.trans hab)
  have hu (M : Local A) (hm : IsUnit M) : IsUnit (lift h M) := by
    obtain ⟨u,rfl⟩ := hm
    refine ⟨⟨lift h ↑u, lift h ↑u⁻¹, ?_, ?_⟩, rfl⟩ <;> rw [← lift_mul] <;> simp
  have hm := (hu T hT).mul_left_cancel ((hu S hS).mul_right_cancel hc')
  apply (algebraMap ℚ ℂ).injective
  simp only [freeGeometry, dite_eq_left (And.intro hw hv)]
  exact (congrFun (congrFun hm y) x).trans (routed_lift h route.toEquiv phase y x)

/-- The original generated free middle at every width, with route and phase
retained from the endpoint factorization rather than recovered by searching addresses. -/
theorem walshFreeMiddle_quadraticRouted {m b : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {w v : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val) :
    ∃ (route : Bits (Charged.Axes (m := p) (walshRoutingGeometry m b)) ≃ₗ[ZMod 2] Bits _)
      (q : Matrix (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b)))
        (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b))) (ZMod 2)),
      ∀ h y x, oneRow (((walshFreeKernelFactors p f).middle j w v).eval h) y x =
        if freeBridgeRoute route.toEquiv y = x then freeBridgeSign (freePhaseEval q) y else 0 :=
  selected_middle_routed (walshRoutingGeometry m b) f _ j hw hv

theorem walshFreeMiddle_linearRouted {m b : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {w v : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val) :
    ∃ (route : Bits (Charged.Axes (m := p) (walshRoutingGeometry m b)) ≃ₗ[ZMod 2] Bits _)
      (phase : Bits _ → ZMod 2),
      ∀ h y x, oneRow (((walshFreeKernelFactors p f).middle j w v).eval h) y x =
        if freeBridgeRoute route.toEquiv y = x then freeBridgeSign phase y else 0 := by
  obtain ⟨r,q,h⟩ := walshFreeMiddle_quadraticRouted p f j hw hv
  exact ⟨r,freePhaseEval q,h⟩

/-- Compatibility with the original unstructured route consumer. -/
theorem walshFreeMiddle_routed {m b : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {w v : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val) :
    ∃ (route : Bits (Charged.Axes (m := p) (walshRoutingGeometry m b)) ≃ Bits _)
      (phase : Bits _ → ZMod 2),
      ∀ h y x, oneRow (((walshFreeKernelFactors p f).middle j w v).eval h) y x =
        if freeBridgeRoute route y = x then freeBridgeSign phase y else 0 := by
  obtain ⟨r, φ, hr⟩ := walshFreeMiddle_linearRouted p f j hw hv
  exact ⟨r.toEquiv, φ, hr⟩

#print axioms walshFreeMiddle_quadraticRouted
#print axioms walshFreeMiddle_linearRouted
#print axioms walshFreeMiddle_routed
end
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
