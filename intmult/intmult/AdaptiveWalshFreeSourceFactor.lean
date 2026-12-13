/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeLiveTransforms
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshKernelAddress

namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass KernelPass.Rect.Binary KernelNormalization
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private sourceM sourceReal targetM targetReal from OAI.Computability.NearSquareRoot.KernelPassFreeGeometry
open private readChart Residual from OAI.Computability.NearSquareRoot.KernelPassEndpoints
open private pairBits pair_dot from OAI.Computability.NearSquareRoot.KernelPassEndpointPair
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 1500000

private def columnWord {A : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) : KernelColumn.Word A :=
  KernelColumn.compile e.toLinearMap.toMatrix' (by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply LinearMap.isUnit_toMatrix'_iff.mpr
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, by ext; simp, by ext; simp⟩, rfl⟩)

private theorem columnWord_spec {A : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) :
    Implements (reindexWord (columnWord e)) (pushAddress e) := by
  have h := implements_reindexWord (columnWord e)
  have he : KernelColumn.wordMatrix (columnWord e) = e.toLinearMap.toMatrix' :=
    KernelColumn.wordMatrix_compile _ _
  rw [he] at h
  simpa only [show e.toLinearMap.toMatrix'.mulVec = ⇑e from funext (fun x => LinearMap.toMatrix'_mulVec _ _)] using h

/-- Source instruction spine, in matrix order (the rightmost instruction runs first). -/
inductive SourceOp (A : ℕ)
  | xor : Fin A × Fin A → SourceOp A
  | sign : (Bits A → ZMod 2) → SourceOp A
  | child : Fin A → SourceOp A

def SourceOp.plan {A : ℕ} : SourceOp A → Plan A 1 1
  | .xor g => .xor g
  | .sign φ => signPass φ
  | .child a => .child a

def sourcePlan {A : ℕ} (xs : List (SourceOp A)) : Plan A 1 1 :=
  xs.foldr (fun op tail => .seq op.plan tail) identity

def sourceAxes {A : ℕ} (xs : List (SourceOp A)) : List (Fin A) :=
  xs.reverse.filterMap fun op => match op with | .child a => some a | _ => none

private theorem sourcePlan_append {A : ℕ} (xs ys : List (SourceOp A)) (h : ℕ) :
    oneRow ((sourcePlan (xs ++ ys)).eval h) =
      oneRow ((sourcePlan xs).eval h) * oneRow ((sourcePlan ys).eval h) := by
  induction xs with
  | nil =>
    have he : oneRow ((identity (A := A)).eval h) = 1 := by
      ext y x
      change (if x = y then value (1,0) else 0) = _
      simp [value, Matrix.one_apply, eq_comm]
    simp [sourcePlan, he]
  | cons x xs ih =>
    simp only [List.cons_append, sourcePlan, List.foldr_cons, Plan.eval, oneRow_mul] at ih ⊢
    rw [ih, Matrix.mul_assoc]

private def basisChart {A j : ℕ} {R : Type} [AddCommGroup R] [Module (ZMod 2) R]
    [Module.Finite (ZMod 2) R] (e : Bits A ≃ₗ[ZMod 2] Bits j × R) :
    Bits A ≃ₗ[ZMod 2] Bits A :=
  let r := Module.finrank (ZMod 2) R
  let eq : A = j+r := by simpa [r, Module.finrank_prod] using e.finrank_eq
  (e.trans ((LinearEquiv.refl _ _).prodCongr (Module.finBasis (ZMod 2) R).equivFun)).trans
    ((splitBits j r).symm.trans (LinearEquiv.piCongrLeft' _ _ (finCongr eq.symm)))

private def prefixAxes (A j : ℕ) (h : j ≤ A) : List (Fin A) :=
  (List.finRange j).map (fun i => Fin.castLE h i)

private theorem basisChart_spec {A j : ℕ} {R : Type} [AddCommGroup R] [Module (ZMod 2) R]
    [Module.Finite (ZMod 2) R] (e : Bits A ≃ₗ[ZMod 2] Bits j × R)
    (h : j ≤ A) :
    (partialLocal (prefixAxes A j h)).submatrix (basisChart e) (basisChart e) =
      partialChart e e := by
  let r := Module.finrank (ZMod 2) R
  have eq : A = j+r := by simpa [r, Module.finrank_prod] using e.finrank_eq
  subst A
  let b := (Module.finBasis (ZMod 2) R).equivFun
  have nd : (prefixAxes (j+r) j h).Nodup :=
    (List.nodup_finRange j).map (fun _ _ he => Fin.ext (congrArg (fun q : Fin (j+r) => q.val) he))
  rw [partial_tensor _ nd]
  apply Matrix.ext
  intro y x
  change (∏ i, (if i ∈ prefixAxes (j+r) j h then bitWalsh else 1)
    (basisChart e y i) (basisChart e x i)) = _
  rw [Fin.prod_univ_add]
  have hl (i : Fin j) : Fin.castAdd r i ∈ prefixAxes (j+r) j h := by
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hr (i : Fin r) : Fin.natAdd j i ∉ prefixAxes (j+r) j h := by
    intro hi
    obtain ⟨z,_,he⟩ := List.mem_map.mp hi
    have := congrArg Fin.val he
    simp at this
    omega
  have left (z : Bits (j+r)) (i : Fin j) : basisChart e z (Fin.castAdd r i) = (e z).1 i := by
    exact Fin.append_left _ _ i
  have right (z : Bits (j+r)) (i : Fin r) : basisChart e z (Fin.natAdd j i) = b (e z).2 i := by
    simp [basisChart, splitBits, LinearEquiv.piCongrLeft', b]
  simp only [hl, hr, ite_true, ite_false, left, right]
  change axis (e y).1 (e x).1 * (∏ i : Fin r,
    (1 : Matrix (ZMod 2) (ZMod 2) ℂ) (b (e y).2 i) (b (e x).2 i)) = _
  rw [axis_character]
  unfold partialChart
  by_cases he : (e y).2 = (e x).2
  · simp [he, Matrix.one_apply, dotProduct]
  · have hb : b (e y).2 ≠ b (e x).2 := fun hh => he (b.injective hh)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) _ _ = 0), mul_zero, ite_eq_right he]

private theorem chartProduct {A : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) (M : Local A) :
    pushAddress e.symm * (M * pushAddress e) = M.submatrix e e := by
  apply Matrix.ext
  intro y x
  simp only [Matrix.mul_apply, pushAddress, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
      Matrix.submatrix_apply]
  simp [eq_comm, LinearEquiv.eq_symm_apply]

private theorem plan_xors {A : ℕ} (xs : KernelColumn.Word A) :
    sourcePlan (xs.map SourceOp.xor) = reindexWord xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih => exact congrArg (Plan.seq (.xor g)) ih

private theorem plan_children {A : ℕ} (xs : List (Fin A)) :
    sourcePlan (xs.map SourceOp.child) = fullConversion xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih => exact congrArg (Plan.seq (.child g)) ih

private theorem sourcePlan_append_implements {A : ℕ} {xs ys : List (SourceOp A)} {M N : Local A}
    (hs : Implements (sourcePlan xs) M) (ht : Implements (sourcePlan ys) N) :
    Implements (sourcePlan (xs ++ ys)) (M * N) := by
  intro h
  rw [sourcePlan_append, Matrix.map_mul, hs h, ht h, lift_mul]

private theorem sourcePlan_sign {A : ℕ} (φ : Bits A → ZMod 2) :
    Implements (sourcePlan [.sign φ]) (diagonal (fun x => character (φ x))) := by
  simpa only [sourcePlan, List.foldr_cons, List.foldr_nil, SourceOp.plan, mul_one] using (implements_sign φ).seq (implements_identity (A := A))

section
variable {A : ℕ} {J U E : Type} [Fintype J] [Fintype U] [AddCommGroup E]
  [Module (ZMod 2) E] [Module.Finite (ZMod 2) E]
  {u v : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)} {H : Submodule (ZMod 2) E}
  (P : AuxiliarySlice u H) (Q : AuxiliarySlice v H) [Fintype P.C] [Fintype Q.C]
  (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2)

set_option synthInstance.maxSize 512 in
private theorem sourceChart_eq :
    let c := readChart (J := J) P Q e
    let j := Module.finrank (ZMod 2) H
    let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
    let φ := fun x => -↑((1 : (ZMod 2)ˣ)⁻¹) *
      endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) H).equivFun
        (J := J) (C := Fin 1) (c x)
    (((2 : ℂ)⁻¹ ^ j • primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 P Q).submatrix e e) =
      partialChart d d * diagonal (fun x => character (φ x)) := by
  intro c j d φ
  apply Matrix.ext
  intro y x
  let F := endpointPartial
    (endpointPairFourier (f := 1) (h := j) binaryRoot (1 : (ZMod 2)ˣ)) (Residual (J := J) P Q)
  let D := diagonal (fun t => character (-(↑((1 : (ZMod 2)ˣ)⁻¹) : ZMod 2) *
        endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) H).equivFun
          (J := J) (C := Fin 1) t))
  let l := endpointLabelFinChart (C := Fin 1) (J := J) P Q
  have hs : primeSourceEndpoint (f := 1) (J := J) binaryRoot (1 : (ZMod 2)ˣ) P Q =
      reindex l l (F * D) := rfl
  rw [hs]
  change (2 : ℂ)⁻¹ ^ j * (F * D) (c y) (c x) = _
  simp only [D, mul_diagonal, ← mul_assoc]
  change _ * character (φ x) = _ * character (φ x)
  congr 1
  unfold F partialChart endpointPartial
  change _ = @ite ℂ ((c y).2 = (c x).2) (Classical.propDecidable _) 
    ((SynchronizedPair.w : ℂ)^(j+j) * character (pairBits j (c y).1 ⬝ᵥ pairBits j (c x).1)) 0
  by_cases hh : (c y).2 = (c x).2
  · simp only [hh, ite_true]
    rw [show (SynchronizedPair.w : ℂ)^(j+j) = (2 : ℂ)⁻¹^j by
      rw [← two_mul, even_child_normalization], pair_dot]
    simp [endpointPairFourier, character]
  · simp [hh, Ne.symm hh]

set_option synthInstance.maxSize 512 in
private theorem targetChart_eq :
    let c := readChart (J := J) P Q e
    let j := Module.finrank (ZMod 2) H
    let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
    let φ := fun x => -↑((1 : (ZMod 2)ˣ)⁻¹) *
      endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) H).equivFun
        (J := J) (C := Fin 1) (c x)
    (((2 : ℂ)⁻¹ ^ j • primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 P Q).submatrix e e) =
      diagonal (fun x => character (φ x)) * partialChart d d := by
  intro c j d φ
  apply Matrix.ext
  intro y x
  let F := endpointPartial
    (endpointPairFourier (f := 1) (h := j) binaryRoot (1 : (ZMod 2)ˣ)) (Residual (J := J) P Q)
  let D := diagonal (fun t => character (-(↑((1 : (ZMod 2)ˣ)⁻¹) : ZMod 2) *
        endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) H).equivFun
          (J := J) (C := Fin 1) t))
  let l := endpointLabelFinChart (C := Fin 1) (J := J) P Q
  have hs : primeTargetEndpoint (f := 1) (J := J) binaryRoot (1 : (ZMod 2)ˣ) P Q =
      reindex l l (D * F) := rfl
  rw [hs]
  change (2 : ℂ)⁻¹ ^ j * (D * F) (c y) (c x) = _
  simp only [D, diagonal_mul]
  rw [mul_left_comm]
  change character (φ y) * _ = character (φ y) * _
  congr 1
  unfold F partialChart endpointPartial
  change _ = @ite ℂ ((c y).2 = (c x).2) (Classical.propDecidable _) 
    ((SynchronizedPair.w : ℂ)^(j+j) * character (pairBits j (c y).1 ⬝ᵥ pairBits j (c x).1)) 0
  by_cases hh : (c y).2 = (c x).2
  · simp only [hh, ite_true]
    rw [show (SynchronizedPair.w : ℂ)^(j+j) = (2 : ℂ)⁻¹^j by
      rw [← two_mul, even_child_normalization], pair_dot]
    simp [endpointPairFourier, character]
  · simp [hh, Ne.symm hh]
end

section Geometry
variable {A L b m : ℕ} (G : BitRoutingGeometry 2 L b) (R : Free L b)
    (e : Bits A ≃ₗ[ZMod 2] G.RowAddress m 1)

/-- The selected source incidence has a chirp followed by a chart change,
its active ordered Walsh axes, and the inverse chart change. -/
def concreteSource {v : Label L b} (hv : v ∈ bitSources R.val) : List (SourceOp A) :=
  let P := G.sourceSlice R.val R.property hv false
  let Q := G.sourceSlice R.val R.property hv true
  let c := readChart P Q e
  let j := Module.finrank (ZMod 2) (G.targetSpan R.val)
  let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
  let f := basisChart d
  let hj : j+j ≤ A := by
    have eq := d.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at eq
    omega
  let phase := fun t => -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) (G.targetSpan R.val)).equivFun
      (J := Fin m) (C := Fin 1) t
  (columnWord f.symm).map SourceOp.xor ++
    (prefixAxes A (j+j) hj).map SourceOp.child ++
    (columnWord f).map SourceOp.xor ++ [.sign (fun x => phase (c x))]

private theorem concreteSource_spec {v : Label L b} (hv : v ∈ bitSources R.val) :
    Implements (sourcePlan (concreteSource G R e hv)) (sourceM G R e hv) := by
  classical
  let P := G.sourceSlice R.val R.property hv false
  let Q := G.sourceSlice R.val R.property hv true
  let c := readChart P Q e
  let j := Module.finrank (ZMod 2) (G.targetSpan R.val)
  let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
  let f := basisChart d
  let h : j+j ≤ A := by
    have eq := d.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at eq
    omega
  let φ := fun x => -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) (G.targetSpan R.val)).equivFun
      (J := Fin m) (C := Fin 1) (c x)
  have he : concreteSource G R e hv =
      (columnWord f.symm).map SourceOp.xor ++ (prefixAxes A (j+j) h).map SourceOp.child ++
      (columnWord f).map SourceOp.xor ++ [.sign φ] := rfl
  rw [he]
  have h₁ := columnWord_spec f.symm
  have h₂ := implements_partial (prefixAxes A (j+j) h)
  have h₃ := columnWord_spec f
  rw [← plan_xors] at h₁ h₃
  rw [← plan_children] at h₂
  have h₄ := sourcePlan_append_implements
    (sourcePlan_append_implements (sourcePlan_append_implements h₁ h₂) h₃) (sourcePlan_sign φ)
  rw [Matrix.mul_assoc (pushAddress f.symm), chartProduct, basisChart_spec] at h₄
  have goalEq : sourceM G R e hv = partialChart d d * diagonal (fun x => character (φ x)) :=
    sourceChart_eq (J := Fin m) P Q e
  rw [goalEq]
  exact h₄

/-- Use the concrete factor for an incidence and the empty program otherwise. -/
def generatedSource {m b : ℕ} (p₀ : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (v : BitLabel (2*m) b) : List (SourceOp (Charged.Axes (m := p₀) (walshRoutingGeometry m b))) :=
  if hv : v ∈ bitSources f.val then
    concreteSource (walshRoutingGeometry m b) f (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv
  else []

/-- The concrete instruction list implements the *existing* generated factor;
no equality of the two syntax trees is needed. -/
theorem generatedSource_eval {m b : ℕ} (p₀ : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (v : BitLabel (2*m) b) (h : ℕ) :
    oneRow ((sourcePlan (generatedSource p₀ f v)).eval h) =
      oneRow (((walshFreeKernelFactors p₀ f).source v).eval h) := by
  classical
  by_cases hv : v ∈ bitSources f.val
  · simp only [generatedSource, walshFreeKernelFactors, freeGeometry, dite_eq_left hv]
    have he := concreteSource_spec (walshRoutingGeometry m b) f
      (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv h
    rw [← ((sourceReal (walshRoutingGeometry m b) f
      (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv).choose_spec.2 h)] at he
    apply Matrix.ext
    intro a z
    exact Rat.cast_injective (congrFun (congrFun he a) z : _ = (_ : ℂ))
  · simp only [generatedSource, walshFreeKernelFactors, freeGeometry, dite_eq_right hv, sourcePlan, List.foldr_nil]

/-- The factor acts independently on each leading row and each trailing
spectator. This matrix identity does not yet identify physical child slots. -/
theorem generatedSource_rows {m b : ℕ} (p₀ : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (v : BitLabel (2*m) b) (h : ℕ) {G T : Type}
    (x : G → T → Addr (Charged.Axes (m := p₀) (walshRoutingGeometry m b)) h → ℚ)
    (g : G) (t : T) :
    oneRow ((sourcePlan (generatedSource p₀ f v)).eval h) *ᵥ x g t =
      oneRow (((walshFreeKernelFactors p₀ f).source v).eval h) *ᵥ x g t := by
  rw [generatedSource_eval]

/-- The selected target incidence puts the chirp after the inverse chart change. -/
def concreteTarget {v : Label L b} (hv : v ∈ bitTargets R.val) : List (SourceOp A) :=
  let P := G.targetSlice R.val hv false
  let Q := G.targetSlice R.val hv true
  let c := readChart P Q e
  let j := Module.finrank (ZMod 2) (((G.targetSpan R.val).orthogonalBilin G.form))
  let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
  let f := basisChart d
  let hj : j+j ≤ A := by
    have eq := d.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at eq
    omega
  let phase := fun t => -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) (((G.targetSpan R.val).orthogonalBilin G.form))).equivFun
      (J := Fin m) (C := Fin 1) t
  [.sign (fun x => phase (c x))] ++ ((columnWord f.symm).map SourceOp.xor ++
    (prefixAxes A (j+j) hj).map SourceOp.child ++
    (columnWord f).map SourceOp.xor)

private theorem concreteTarget_spec {v : Label L b} (hv : v ∈ bitTargets R.val) :
    Implements (sourcePlan (concreteTarget G R e hv)) (targetM G R e hv) := by
  classical
  let P := G.targetSlice R.val hv false
  let Q := G.targetSlice R.val hv true
  let c := readChart P Q e
  let j := Module.finrank (ZMod 2) (((G.targetSpan R.val).orthogonalBilin G.form))
  let d := c.trans ((pairBits j).prodCongr (LinearEquiv.refl _ _))
  let f := basisChart d
  let h : j+j ≤ A := by
    have eq := d.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at eq
    omega
  let φ := fun x => -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux P Q (Module.finBasis (ZMod 2) (((G.targetSpan R.val).orthogonalBilin G.form))).equivFun
      (J := Fin m) (C := Fin 1) (c x)
  have he : concreteTarget G R e hv =
      [.sign φ] ++ ((columnWord f.symm).map SourceOp.xor ++ (prefixAxes A (j+j) h).map SourceOp.child ++
      (columnWord f).map SourceOp.xor) := rfl
  rw [he]
  have h₁ := columnWord_spec f.symm
  have h₂ := implements_partial (prefixAxes A (j+j) h)
  have h₃ := columnWord_spec f
  rw [← plan_xors] at h₁ h₃
  rw [← plan_children] at h₂
  have h₄ := sourcePlan_append_implements (sourcePlan_append_implements h₁ h₂) h₃
  rw [Matrix.mul_assoc (pushAddress f.symm), chartProduct, basisChart_spec] at h₄
  have goalEq : targetM G R e hv = diagonal (fun x => character (φ x)) * partialChart d d :=
    targetChart_eq (J := Fin m) P Q e
  rw [goalEq]
  exact sourcePlan_append_implements (sourcePlan_sign φ) h₄

/-- Use the concrete factor for an incidence and the empty program otherwise. -/
def generatedTarget {m b : ℕ} (p₀ : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (v : BitLabel (2*m) b) : List (SourceOp (Charged.Axes (m := p₀) (walshRoutingGeometry m b))) :=
  if hv : v ∈ bitTargets f.val then
    concreteTarget (walshRoutingGeometry m b) f (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv
  else []

/-- The concrete instruction list implements the *existing* generated factor;
no equality of the two syntax trees is needed. -/
theorem generatedTarget_eval {m b : ℕ} (p₀ : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (v : BitLabel (2*m) b) (h : ℕ) :
    oneRow ((sourcePlan (generatedTarget p₀ f v)).eval h) =
      oneRow (((walshFreeKernelFactors p₀ f).target v).eval h) := by
  classical
  by_cases hv : v ∈ bitTargets f.val
  · simp only [generatedTarget, walshFreeKernelFactors, freeGeometry, dite_eq_left hv]
    have he := concreteTarget_spec (walshRoutingGeometry m b) f
      (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv h
    rw [← ((targetReal (walshRoutingGeometry m b) f
      (BinaryQuery.physical (p₀+1) ((walshRoutingGeometry m b).D-1)) hv).choose_spec.2 h)] at he
    apply Matrix.ext
    intro a z
    exact Rat.cast_injective (congrFun (congrFun he a) z : _ = (_ : ℂ))
  · simp only [generatedTarget, walshFreeKernelFactors, freeGeometry, dite_eq_right hv, sourcePlan, List.foldr_nil]


#print axioms generatedTarget_eval

#print axioms generatedSource_eval
#print axioms generatedSource_rows

end Geometry

section Emit
open WalshGeneratedPhysical PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code
open scoped BigOperators
open private swapTask from AdaptiveWalshGeneratedPhysicalEndpoints
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
variable {k precision : ℕ} {I : Type}

private def xorPerm {A h : ℕ} (g : Fin A × Fin A) : Equiv.Perm (Addr A h) :=
  let inv : Function.Involutive (fun z : Addr A h => xorColumn g ∘ z) := by
    intro z
    funext c j t
    by_cases h : g.1 ≠ g.2 ∧ j = g.1
    · simp [xorColumn, h, h.1.symm, add_assoc, ZModModule.add_self]
    · simp [xorColumn, h]
  ⟨_, _, inv, inv⟩

private def localCopy {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass 1 x :=
  ⟨_, _, _, .basic (.copy (fun _ => σ) (swapTask x σ))⟩

@[simp] private theorem localCopy_action {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (i : I) (v : Vector n) (j : Fin n) :
    (localCopy σ x).action i v j = v (σ j) := by
  simp [localCopy, Pass.action, WalshOpenPiece.segment, WalshPieceProg.segment, exactInterval,
    walshArrayOperator_apply, WalshArrayEntry.eval]

private def rolePerm (k : ℕ) (s : Shape) (hl : 0 < s.level)
    (r : Fin (W k)) (σ : Equiv.Perm (Addr (A k) (H k s))) : Equiv.Perm (Fin (count (A k) s)) :=
  let C := bankChart k s hl
  C.trans (((Equiv.prodCongrRight (fun i : Fin s.pref =>
      Equiv.prodCongr (if i.val % W k = r.val then σ else Equiv.refl _) (Equiv.refl _)))).trans C.symm)

variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

private abbrev sh := (agenda mask).get j
private abbrev Bank := WalshPieceState (fun _ : I => precision) (fun _ => count (A k) (sh mask j))

def projectionSlot {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) : Fin (count (A k) s) :=
  ⟨ordinal hl g t w b z, ordinal_lt hl hd g t w b z⟩

theorem bankChart_slot {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    ∃ a : Fin s.pref, a.val = g.val * W k + (role w b).val ∧
      bankChart k s hl (projectionSlot hl hd g t w b z) = (a,z,t) := by
  have ha : g.val * W k + (role w b).val < s.pref := by
    rw [← groups_mul hl hd]
    simpa [Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (g,role w b)).isLt
  refine ⟨⟨_,ha⟩,rfl,?_⟩
  have he : projectionSlot hl hd g t w b z = finProdFinEquiv (⟨_,ha⟩, cell k s hl (z,t)) := by
    apply Fin.ext
    change (g.val * W k + (role w b).val) * PhysicalWalshNode.inner (A k) s +
      (cell k s hl (z,t)).val = (cell k s hl (z,t)).val +
      PhysicalWalshNode.inner (A k) s * (g.val * W k + (role w b).val)
    ac_rfl
  rw [he]
  change (Equiv.prodCongr (Equiv.refl _) (cell k s hl).symm)
    (finProdFinEquiv.symm (finProdFinEquiv ((⟨_,ha⟩ : Fin s.pref), cell k s hl (z,t)))) = _
  rw [Equiv.symm_apply_apply]
  change ((⟨_,ha⟩ : Fin s.pref), (cell k s hl).symm (cell k s hl (z,t))) = _
  rw [Equiv.symm_apply_apply]

private theorem rolePerm_slot {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s))
    (σ : Equiv.Perm (Addr (A k) (H k s))) :
    rolePerm k s hl (role w b) σ (projectionSlot hl hd g t w b z) =
      projectionSlot hl hd g t w b (σ z) := by
  obtain ⟨a,ha,he⟩ := bankChart_slot hl hd g t w b z
  obtain ⟨a',ha',he'⟩ := bankChart_slot hl hd g t w b (σ z)
  have h : a = a' := Fin.ext (ha.trans ha'.symm)
  subst a'
  apply (bankChart k s hl).injective
  simp only [rolePerm, Equiv.trans_apply, he, Equiv.prodCongrRight_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.apply_symm_apply, he', Prod.mk.injEq, true_and]
  rw [ha, Nat.mul_comm g.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (role w b).isLt, ite_eq_left rfl]
  exact ⟨rfl, trivial⟩

private def emitOp (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (op : SourceOp (A k)) (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  let hl : 0 < (sh mask j).level := by omega
  match op with
  | .xor g => localCopy (rolePerm k _ hl (role w b) (xorPerm g)) x
  | .sign φ => mac 1 x (fun a =>
      let c := bankChart k _ hl a
      if c.1.val % W k = (role w b).val then
        value ((if (∑ t, (φ (letterAt (c.2.1 t) 0) + φ (letterAt (c.2.1 t) 1))) = 0
          then (1,0) else (-1,0)) : Coefficient) - 1
      else 0) id id
  | .child a => scheduledPhysicalChild mask j hs a w b x

private theorem emitOp_local_action (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j)
    (i : I) (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    (∀ a, (emitOp mask j hs w b (.xor a) x).action i v (slot z) =
      v (slot (xorColumn a ∘ z))) ∧
    (∀ φ, (emitOp mask j hs w b (.sign φ) x).action i v (slot z) =
      (value (if (∑ c, (φ (letterAt (z c) 0) + φ (letterAt (z c) 1))) = 0
        then (1,0) else (-1,0)) : ℂ) * v (slot z)) := by
  intro hl slot
  constructor
  · intro a
    rw [emitOp, localCopy_action]
    exact congrArg (fun r => v r) (rolePerm_slot hl (geometry mask j).2.2 g t w b z (xorPerm a))
  · intro φ
    obtain ⟨a,ha,he⟩ := bankChart_slot hl (geometry mask j).2.2 g t w b z
    simp only [emitOp, mac_action, id_eq]
    rw [show bankChart k _ hl (slot z) = (a,z,t) from he]
    simp only [ha, Nat.mul_comm g.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (role w b).isLt, ite_true,
      Rat.cast_sub, Rat.cast_one]
    ring

/-- The selected child uses the actual flat ordinal; all four inputs keep
its compact prefix and suffix fixed. This is the child half of the bridge,
before identifying the four ordinals with coordinate replacement in `Addr`. -/
theorem scheduledSourceChild_ordinal (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (axis : Fin (A k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (descend (A k) (W k) axis (sh mask j)).pref)
    (t : Fin (descend (A k) (W k) axis (sh mask j)).suff) (u : Fin 4) :
    let e := physicalEmbedding (sh mask j) hs (geometry mask j).2.2 axis (role w b)
    let slot := fun d : Fin 4 => e (terminalCells _ (finProdFinEquiv (g,t),d))
    let B := (descend (A k) (W k) axis (sh mask j)).suff
    let R := PhysicalWalshNode.inner (A k) (sh mask j)
    (∀ d : Fin 4, (slot d).val =
      (((g.val * 4 + d.val) * B + t.val) / R * W k + (role w b).val) * R +
      ((g.val * 4 + d.val) * B + t.val) % R) ∧
    (emitOp mask j hs w b (.child axis) x).action i v (slot u) =
      ∑ d : Fin 4, (pairEntry (PhysicalWalshBase.bits u) (PhysicalWalshBase.bits d) : ℂ) * v (slot d) := by
  exact ⟨fun d => physicalEmbedding_val _ hs (geometry mask j).2.2 axis (role w b) g t d,
    physicalChild_action _ hs (geometry mask j).2.2 axis (role w b) x i v (finProdFinEquiv (g,t)) u⟩

/-- Natural radix digits are low-bit first, whereas the address is MSB first. -/
private def sourceBits (d : Fin 4) (b : Fin 2) : ZMod 2 :=
  PhysicalWalshBase.bits d b.rev

private theorem sourceBits_test (d : Fin 4) (b : Fin 2) :
    d.val.testBit (1-b.val) = decide (sourceBits d b = 1) := by
  revert d b
  decide

private theorem sourceBits_pair (u d : Fin 4) :
    pairEntry (sourceBits u) (sourceBits d) =
      pairEntry (PhysicalWalshBase.bits u) (PhysicalWalshBase.bits d) := by
  change (if PhysicalWalshBase.bits u 1 * PhysicalWalshBase.bits d 1 +
      PhysicalWalshBase.bits u 0 * PhysicalWalshBase.bits d 0 = 0 then _ else _) = _
  rw [add_comm]
  rfl

private def replaceAxis {a : ℕ} (z : Addr a 1) (axis : Fin a) (d : Fin 4) : Addr a 1 :=
  fun c => Function.update (z c) axis (sourceBits d)

open FlatWalshKernel KernelScaleLayout in
private theorem rank_replace {a : ℕ} (z : Addr (a+1) 1) (axis : Fin (a+1)) (d : Fin 4) :
    let n := (KernelScaleLayout.rank z).val
    let L := 2 ^ ((a-axis.val)*2)
    (KernelScaleLayout.rank (replaceAxis z axis d)).val = (n / (L*4) * 4 + d.val) * L + n % L := by
  intro n L
  let e := (a-axis.val)*2
  have hL : 0 < L := Nat.two_pow_pos _
  have hr : ∀ j : Fin (a+1), ∀ b : Fin 2,
      (slots a 1 (j,0,b)).val = (a-j.val)*2 + (1-b.val) := by
    intro j b
    have hj := j.isLt
    have hb := b.isLt
    simp [slots, Fin.rev, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    omega
  have htest (b : Fin 4) (p : ℕ) :
      ((n/(L*4)*4 + b.val)*L + n%L).testBit p =
      if p < e then (n%L).testBit p else
        if p-e < 2 then b.val.testBit (p-e) else (n/(L*4)).testBit (p-e-2) := by
    rw [Nat.mul_comm _ L, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ hL)]
    split
    · rfl
    · rw [Nat.mul_comm _ 4, Nat.testBit_two_pow_mul_add (i := 2) _ b.isLt]
  let u : Fin 4 := ⟨n/L%4, Nat.mod_lt _ (by decide)⟩
  have hn : (n/(L*4)*4+u.val)*L+n%L = n := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ 4, Nat.add_comm _ u.val]
    change (n/L%4+4*(n/L/4))*L+n%L = n
    rw [Nat.mod_add_div, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < (a+1)*(2*1)
  · obtain ⟨⟨j,c,b⟩,hj⟩ := (slots a 1).surjective ⟨p,hp⟩
    have hc : c = 0 := Subsingleton.elim ..
    subst c
    have hv := congrArg Fin.val hj
    change (slots a 1 (j,0,b)).val = p at hv
    rw [← hv, testBit_rank, hv, htest]
    by_cases ha : j = axis
    · subst j
      have hpb : p = e + (1-b.val) := hv.symm.trans (hr axis b)
      simp only [replaceAxis, Function.update_self]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show p-e = 1-b.val by omega, sourceBits_test]
    · have hout : p < e ∨ e+2 ≤ p := by
        have hj := j.isLt
        have hx := axis.isLt
        have hb := b.isLt
        have := (hr j b).symm.trans hv
        dsimp [e]
        by_contra! he
        apply ha
        apply Fin.ext
        omega
      simp only [replaceAxis, Function.update_of_ne ha]
      rw [← testBit_rank, hv]
      change n.testBit p = _
      rw [show n.testBit p = _ from (congrArg (fun m : ℕ => m.testBit p) hn.symm).trans (htest u p)]
      rcases hout with h | h
      · simp only [ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hpow : L*4 * 2^(axis.val*2) = 2^((a+1)*(2*1)) := by
      change 2^e * 2^2 * 2^(axis.val*2) = _
      rw [← pow_add, ← pow_add]
      congr 1
      have := axis.isLt
      dsimp [e]
      omega
    have hb := (KernelScaleLayout.rank z).isLt
    have hn' : n/(L*4) < 2^(axis.val*2) := Nat.div_lt_of_lt_mul (hpow ▸ hb)
    have hd : (n/(L*4)*4+d.val)*L+n%L < 2^((a+1)*(2*1)) := by
      rw [← hpow]
      have hd := d.isLt
      have hm := Nat.mod_lt n hL
      calc
        _ < (n/(L*4)*4+d.val+1)*L := by rw [Nat.add_mul _ 1, Nat.one_mul]; omega
        _ ≤ (2^(axis.val*2)*4)*L := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    rw [Nat.testBit_lt_two_pow ((KernelScaleLayout.rank (replaceAxis z axis d)).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem active_replace (hs : (sh mask j).level = 1)
    (z : Addr (A k) (H k (sh mask j))) (axis : Fin (A k)) (d : Fin 4) :
    let L := 2^((A k-1-axis.val)*2)
    let n := (active k (sh mask j) z).val
    (active k (sh mask j) (fun c => Function.update (z c) axis (sourceBits d))).val =
      (n/(L*4)*4+d.val)*L+n%L := by
  have helper (a h : ℕ) (ha : 0 < a) (hh : h = 1) (z : Addr a h) (axis : Fin a) :
      let q := fun x : Addr a h => (KernelScaleLayout.rank ((Equiv.cast
        (congrArg (fun a => Addr a h) (Nat.sub_add_cancel ha).symm)) x)).val
      let L := 2^((a-1-axis.val)*2)
      q (fun c => Function.update (z c) axis (sourceBits d)) =
        (q z/(L*4)*4+d.val)*L+q z%L := by
    subst h
    cases a with
    | zero => omega
    | succ a => exact rank_replace z axis d
  have hh : H k (sh mask j) = 1 := by
    change A k ^ ((sh mask j).level - 1) = 1
    rw [hs]; exact pow_zero _
  exact helper _ _ (arity_pos k) hh z axis

private theorem sourceBits_encode (v : Fin 2 → ZMod 2) :
    sourceBits (finFunctionFinEquiv (m := 2) (n := 2) (fun b => v b.rev)) = v := by
  funext b
  change finFunctionFinEquiv.symm (finFunctionFinEquiv (fun b : Fin 2 => (show Fin 2 from v b.rev))) b.rev = _
  exact (congrFun ((finFunctionFinEquiv (m := 2) (n := 2)).symm_apply_apply
    (show Fin 2 → Fin 2 from fun b => v b.rev)) b.rev).trans (by rw [Fin.rev_rev])

private theorem sourceBits_width {h : ℕ} (hh : h = 1) (v : Fin h → Fin 2 → ZMod 2) :
    ∃ u : Fin 4, ∀ c, v c = sourceBits u := by
  subst h
  refine ⟨finFunctionFinEquiv (m := 2) (n := 2) (fun b => v 0 b.rev), ?_⟩
  intro c
  rw [show c = 0 from Subsingleton.elim .., sourceBits_encode]

private theorem source_repartition (n L P F g t d : ℕ) :
    ((g*P+n/(L*4))*4+d)*(L*F)+(n%L*F+t) =
      (((n/(L*4)*4+d)*L+n%L)*F+t) + (P*4*L*F)*g := by ring

private theorem source_insert_role (R W g b C : ℕ) (hC : C < R) :
    ((C+R*g)/R*W+b)*R+(C+R*g)%R = (g*W+b)*R+C := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hC), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hC, Nat.mod_eq_of_lt hC, Nat.zero_add]

private theorem sourceSlot_replace (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (axis : Fin (A k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let s := sh mask j
    let hl : 0 < s.level := by exact hs.symm ▸ Nat.zero_lt_one
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    ∃ u : Fin 4, (∀ c, z c axis = sourceBits u) ∧
      (emitOp mask j hs w b (.child axis) x).action i v (slot z) =
        ∑ d : Fin 4, (pairEntry (sourceBits u) (sourceBits d) : ℂ) *
          v (slot (fun c => Function.update (z c) axis (sourceBits d))) := by
  intro s hl slot
  let L := 2^((A k-1-axis.val)*2)
  let P := 2^(axis.val*2)
  let n := (active k s z).val
  have hs' : s.level = 1 := hs
  have hh : H k s = 1 := by change A k ^ (s.level - 1) = 1; rw [hs']; exact pow_zero _
  have hp : L*4*P = 2^(A k*2) := by
    change 2^((A k-1-axis.val)*2) * 2^2 * 2^(axis.val*2) = _
    rw [← pow_add, ← pow_add]
    congr 1
    have := axis.isLt
    omega
  have hn : n < L*4*P := by
    rw [hp, ← show A k*(2*H k s) = A k*2 by rw [hh]]
    exact (active k s z).isLt
  have hnP : n/(L*4) < P := Nat.div_lt_of_lt_mul hn
  have hL : 0 < L := Nat.two_pow_pos _
  have hP : 0 < P := Nat.two_pow_pos _
  have hps : (descend (A k) (W k) axis s).pref = groups (W k) s * P := by
    simp only [descend, grow, hs', Nat.reduceSub, pow_zero, Nat.mul_one]; rfl
  have hss : (descend (A k) (W k) axis s).suff = L * s.suff := by
    simp only [descend, grow, hs', Nat.reduceSub, pow_zero, Nat.mul_one]; rfl
  have hR : PhysicalWalshNode.inner (A k) s = P*4*L*s.suff := by
    rw [PhysicalWalshNode.inner, show grow (A k) s.level = A k*2 by simp [grow,hs',Nat.mul_comm], ← hp]
    ac_rfl
  let G : Fin (descend (A k) (W k) axis s).pref := ⟨g.val*P+n/(L*4), by
    rw [hps]; exact (Nat.add_lt_add_left hnP _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ g.isLt)⟩
  let T : Fin (descend (A k) (W k) axis s).suff := ⟨n%L*s.suff+t.val, by
    rw [hss]; exact (Nat.add_lt_add_left t.isLt _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hL))⟩
  have hu : ∃ u : Fin 4, ∀ c, z c axis = sourceBits u :=
    sourceBits_width hh (fun c => z c axis)
  obtain ⟨u,hu⟩ := hu
  have hr (d : Fin 4) :
      (physicalEmbedding s hs (geometry mask j).2.2 axis (role w b)
        (terminalCells _ (finProdFinEquiv (G,T),d))) =
      slot (fun c => Function.update (z c) axis (sourceBits d)) := by
    apply Fin.ext
    rw [(scheduledSourceChild_ordinal mask j hs w b axis x i v G T u).1 d]
    let zd : Addr (A k) (H k s) := fun c => Function.update (z c) axis (sourceBits d)
    let R := PhysicalWalshNode.inner (A k) s
    let C := (cell k s hl (zd,t)).val
    have hc : C < R := (cell k s hl (zd,t)).isLt
    have hC : C = ((n/(L*4)*4+d.val)*L+n%L)*s.suff+t.val :=
      (cell_val k s hl zd t).trans (congrArg (fun v : ℕ => v*s.suff+t.val)
        (active_replace mask j hs z axis d))
    have hrepr : (G.val*4+d.val)*(descend (A k) (W k) axis s).suff+T.val = C + R*g.val :=
      calc
        _ = ((g.val*P+n/(L*4))*4+d.val)*(L*s.suff)+(n%L*s.suff+t.val) :=
          congrArg (fun B => ((g.val*P+n/(L*4))*4+d.val)*B+(n%L*s.suff+t.val)) hss
        _ = _ := (source_repartition n L P s.suff g.val t.val d.val).trans
          (congrArg₂ (· + ·) hC.symm (congrArg (fun r => r*g.val) hR.symm))
    exact (congrArg (fun m => (m/R*W k+(role w b).val)*R+m%R) hrepr).trans
      (source_insert_role R (W k) g.val (role w b).val C hc)

  refine ⟨u,hu,?_⟩
  have hz : (fun c => Function.update (z c) axis (sourceBits u)) = z := by
    funext c a
    by_cases ha : a = axis
    · subst a; simp [hu]
    · simp [Function.update_of_ne ha]
  have h := (scheduledSourceChild_ordinal mask j hs w b axis x i v G T u).2
  let E := fun d : Fin 4 => physicalEmbedding s hs (geometry mask j).2.2 axis (role w b)
    (terminalCells _ (finProdFinEquiv (G,T),d))
  let F := fun d : Fin 4 => slot (fun c => Function.update (z c) axis (sourceBits d))
  have hEF : E = F := funext hr
  change (emitOp mask j hs w b (.child axis) x).action i v (E u) =
    ∑ d : Fin 4, (pairEntry (PhysicalWalshBase.bits u) (PhysicalWalshBase.bits d) : ℂ) * v (E d) at h
  rw [hEF] at h
  have hFu : F u = slot z := congrArg slot hz
  rw [hFu] at h
  simpa only [sourceBits_pair] using h

private def emitOps (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) : (ops : List (SourceOp (A k))) →
    (x : Bank (I := I) (precision := precision) mask j) → Pass 1 x
  | [], x => localCopy (Equiv.refl _) x
  | q :: qs, x =>
    let t := emitOps hs w b qs x
    t.thenDo (emitOp mask j hs w b q t.out)

def complexPlan {a : ℕ} (h : ℕ) (p : Plan a 1 1) : Matrix (Addr a h) (Addr a h) ℂ :=
  (oneRow (p.eval h)).map (Rat.castHom ℂ)

private theorem complexPlan_seq {a : ℕ} (h : ℕ) (p q : Plan a 1 1) :
    complexPlan h (.seq p q) = complexPlan h p * complexPlan h q := by
  simp only [complexPlan, Plan.eval, oneRow_mul]
  exact Matrix.map_mul (f := Rat.castHom ℂ)

private theorem sourceChild_sum {a h : ℕ} (hh : h = 1) (axis : Fin a)
    (z : Addr a h) (u : Fin 4) (hu : ∀ c, z c axis = sourceBits u) (v : Addr a h → ℂ) :
    (complexPlan h (.child axis) *ᵥ v) z =
      ∑ d : Fin 4, (pairEntry (sourceBits u) (sourceBits d) : ℂ) *
        v (fun c => Function.update (z c) axis (sourceBits d)) := by
  subst h
  let f : Fin 4 → Addr a 1 := replaceAxis z axis
  have hf : Function.Injective f := by
    intro d e he
    apply (finFunctionFinEquiv (m := 2) (n := 2)).symm.injective
    funext b
    have he' := congrFun (congrFun (congrFun he 0) axis) b.rev
    change (finFunctionFinEquiv (m := 2) (n := 2)).symm d b =
      (finFunctionFinEquiv (m := 2) (n := 2)).symm e b
    change Function.update (z 0) axis (sourceBits d) axis b.rev =
      Function.update (z 0) axis (sourceBits e) axis b.rev at he'
    simp only [Function.update_self] at he'
    have e' : sourceBits d b.rev = sourceBits e b.rev := he'
    rw [sourceBits, sourceBits, Fin.rev_rev] at e'
    exact e'
  rw [Matrix.mulVec, dotProduct]
  calc
    _ = ∑ w ∈ Finset.univ.image f, complexPlan 1 (.child axis) z w * v w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have off : ¬ ∀ b ≠ axis, w 0 b = z 0 b := by
        intro he
        apply hw
        refine Finset.mem_image.mpr ⟨finFunctionFinEquiv (m := 2) (n := 2) (fun b => w 0 axis b.rev), Finset.mem_univ _, ?_⟩
        funext c b
        have : c = 0 := Subsingleton.elim ..
        subst c
        by_cases hb : b = axis
        · subst b
          exact (Function.update_self ..).trans (sourceBits_encode (w 0 axis))
        · exact (Function.update_of_ne hb ..).trans (he b hb).symm
      change ((∏ c : Fin 1, childEntry axis (z c) (w c) : ℚ) : ℂ) * v w = 0
      simp [childEntry, off]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ he => hf he)]
      apply Finset.sum_congr rfl
      intro d _
      change ((∏ c : Fin 1, childEntry axis (z c) (f d c) : ℚ) : ℂ) * v (f d) = _
      have hon : ∀ b ≠ axis, f d 0 b = z 0 b := fun b hb => Function.update_of_ne hb ..
      rw [Fin.prod_univ_one, childEntry, ite_eq_left hon]
      simp only [f, replaceAxis, Function.update_self, hu]
      rfl

private theorem emitOp_projected (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (op : SourceOp (A k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    (emitOp mask j hs w b op x).action i v (slot z) =
      (complexPlan _ op.plan *ᵥ (v ∘ slot)) z := by
  intro hl slot
  have ha := emitOp_local_action mask j hs w b x i v g t z
  cases op with
  | xor a =>
    rw [ha.1 a, Matrix.mulVec, dotProduct]
    have he (r : Addr (A k) (H k (sh mask j))) : z = xorColumn a ∘ r ↔ r = xorColumn a ∘ z := by
      change z = xorPerm a r ↔ r = xorPerm a z
      constructor <;> intro h <;> rw [h] <;> exact ((xorPerm a).symm_apply_apply _).symm
    simp only [complexPlan, SourceOp.plan, oneRow, Plan.eval, Matrix.map_apply, Rat.coe_castHom, he, Function.comp_apply]
    rw [Finset.sum_eq_single (xorColumn a ∘ z)]
    · simp; rfl
    · intro a _ ha; simp [ha]
    · simp
  | sign φ =>
    rw [ha.2 φ, Matrix.mulVec, dotProduct]
    simp only [complexPlan, SourceOp.plan, oneRow, signPass, Plan.eval, Matrix.map_apply, Rat.coe_castHom, Finset.sum_apply, Function.comp_apply]
    rw [Finset.sum_eq_single z]
    · rw [ite_eq_left (show z = z from rfl)]
    · intro a _ ha; simp [ha]
    · simp
  | child axis =>
    obtain ⟨u,hu,he⟩ := sourceSlot_replace mask j hs w b axis x i v g t z
    exact he.trans (sourceChild_sum (by change A k ^ ((sh mask j).level - 1) = 1; rw [hs]; exact pow_zero _) axis z u hu (v ∘ slot)).symm

private theorem emitOps_projected (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    (emitOps mask j hs w b ops x).action i v (slot z) =
      (complexPlan _ (sourcePlan ops) *ᵥ (v ∘ slot)) z := by
  intro hl slot
  induction ops generalizing x z with
  | nil =>
    rw [emitOps, localCopy_action]
    change v (slot z) = _
    simp only [complexPlan, sourcePlan, List.foldr_nil, identity, Matrix.mulVec, dotProduct, oneRow, Plan.eval, Matrix.map_apply, Rat.coe_castHom, Function.comp_apply]
    rw [Finset.sum_eq_single z]
    · simp [KernelPass.value]
    · intro a _ ha; simp [ha]
    · simp
  | cons op ops ih =>
    rw [emitOps, Pass.then_action, emitOp_projected]
    have he : ((emitOps mask j hs w b ops x).action i v) ∘ slot =
        complexPlan _ (sourcePlan ops) *ᵥ (v ∘ slot) := funext (ih x)
    change (complexPlan _ op.plan *ᵥ (((emitOps mask j hs w b ops x).action i v) ∘ slot)) z = _
    rw [he, Matrix.mulVec_mulVec]
    change _ = (complexPlan _ (.seq op.plan (sourcePlan ops)) *ᵥ (v ∘ slot)) z
    rw [complexPlan_seq]

private theorem generatedSource_transport {a a' : ℕ} (e : a = a')
    (ops : List (SourceOp a)) (p : Plan a 1 1) (h : ℕ)
    (he : oneRow ((sourcePlan ops).eval h) = oneRow (p.eval h)) :
    complexPlan h (sourcePlan (ops.map (fun op => cast (congrArg SourceOp e) op))) =
      complexPlan h (cast (congrArg (fun a => Plan a 1 1) e) p) := by
  subst a'
  simpa [complexPlan] using congrArg (fun M : Matrix (Addr a h) (Addr a h) ℚ => M.map (Rat.castHom ℂ)) he

private theorem emitOps_other (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j))) (a : Fin (count (A k) (sh mask j)))
    (ha : (bankChart k _ (show 0 < (sh mask j).level by omega) a).1.val % W k ≠ (role w b).val) :
    (emitOps mask j hs w b ops x).action i v a = v a := by
  induction ops generalizing x with
  | nil => exact localCopy_action _ _ _ _ _
  | cons op ops ih =>
    rw [emitOps, Pass.then_action]
    let y := (emitOps mask j hs w b ops x).out
    let u := (emitOps mask j hs w b ops x).action i v
    refine Eq.trans (show (emitOp mask j hs w b op y).action i u a = u a from ?_) (ih x)
    cases op with
    | xor q =>
      rw [emitOp, localCopy_action]
      apply congrArg (fun q => u q)
      apply (bankChart k _ (show 0 < (sh mask j).level by omega)).injective
      simp only [rolePerm, Equiv.trans_apply, Equiv.apply_symm_apply]
      let C := bankChart k _ (show 0 < (sh mask j).level by omega) a
      change (C.1, ((if C.1.val % W k = (role w b).val then xorPerm q else Equiv.refl _) C.2.1, C.2.2)) = C
      rw [ite_eq_right ha]
      rfl
    | sign φ => simp only [emitOp, mac_action, id_eq, ite_eq_right ha, Rat.cast_zero, zero_mul, zero_add]
    | child axis =>
      apply (physicalChild_other _ hs (geometry mask j).2.2 axis (role w b) y i u a ?_).1
      rintro ⟨d,rfl⟩
      obtain ⟨⟨q,r⟩,rfl⟩ := (terminalCells _).surjective d
      obtain ⟨⟨g,t⟩,rfl⟩ := finProdFinEquiv.surjective q
      apply ha
      change (physicalEmbedding _ hs (geometry mask j).2.2 axis (role w b)
        (terminalCells _ (finProdFinEquiv (g,t),r))).val / PhysicalWalshNode.inner (A k) (sh mask j) % W k = _
      rw [physicalEmbedding_val]
      let R := PhysicalWalshNode.inner (A k) (sh mask j)
      have hR : 0 < R := Nat.mul_pos (Nat.two_pow_pos _) (sh mask j).suff_pos
      generalize (g.val*4+r.val)*(descend (A k) (W k) axis (sh mask j)).suff+t.val = N
      change (((N/R*W k+(role w b).val)*R+N%R)/R)%W k = _
      rw [Nat.mul_comm _ R, Nat.mul_add_div hR, Nat.div_eq_of_lt (Nat.mod_lt N hR), Nat.add_zero,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (role w b).isLt]

private theorem emitOps_calls (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitOps mask j hs w b ops x).code.calls = (sourceAxes ops).map (fun _ => (1,0)) := by
  induction ops with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp [emitOps, Pass.thenDo, WalshOpenPiece.calls, ih, emitOp, sourceAxes,
      List.filterMap_append, localCopy, mac]

private abbrev At (k : ℕ) := FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)

/-- The factor's actual requests, in execution order. -/
def generatedSourceAxes (f : At k) (w : WalshFilmLabel k) : List (Fin (A k)) :=
  sourceAxes ((generatedSource (p k) f w).map (fun op => cast (congrArg SourceOp (axes_eq k)) op))

/-- Emit one complete generated source factor on the chosen physical role. -/
def emitGeneratedSource (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  emitOps mask j hs w b ((generatedSource (p k) f w).map (fun op => cast (congrArg SourceOp (axes_eq k)) op)) x

/-- Exact source-factor action on the emitted bank. The input bank is arbitrary:
each group and suffix is transformed independently, with no relation assumed
between its address row and any other row. -/
theorem emitGeneratedSource_projected (hs : (sh mask j).level = 1) (f : At k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    (emitGeneratedSource mask j hs f w b x).action i v (slot z) =
      (complexPlan _ (cast (congrArg (fun a => Plan a 1 1) (axes_eq k))
        ((walshFreeKernelFactors (p k) f).source w)) *ᵥ (v ∘ slot)) z := by
  intro hl slot
  rw [emitGeneratedSource, emitOps_projected, generatedSource_transport (axes_eq k) _ _ _
    (generatedSource_eval (p k) f w _)]

/-- The complete exact fold is identity on every slot outside the chosen role. -/
theorem emitGeneratedSource_other (hs : (sh mask j).level = 1) (f : At k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j))) (a : Fin (count (A k) (sh mask j)))
    (ha : (bankChart k _ (show 0 < (sh mask j).level by omega) a).1.val % W k ≠ (role w b).val) :
    (emitGeneratedSource mask j hs f w b x).action i v a = v a :=
  emitOps_other mask j hs w b _ x i v a ha

#print axioms emitGeneratedSource_other
#print axioms rank_replace
#print axioms sourceSlot_replace
#print axioms emitGeneratedSource_projected

@[simp] theorem emitGeneratedSource_calls (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) :
    (emitGeneratedSource mask j hs f w b x).code.calls = (generatedSourceAxes f w).map (fun _ => (1,0)) :=
  emitOps_calls mask j hs w b _ x

theorem emitGeneratedSource_rounded (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) :
    let a := emitGeneratedSource mask j hs f w b x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitGeneratedSource mask j hs f w b x).rounded

/-- Chronological rank, axis and role requests read off the same instruction
spine that builds the `WalshOpenPiece` tree. -/
def generatedSourceRequests (f : At k) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    List (Fin (A k) × Fin (W k)) :=
  (generatedSourceAxes f w).map (fun axis => (axis, role w b))

theorem emitGeneratedSource_requestRanks (hs : (sh mask j).level = 1) (f : At k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitGeneratedSource mask j hs f w b x).code.calls =
      (generatedSourceRequests f w b).map (fun _ => (1,0)) := by
  rw [emitGeneratedSource_calls, generatedSourceRequests, List.map_map]
  rfl

#print axioms emitOp_local_action
#print axioms scheduledSourceChild_ordinal
#print axioms emitGeneratedSource_requestRanks

#print axioms emitGeneratedSource_calls
#print axioms emitGeneratedSource_rounded

/-- The factor's actual requests, in execution order. -/
def generatedTargetAxes (f : At k) (w : WalshFilmLabel k) : List (Fin (A k)) :=
  sourceAxes ((generatedTarget (p k) f w).map (fun op => cast (congrArg SourceOp (axes_eq k)) op))

/-- Emit one complete generated target factor on the chosen physical role. -/
def emitGeneratedTarget (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  emitOps mask j hs w b ((generatedTarget (p k) f w).map (fun op => cast (congrArg SourceOp (axes_eq k)) op)) x

/-- Exact target-factor action on the emitted bank. The input bank is arbitrary:
each group and suffix is transformed independently, with no relation assumed
between its address row and any other row. -/
theorem emitGeneratedTarget_projected (hs : (sh mask j).level = 1) (f : At k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j)))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : Addr (A k) (H k (sh mask j))) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t w b
    (emitGeneratedTarget mask j hs f w b x).action i v (slot z) =
      (complexPlan _ (cast (congrArg (fun a => Plan a 1 1) (axes_eq k))
        ((walshFreeKernelFactors (p k) f).target w)) *ᵥ (v ∘ slot)) z := by
  intro hl slot
  rw [emitGeneratedTarget, emitOps_projected, generatedSource_transport (axes_eq k) _ _ _
    (generatedTarget_eval (p k) f w _)]

/-- The complete exact fold is identity on every slot outside the chosen role. -/
theorem emitGeneratedTarget_other (hs : (sh mask j).level = 1) (f : At k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (count (A k) (sh mask j))) (a : Fin (count (A k) (sh mask j)))
    (ha : (bankChart k _ (show 0 < (sh mask j).level by omega) a).1.val % W k ≠ (role w b).val) :
    (emitGeneratedTarget mask j hs f w b x).action i v a = v a :=
  emitOps_other mask j hs w b _ x i v a ha

#print axioms emitGeneratedTarget_other
#print axioms emitGeneratedTarget_projected

@[simp] theorem emitGeneratedTarget_calls (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) :
    (emitGeneratedTarget mask j hs f w b x).code.calls = (generatedTargetAxes f w).map (fun _ => (1,0)) :=
  emitOps_calls mask j hs w b _ x

theorem emitGeneratedTarget_rounded (hs : (sh mask j).level = 1) (f : At k) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) (precision := precision) mask j) :
    let a := emitGeneratedTarget mask j hs f w b x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitGeneratedTarget mask j hs f w b x).rounded


#print axioms emitGeneratedTarget_calls
#print axioms emitGeneratedTarget_rounded

end Emit

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
