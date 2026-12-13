/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeRectangles
import AdaptiveWalshKernelFactorization

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators
open private walshFeatureIndex from AdaptiveWalshRectangleSystem

private def walshFeatureHead {L q : ℕ} (x : Fin (1 + L * q) → ZMod 2) : ZMod 2 :=
  x ((walshFeatureIndex L q).symm (.inl 0))

private def walshFeatureLetter {L q : ℕ} (x : Fin (1 + L * q) → ZMod 2)
    (i : Fin L) (a : Fin q) : ZMod 2 :=
  x ((walshFeatureIndex L q).symm (.inr (i, a)))

theorem walshRoutingFeature_dot {L q : ℕ} (v : RoutingLabel L q)
    (x : Fin (1 + L * q) → ZMod 2) :
    (∑ i, walshRoutingFeature v i * x i) = walshFeatureHead x + ∑ i, walshFeatureLetter x i (v i) := by
  rw [← (walshFeatureIndex L q).symm.sum_comp (fun i => walshRoutingFeature v i * x i)]
  simp only [walshRoutingFeature, Equiv.apply_symm_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type, one_mul, walshFeatureHead, walshFeatureLetter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, eq_comm]

/-- Membership in the orthogonal complement is determined by the reference
target and the equalities between each allowed letter and its reference. -/
theorem walshFreeTargetOrthogonal_iff {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
    let G := walshRoutingGeometry m b
    let ref := walshFreeTargetReference r
    let cell := fun i a => walshFeatureLetter x i (walshLetterIndex b a)
    x ∈ (G.targetSpan r).orthogonalBilin G.form ↔
      (walshFeatureHead x + ∑ i, cell i (ref i) = 0) ∧
      (∀ i a, r.2 i = rightBitRecord (r.1 i) a → cell i a = cell i (ref i)) := by
  intro G ref cell
  have pair (v : BitLabel (2 * m) b) : G.form (G.vector v) x =
      walshFeatureHead x + ∑ i, cell i (v i) := by
    change Matrix.toBilin' (1 : Matrix (Fin (1 + 2 * m * 2 ^ b)) _ (ZMod 2))
      (walshRoutingFeature fun i => walshLetterIndex b (v i)) x = _
    simpa only [Matrix.toBilin'_apply', Matrix.one_mulVec, dotProduct] using
      walshRoutingFeature_dot (fun i => walshLetterIndex b (v i)) x
  have criterion (y : G.Space) : y ∈ (G.targetSpan r).orthogonalBilin G.form ↔
      ∀ v ∈ bitTargets r, G.form (G.vector v) y = 0 := by
    rw [BitRoutingGeometry.targetSpan, Submodule.mem_orthogonalBilin_span]
    constructor
    · exact fun h v hv => h ⟨v, hv, rfl⟩
    · rintro h _ ⟨v, hv, rfl⟩
      exact h v hv
  refine (criterion x).trans ?_
  constructor
  · intro h
    have href := (pair ref).symm.trans (h ref (walshFreeTargetReference_mem r))
    refine ⟨href, ?_⟩
    intro i a ha
    let v := Function.update ref i a
    have hmem : v ∈ bitTargets r := by
      intro k
      by_cases h : k = i
      · subst k
        simpa [v] using ha
      · simpa [v, Function.update_of_ne h] using walshFreeTargetReference_mem r k
    have hsum := (pair v).symm.trans (h v hmem)
    have others : (∑ k ∈ Finset.univ.erase i, cell k (v k)) =
        ∑ k ∈ Finset.univ.erase i, cell k (ref k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show v k = ref k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
    rw [← Finset.sum_erase_add _ (fun k => cell k (v k)) (Finset.mem_univ i), others] at hsum
    rw [← Finset.sum_erase_add _ (fun k => cell k (ref k)) (Finset.mem_univ i)] at href
    rw [← add_assoc, show v i = a from Function.update_self ..] at hsum
    rw [← add_assoc] at href
    exact add_left_cancel (hsum.trans href.symm)
  · rintro ⟨href, hcell⟩ v hv
    rw [pair, show (∑ i, cell i (v i)) = ∑ i, cell i (ref i) from
      Finset.sum_congr rfl fun i _ => hcell i (v i) (hv i)]
    exact href

#print axioms walshFreeTargetOrthogonal_iff

/-- Restore the dependent coordinates of the orthogonal complement from the
free coordinates. The reference letter in each block is itself free. -/
def walshFreeOrthogonalProjection {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) (k : Fin (1 + L * 2 ^ b)) : ZMod 2 :=
  let ref := walshFreeTargetReference r
  match walshFeatureIndex L (2 ^ b) k with
  | .inl _ => -(∑ i, walshFeatureLetter x i (walshLetterIndex b (ref i)))
  | .inr (i, a) =>
    if r.2 i = rightBitRecord (r.1 i) ((walshLetterIndex b).symm a) then
      walshFeatureLetter x i (walshLetterIndex b (ref i))
    else x k

private theorem walshFreeOrthogonalProjection_cell {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) (i : Fin L) (a : BitLetter b) :
    walshFeatureLetter (walshFreeOrthogonalProjection r x) i (walshLetterIndex b a) =
      if r.2 i = rightBitRecord (r.1 i) a then
        walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i))
      else walshFeatureLetter x i (walshLetterIndex b a) := by
  simp [walshFeatureLetter, walshFreeOrthogonalProjection]

theorem walshFreeOrthogonalProjection_mem {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
    let G := walshRoutingGeometry m b
    walshFreeOrthogonalProjection r x ∈ (G.targetSpan r).orthogonalBilin G.form := by
  intro G
  refine (walshFreeTargetOrthogonal_iff r _).mpr ⟨?_, ?_⟩
  · have head : walshFeatureHead (walshFreeOrthogonalProjection r x) =
        -(∑ i, walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i))) := by
      simp [walshFeatureHead, walshFreeOrthogonalProjection]
    rw [head]
    rw [show (∑ i, walshFeatureLetter (walshFreeOrthogonalProjection r x) i
            (walshLetterIndex b (walshFreeTargetReference r i))) =
          ∑ i, walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i)) from
      Finset.sum_congr rfl fun i _ =>
        (walshFreeOrthogonalProjection_cell r x i _).trans
          (ite_eq_left (walshFreeTargetReference_mem r i))]
    exact neg_add_cancel _
  · intro i a ha
    exact ((walshFreeOrthogonalProjection_cell r x i a).trans (ite_eq_left ha)).trans
      (((walshFreeOrthogonalProjection_cell r x i _).trans
        (ite_eq_left (walshFreeTargetReference_mem r i))).symm)

theorem walshFreeOrthogonalProjection_fixed {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2)
    (hx : x ∈ ((walshRoutingGeometry m b).targetSpan r).orthogonalBilin
      (walshRoutingGeometry m b).form) :
    walshFreeOrthogonalProjection r x = x := by
  obtain ⟨head, letter⟩ := (walshFreeTargetOrthogonal_iff r x).mp hx
  funext k
  obtain ⟨j, rfl⟩ := (walshFeatureIndex (2 * m) (2 ^ b)).symm.surjective k
  rcases j with j | ⟨i, a⟩
  · have e : j = 0 := Subsingleton.elim _ _
    subst j
    have h := (eq_neg_iff_add_eq_zero.mpr head).symm
    simpa [walshFreeOrthogonalProjection, walshFeatureHead] using h
  · let a' := (walshLetterIndex b).symm a
    have e : walshLetterIndex b a' = a := (walshLetterIndex b).apply_symm_apply a
    rw [← e]
    change walshFeatureLetter (walshFreeOrthogonalProjection r x) i (walshLetterIndex b a') =
      walshFeatureLetter x i (walshLetterIndex b a')
    rw [walshFreeOrthogonalProjection_cell]
    split
    · exact (letter i a' ‹_›).symm
    · rfl

#print axioms walshFreeOrthogonalProjection_mem
#print axioms walshFreeOrthogonalProjection_fixed

private def walshFreeConstraintShift {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) (k : Fin (1 + L * 2 ^ b)) : ZMod 2 :=
  let ref := walshFreeTargetReference r
  match walshFeatureIndex L (2 ^ b) k with
  | .inl _ => ∑ i, walshFeatureLetter x i (walshLetterIndex b (ref i))
  | .inr (i, a) =>
    let letter := (walshLetterIndex b).symm a
    if letter ≠ ref i ∧ r.2 i = rightBitRecord (r.1 i) letter then
      walshFeatureLetter x i (walshLetterIndex b (ref i))
    else 0

private def walshFreeDualColumn {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) : Fin (1 + L * 2 ^ b) → ZMod 2 :=
  fun k => x k + walshFreeConstraintShift r x k

private theorem walshFreeDualColumn_ref {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) (i : Fin L) :
    walshFeatureLetter (walshFreeDualColumn r x) i (walshLetterIndex b (walshFreeTargetReference r i)) =
      walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i)) := by
  simp [walshFeatureLetter, walshFreeDualColumn, walshFreeConstraintShift]

private theorem walshFreeDualColumn_involutive {L b : ℕ} (r : BitRectangle L b) :
    Function.Involutive (walshFreeDualColumn r) := by
  intro x
  funext k
  have shift : walshFreeConstraintShift r (walshFreeDualColumn r x) k =
      walshFreeConstraintShift r x k := by
    unfold walshFreeConstraintShift
    split <;> simp only [walshFreeDualColumn_ref]
  change x k + walshFreeConstraintShift r x k +
      walshFreeConstraintShift r (walshFreeDualColumn r x) k = x k
  rw [shift]
  exact (show ∀ a c : ZMod 2, a + c + c = a by decide) _ _

/-- This binary address change exposes the head and the allowed nonreference
letters as constraint coordinates and leaves the independent coordinates in place. -/
def walshFreeDualCoordinates {L b : ℕ} (r : BitRectangle L b) :
    (Fin (1 + L * 2 ^ b) → ZMod 2) ≃ₗ[ZMod 2] (Fin (1 + L * 2 ^ b) → ZMod 2) where
  toFun := walshFreeDualColumn r
  invFun := walshFreeDualColumn r
  left_inv := walshFreeDualColumn_involutive r
  right_inv := walshFreeDualColumn_involutive r
  map_add' x y := by
    funext k
    rcases h : walshFeatureIndex L (2 ^ b) k with j | ⟨i, a⟩
    · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, Pi.add_apply,
        walshFeatureLetter, Finset.sum_add_distrib]
      abel
    · by_cases ha : (walshLetterIndex b).symm a ≠ walshFreeTargetReference r i ∧
          r.2 i = rightBitRecord (r.1 i) ((walshLetterIndex b).symm a)
      · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, Pi.add_apply,
          walshFeatureLetter, ite_eq_left ha]
        abel
      · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, Pi.add_apply,
          ite_eq_right ha, add_zero]
  map_smul' a x := by
    funext k
    rcases h : walshFeatureIndex L (2 ^ b) k with j | ⟨i, c⟩
    · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, RingHom.id_apply,
        Pi.smul_apply, smul_eq_mul, walshFeatureLetter, Finset.mul_sum, mul_add]
    · by_cases hc : (walshLetterIndex b).symm c ≠ walshFreeTargetReference r i ∧
          r.2 i = rightBitRecord (r.1 i) ((walshLetterIndex b).symm c)
      · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul, walshFeatureLetter, mul_add, ite_eq_left hc]
      · simp only [walshFreeDualColumn, walshFreeConstraintShift, h, RingHom.id_apply,
          Pi.smul_apply, ite_eq_right hc, add_zero]

#print axioms walshFreeDualCoordinates

theorem walshFreeDualCoordinates_mem_iff {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
    let G := walshRoutingGeometry m b
    let y := walshFreeDualCoordinates r x
    x ∈ (G.targetSpan r).orthogonalBilin G.form ↔
      walshFeatureHead y = 0 ∧
      ∀ i a, a ≠ walshFreeTargetReference r i → r.2 i = rightBitRecord (r.1 i) a →
        walshFeatureLetter y i (walshLetterIndex b a) = 0 := by
  intro G y
  have head : walshFeatureHead y = walshFeatureHead x +
      ∑ i, walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i)) := by
    change walshFeatureHead (walshFreeDualColumn r x) = _
    simp [walshFeatureHead, walshFreeDualColumn, walshFreeConstraintShift]
  have letter (i : Fin (2 * m)) (a : BitLetter b) (hne : a ≠ walshFreeTargetReference r i)
      (ha : r.2 i = rightBitRecord (r.1 i) a) :
      walshFeatureLetter y i (walshLetterIndex b a) = 0 ↔
        walshFeatureLetter x i (walshLetterIndex b a) =
          walshFeatureLetter x i (walshLetterIndex b (walshFreeTargetReference r i)) := by
    change walshFeatureLetter (walshFreeDualColumn r x) i (walshLetterIndex b a) = 0 ↔ _
    simp [walshFeatureLetter, walshFreeDualColumn, walshFreeConstraintShift, hne, ha,
      (show ∀ a c : ZMod 2, a + c = 0 ↔ a = c by decide)]
  refine (walshFreeTargetOrthogonal_iff r x).trans ?_
  rw [head]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h i a hne ha => (letter i a hne ha).mpr (h i a ha)
  · intro h i a ha
    by_cases he : a = walshFreeTargetReference r i
    · rw [he]
    · exact (letter i a he ha).mp (h i a he ha)

#print axioms walshFreeDualCoordinates_mem_iff

private def walshTransposeColumn {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  ∑ i, x i * f (Pi.single j 1) i

private theorem walshTransposeColumn_dot {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (x y : Fin n → ZMod 2) :
    walshTransposeColumn f x ⬝ᵥ y = x ⬝ᵥ f y := by
  have expand : (∑ j : Fin n, y j • (Pi.single j 1 : Fin n → ZMod 2)) = y := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have image : (∑ j : Fin n, y j • f (Pi.single j 1)) = f y := by
    simpa only [map_sum, map_smul] using congrArg f expand
  have cell (i : Fin n) : (∑ j : Fin n, y j * f (Pi.single j 1) i) = f y i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun image i
  simp only [dotProduct, walshTransposeColumn, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cell i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def walshTransposeEquiv {n : ℕ}
    (f : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := walshTransposeColumn f.toLinearMap
  invFun := walshTransposeColumn f.symm.toLinearMap
  left_inv x := by
    funext j
    have e := walshTransposeColumn_dot f.symm.toLinearMap
      (walshTransposeColumn f.toLinearMap x) (Pi.single j 1)
    rw [walshTransposeColumn_dot f.toLinearMap] at e
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, dotProduct_single_one] using e
  right_inv x := by
    funext j
    have e := walshTransposeColumn_dot f.toLinearMap
      (walshTransposeColumn f.symm.toLinearMap x) (Pi.single j 1)
    rw [walshTransposeColumn_dot f.symm.toLinearMap] at e
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, dotProduct_single_one] using e
  map_add' x y := by
    funext j
    simp only [walshTransposeColumn, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [walshTransposeColumn, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

/-- The transpose of the inverse dual coordinate change supplies the paired
source coordinate change over the same generated addresses. -/
def walshFreePrimalCoordinates {L b : ℕ} (r : BitRectangle L b) :
    (Fin (1 + L * 2 ^ b) → ZMod 2) ≃ₗ[ZMod 2] (Fin (1 + L * 2 ^ b) → ZMod 2) :=
  walshTransposeEquiv (walshFreeDualCoordinates r).symm

theorem walshFreeCoordinates_pair {L b : ℕ} (r : BitRectangle L b)
    (x y : Fin (1 + L * 2 ^ b) → ZMod 2) :
    walshFreePrimalCoordinates r x ⬝ᵥ walshFreeDualCoordinates r y = x ⬝ᵥ y := by
  change walshTransposeColumn (walshFreeDualCoordinates r).symm.toLinearMap x ⬝ᵥ
    walshFreeDualCoordinates r y = x ⬝ᵥ y
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    walshTransposeColumn_dot (walshFreeDualCoordinates r).symm.toLinearMap x (walshFreeDualCoordinates r y)

#print axioms walshFreeCoordinates_pair

/-- The coordinates occupied by the primal target span after charting. -/
def walshFreeConstraintCoordinate {L b : ℕ} (r : BitRectangle L b) (k : Fin (1 + L * 2 ^ b)) : Bool :=
  match walshFeatureIndex L (2 ^ b) k with
  | .inl _ => true
  | .inr (i, a) =>
    let letter := (walshLetterIndex b).symm a
    decide (letter ≠ walshFreeTargetReference r i ∧ r.2 i = rightBitRecord (r.1 i) letter)

theorem walshFreeDualCoordinates_support {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
    let G := walshRoutingGeometry m b
    x ∈ (G.targetSpan r).orthogonalBilin G.form ↔
      ∀ k, walshFreeConstraintCoordinate r k = true → walshFreeDualCoordinates r x k = 0 := by
  intro G
  refine (walshFreeDualCoordinates_mem_iff r x).trans ⟨?_, ?_⟩
  · rintro ⟨head, letter⟩ k hk
    obtain ⟨j, rfl⟩ := (walshFeatureIndex (2 * m) (2 ^ b)).symm.surjective k
    rcases j with j | ⟨i, a⟩
    · have e : j = 0 := Subsingleton.elim _ _
      subst j
      exact head
    · let letter' := (walshLetterIndex b).symm a
      have h : letter' ≠ walshFreeTargetReference r i ∧ r.2 i = rightBitRecord (r.1 i) letter' := by
        simpa only [walshFreeConstraintCoordinate, Equiv.apply_symm_apply, decide_eq_true_eq] using hk
      simpa only [walshFeatureLetter, letter', Equiv.apply_symm_apply] using letter i letter' h.1 h.2
  · intro h
    let e := walshFeatureIndex (2 * m) (2 ^ b)
    refine ⟨h (e.symm (.inl 0)) (by simp [e, walshFreeConstraintCoordinate]), ?_⟩
    intro i a hne ha
    exact h (e.symm (.inr (i, walshLetterIndex b a)))
      (by simp [e, walshFreeConstraintCoordinate, hne, ha])

#print axioms walshFreeDualCoordinates_support

theorem walshFreePrimalCoordinates_support {m b : ℕ} (r : BitRectangle (2 * m) b)
    (x : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
    let G := walshRoutingGeometry m b
    x ∈ G.targetSpan r ↔
      ∀ k, walshFreeConstraintCoordinate r k = false → walshFreePrimalCoordinates r x k = 0 := by
  intro G
  have dot (s t : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
      Matrix.toBilin' (1 : Matrix (Fin (1 + 2 * m * 2 ^ b)) _ (ZMod 2)) s t = s ⬝ᵥ t := by
    simp [Matrix.toBilin'_apply']
  have pairing (s t : G.Space) : G.form s t =
      walshFreePrimalCoordinates r s ⬝ᵥ walshFreeDualCoordinates r t := by
    exact (dot s t).trans (walshFreeCoordinates_pair r s t).symm
  have criterion (s : G.Space) : s ∈ G.targetSpan r ↔
      ∀ y ∈ (G.targetSpan r).orthogonalBilin G.form, G.form s y = 0 := by
    have refl : G.form.IsRefl := fun a b h => (G.symm.eq b a).trans h
    have e := G.form.orthogonal_orthogonal G.nondegenerate refl (G.targetSpan r)
    refine (congrArg (s ∈ ·) e).symm.to_iff.trans ?_
    exact ⟨fun h a ha => (G.symm.eq s a).trans (h a ha),
      fun h a ha => (G.symm.eq a s).trans (h a ha)⟩
  refine (criterion x).trans ⟨?_, ?_⟩
  · intro h k hk
    let y := (walshFreeDualCoordinates r).symm (Pi.single k 1)
    have hy' : walshFreeDualCoordinates r y = Pi.single k 1 := LinearEquiv.apply_symm_apply _ _
    have hy : y ∈ (G.targetSpan r).orthogonalBilin G.form := by
      apply (walshFreeDualCoordinates_support r y).mpr
      intro j hj
      have hne : j ≠ k := by
        intro e
        rw [e, hk] at hj
        cases hj
      rw [hy']
      simp [hne]
    simpa only [hy', dotProduct_single_one] using (pairing x y).symm.trans (h y hy)
  · intro h y hy
    refine (pairing x y).trans ?_
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro k _
    cases hk : walshFreeConstraintCoordinate r k
    · rw [h k hk, zero_mul]
    · rw [(walshFreeDualCoordinates_support r y).mp hy k hk, mul_zero]

#print axioms walshFreePrimalCoordinates_support

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
