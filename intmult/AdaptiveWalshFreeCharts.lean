/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeCoordinates

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

private def walshFreeConstraintSet {L b : ℕ} (r : BitRectangle L b) : Finset (Fin (1 + L * 2 ^ b)) :=
  Finset.univ.filter fun k => walshFreeConstraintCoordinate r k = true

private def walshFreeCoordinateIndex {L b : ℕ} (r : BitRectangle L b) :=
  let s := walshFreeConstraintSet r
  let yes := (s.orderIsoOfFin rfl).toEquiv
  let no := ((sᶜ).orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)
  (yes.sumCongr no).trans (Equiv.sumCompl (· ∈ s))

private theorem walshFreeCoordinateIndex_mem {L b : ℕ} (r : BitRectangle L b)
    (k : Fin (walshFreeConstraintSet r).card) :
    walshFreeConstraintCoordinate r (walshFreeCoordinateIndex r (.inl k)) = true := by
  let j := (walshFreeConstraintSet r).orderIsoOfFin rfl k
  change walshFreeConstraintCoordinate r j.val = true
  have e := j.property
  simpa only [walshFreeConstraintSet, Finset.mem_filter, Finset.mem_univ, true_and] using e

private theorem walshFreeCoordinateIndex_nmem {L b : ℕ} (r : BitRectangle L b)
    (k : Fin ((walshFreeConstraintSet r)ᶜ).card) :
    walshFreeConstraintCoordinate r (walshFreeCoordinateIndex r (.inr k)) = false := by
  let j := ((walshFreeConstraintSet r)ᶜ).orderIsoOfFin rfl k
  change walshFreeConstraintCoordinate r j.val = false
  have e := j.property
  simpa only [Finset.mem_compl, walshFreeConstraintSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.not_eq_true] using e

/-- Number the constrained and independent coordinates using sorted finite
sets. Both the numbering and its inverse are executable. -/
def walshFreeSplitCoordinates {L b : ℕ} (r : BitRectangle L b) :=
  let e := walshFreeCoordinateIndex r
  (LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin (1 + L * 2 ^ b) => ZMod 2) e.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ (ZMod 2) (ZMod 2))

private theorem walshFreeSplitCoordinates_left {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) :
    (walshFreeSplitCoordinates r x).1 = 0 ↔ ∀ k, walshFreeConstraintCoordinate r k = true → x k = 0 := by
  constructor
  · intro h k hk
    obtain ⟨j, rfl⟩ := (walshFreeCoordinateIndex r).surjective k
    rcases j with j | j
    · exact congrFun h j
    · rw [walshFreeCoordinateIndex_nmem r j] at hk
      cases hk
  · intro h
    funext j
    exact h _ (walshFreeCoordinateIndex_mem r j)

private theorem walshFreeSplitCoordinates_right {L b : ℕ} (r : BitRectangle L b)
    (x : Fin (1 + L * 2 ^ b) → ZMod 2) :
    (walshFreeSplitCoordinates r x).2 = 0 ↔ ∀ k, walshFreeConstraintCoordinate r k = false → x k = 0 := by
  constructor
  · intro h k hk
    obtain ⟨j, rfl⟩ := (walshFreeCoordinateIndex r).surjective k
    rcases j with j | j
    · rw [walshFreeCoordinateIndex_mem r j] at hk
      cases hk
    · exact congrFun h j
  · intro h
    funext j
    exact h _ (walshFreeCoordinateIndex_nmem r j)

private theorem walshFreeSplitCoordinates_pair {L b : ℕ} (r : BitRectangle L b)
    (x y : Fin (1 + L * 2 ^ b) → ZMod 2) :
    x ⬝ᵥ y = (walshFreeSplitCoordinates r x).1 ⬝ᵥ (walshFreeSplitCoordinates r y).1 +
      (walshFreeSplitCoordinates r x).2 ⬝ᵥ (walshFreeSplitCoordinates r y).2 := by
  unfold dotProduct
  rw [← (walshFreeCoordinateIndex r).sum_comp (fun i => x i * y i), Fintype.sum_sum_type]
  rfl

#print axioms walshFreeSplitCoordinates
#print axioms walshFreeSplitCoordinates_pair

/-- The generated left and right coordinates realize the shared charts used
by the pinned free-rectangle factorization. -/
noncomputable def walshGeneratedFreeSharedCharts {m b : ℕ} (r : BitRectangle (2 * m) b) :
    (walshRoutingGeometry m b).SharedCharts r := by
  let G := walshRoutingGeometry m b
  let s := walshFreeConstraintSet r
  let primal := (walshFreePrimalCoordinates r).trans (walshFreeSplitCoordinates r)
  let dual := (walshFreeDualCoordinates r).trans (walshFreeSplitCoordinates r)
  have hp (x : G.Space) : x ∈ G.targetSpan r ↔ (primal x).2 = 0 :=
    (walshFreePrimalCoordinates_support r x).trans (walshFreeSplitCoordinates_right r _).symm
  have hd (x : G.Space) : x ∈ (G.targetSpan r).orthogonalBilin G.form ↔ (dual x).1 = 0 :=
    (walshFreeDualCoordinates_support r x).trans (walshFreeSplitCoordinates_left r _).symm
  let rankCoordinates : G.targetSpan r ≃ₗ[ZMod 2] (Fin s.card → ZMod 2) :=
    { toFun := fun x => (primal x.val).1
      invFun := fun x => ⟨primal.symm (x, 0), (hp _).mpr (congrArg Prod.snd (primal.apply_symm_apply _))⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply primal.injective
        rw [primal.apply_symm_apply]
        exact Prod.ext rfl ((hp _).mp x.property).symm
      right_inv := fun x => congrArg Prod.fst (primal.apply_symm_apply (x, 0))
      map_add' := fun x y => congrArg Prod.fst (primal.map_add x.val y.val)
      map_smul' := fun a x => congrArg Prod.fst (primal.map_smul a x.val) }
  have hrank : Module.finrank (ZMod 2) (G.targetSpan r) = s.card := by
    simpa using rankCoordinates.finrank_eq
  let cast := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin s.card => ZMod 2) (finCongr hrank.symm)
  let resize := cast.prodCongr (LinearEquiv.refl (ZMod 2) (Fin (sᶜ).card → ZMod 2))
  refine ⟨(sᶜ).card, primal.trans resize, dual.trans resize, ?_, ?_, ?_, ?_⟩
  · rw [hrank]
    change s.card + (sᶜ).card = 1 + 2 * m * 2 ^ b
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (walshFreeCoordinateIndex r)
  · exact hp
  · intro x
    exact (hd x).trans (show (dual x).1 = 0 ↔ cast (dual x).1 = 0 by simp)
  · intro x y
    have inner : G.form x y = (primal x).1 ⬝ᵥ (dual y).1 + (primal x).2 ⬝ᵥ (dual y).2 := by
      have form (u v : Fin (1 + 2 * m * 2 ^ b) → ZMod 2) :
          Matrix.toBilin' (1 : Matrix (Fin (1 + 2 * m * 2 ^ b)) _ (ZMod 2)) u v = u ⬝ᵥ v := by
        simp [Matrix.toBilin'_apply']
      exact ((form x y).trans (walshFreeCoordinates_pair r x y).symm).trans
        (walshFreeSplitCoordinates_pair r _ _)
    have castDot (u v : Fin s.card → ZMod 2) : cast u ⬝ᵥ cast v = u ⬝ᵥ v :=
      (finCongr hrank.symm).symm.sum_comp fun i => u i * v i
    change G.form x y = cast (primal x).1 ⬝ᵥ cast (dual y).1 + (primal x).2 ⬝ᵥ (dual y).2
    rw [castDot]
    exact inner

#print axioms walshGeneratedFreeSharedCharts

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
