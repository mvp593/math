/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleWeights
import OAI.LinearAlgebra.FiniteFourier.PrimeRectangleSystem

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

def walshTupleIndex (q : ℕ) : (L : ℕ) → (Fin L → Fin q) ≃ Fin (q ^ L)
  | 0 =>
    { toFun := fun _ => 0
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun i => Fin.ext (by
        have hi : i.val < 1 := i.isLt
        change 0 = i.val
        omega) }
  | L + 1 =>
    (Fin.succFunEquiv (Fin q) L).trans <|
      ((walshTupleIndex q L).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Encode a letter in binary using its last bit as the low bit. -/
def walshLetterIndex (b : ℕ) : BitLetter b ≃ Fin (2 ^ b) :=
  (Equiv.piCongrRight fun _ : Fin b => finTwoEquiv.symm).trans (walshTupleIndex 2 b)

private def walshFeatureIndex (L q : ℕ) : Fin (1 + L * q) ≃ (Fin 1 ⊕ Fin L × Fin q) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The leading coordinate is constant. Each following block encodes one
position of the label by a single nonzero coordinate. -/
def walshRoutingFeature {L q : ℕ} (v : RoutingLabel L q) (j : Fin (1 + L * q)) : ZMod 2 :=
  match walshFeatureIndex L q j with
  | .inl _ => 1
  | .inr (i, a) => if v i = a then 1 else 0

theorem walshRoutingFeature_gram {m q : ℕ} (v w : RoutingLabel (2 * m) q) :
    (∑ i, walshRoutingFeature v i * walshRoutingFeature w i) = routingGram 2 (2 * m) q v w := by
  rw [← (walshFeatureIndex (2 * m) q).symm.sum_comp
    (fun i => walshRoutingFeature v i * walshRoutingFeature w i)]
  simp only [walshRoutingFeature, Equiv.apply_symm_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type, mul_one]
  have inner (i : Fin (2 * m)) :
      (∑ a : Fin q, ((if v i = a then 1 else 0) : ZMod 2) *
        (if w i = a then 1 else 0)) = if v i = w i then 1 else 0 := by
    simp [mul_ite, eq_comm]
  simp_rw [inner]
  unfold routingGram routingDistance
  simp only [show 2 - 1 = 1 by decide, pow_one]
  push_cast
  have hzero : (∑ i : Fin (2 * m), (if v i = w i then 1 else 0 : ZMod 2)) +
      (∑ i : Fin (2 * m), (if v i = w i then 0 else 1 : ZMod 2)) = 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin (2 * m), (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : v i = w i <;> simp [h]
      _ = 0 := by
        have htwo : (2 : ZMod 2) = 0 := by decide
        simp [htwo]
  apply eq_sub_iff_add_eq.mpr
  rw [add_assoc, hzero, add_zero]

private theorem walshRoutingDistance_index {L b : ℕ} (v w : BitLabel L b) :
    routingDistance (fun i => walshLetterIndex b (v i)) (fun i => walshLetterIndex b (w i)) =
      routingDistance (bitLabelIndex L b v) (bitLabelIndex L b w) := by
  unfold routingDistance
  apply Finset.sum_congr rfl
  intro i _
  have pinned : (bitLabelIndex L b v) i = (bitLabelIndex L b w) i ↔ v i = w i :=
    (bitLetterIndex b).injective.eq_iff
  simp only [Equiv.apply_eq_iff_eq, pinned]

/-- The even-distance branch uses the generated binary dictionary and the
explicit rational coefficients in the pinned rectangle interface. -/
def walshRectangleSystem (m b : ℕ) : PrimeRectangleSystem ℚ 2 (2 * m) b where
  D := 1 + 2 * m * 2 ^ b
  dimension_le := by simp
  a := fun _ => 1
  d := fun v => walshRoutingFeature (fun i => walshLetterIndex b (v i))
  diagonal_ne_zero := fun _ => one_ne_zero
  gram v w := by
    simp only [one_mul]
    rw [walshRoutingFeature_gram]
    unfold routingGram
    rw [walshRoutingDistance_index]
  chargedWeight R :=
    walshRectangleWeight m (Fin.cast (congrArg (· + 1) (by omega : 2 * m / 2 = m)) R.1)
  freeWeight R := walshFreeRectangleWeight m (bitCutDistance R.val.1)
  identity v w := by
    classical
    have h (t : ℕ) (ht : t = m) :
        (∑ R : ChargedRectangle (2 * m) b t,
          if v ∈ chargedEndpoint R ∧ w ∈ chargedEndpoint R then
            walshRectangleWeight m (Fin.cast (congrArg (· + 1) ht) R.1) else 0) +
        (∑ R : FreeBitRectangle 2 (2 * m) b,
          if v ∈ bitSources R.val ∧ w ∈ bitTargets R.val then
            walshFreeRectangleWeight m (bitCutDistance R.val.1) else 0) =
        if v = w then 1 else 0 := by
      subst t
      exact walshRectangleWeight_identity v w
    exact h (2 * m / 2) (by omega)

#print axioms walshRectangleSystem

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
