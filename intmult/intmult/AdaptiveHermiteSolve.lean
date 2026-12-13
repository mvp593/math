/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.LinearAlgebra.Lagrange
import OAI.LinearAlgebra.FiniteFourier.PrimeRepair

/-! Construct the inverse of the restricted checks by growing the coefficient
vectors of the Lagrange basis. The computation uses vector passes and a
field division per coefficient and factor. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier Matrix Polynomial

variable {K : Type*} [Field K] {w s j : ℕ}

private def lagrangeFactor (x y : K) (a : Vector K j) : Vector K j :=
  let r := (x - y)⁻¹
  Vector.ofFn fun t =>
    (if ht : 0 < t.val then a[t.val - 1]'(by omega) else 0) * r - a[t.val] * y * r

/-- Store only the first `j` coefficients after each linear factor. These
coefficients are unaffected by discarding higher coefficients. -/
def lagrangeCoefficients (node : Fin j → K) (i : Fin j) : Vector K j :=
  let peers := (List.finRange j).filter (fun h => h != i)
  peers.foldl (fun a h => lagrangeFactor (node i) (node h) a)
    (Vector.ofFn fun t => if t.val = 0 then 1 else 0)

private theorem lagrangeFactor_correct (x y : K) (a : Vector K j) (p : K[X])
    (ha : ∀ t : Fin j, a[t.val] = p.coeff t.val) (t : Fin j) :
    (lagrangeFactor x y a)[t.val] = (p * Lagrange.basisDivisor x y).coeff t.val := by
  simp only [lagrangeFactor, Vector.getElem_ofFn]
  rw [Lagrange.basisDivisor, ← mul_left_comm, coeff_C_mul, ha t, mul_sub, coeff_sub, coeff_mul_C]
  by_cases ht : 0 < t.val
  · rw [dite_eq_left ht, ha ⟨t.val - 1, by omega⟩, ← coeff_mul_X p (t.val - 1)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t.val)]
    ring
  · rw [dite_eq_right ht]
    have hz : t.val = 0 := by omega
    rw [hz, coeff_mul_X_zero]
    ring

private theorem lagrangeFold_correct (node : Fin j → K) (i : Fin j)
    (L : List (Fin j)) (a : Vector K j) (p : K[X])
    (ha : ∀ t : Fin j, a[t.val] = p.coeff t.val) (t : Fin j) :
    (L.foldl (fun b h => lagrangeFactor (node i) (node h) b) a)[t.val] =
      (p * (L.map (fun h => Lagrange.basisDivisor (node i) (node h))).prod).coeff t.val := by
  induction L generalizing a p with
  | nil => simpa using ha t
  | cons h L ih =>
    rw [List.foldl_cons, ih _ (p * Lagrange.basisDivisor (node i) (node h))
      (lagrangeFactor_correct _ _ a p ha), List.map_cons, List.prod_cons, mul_assoc]

theorem lagrangeCoefficients_correct (node : Fin j → K) (i t : Fin j) :
    (lagrangeCoefficients node i)[t.val] = (Lagrange.basis Finset.univ node i).coeff t.val := by
  let peers := (List.finRange j).filter (fun h => h != i)
  have nd : peers.Nodup := (List.nodup_finRange j).filter _
  have set : peers.toFinset = Finset.univ.erase i := by
    ext h
    simp [peers]
  unfold lagrangeCoefficients
  rw [lagrangeFold_correct node i peers _ 1 (by intro n; simp [coeff_one]), one_mul, Lagrange.basis]
  apply congrArg (fun p : K[X] => p.coeff t.val)
  rw [← set, List.prod_toFinset _ nd]

/-- Invert the first `j` checks and leave the remaining input coordinates
unused. Rows of the inverse are the corresponding Lagrange basis vectors. -/
def lagrangeCheckDecode (node : Fin j → K) (hjs : j ≤ s) : Matrix (Fin j) (Fin s) K :=
  let coeffs : Matrix (Fin j) (Fin j) K := fun i t => (lagrangeCoefficients node i)[t.val]
  let project : Matrix (Fin j) (Fin s) K := fun i t => if i.castLE hjs = t then 1 else 0
  coeffs * project

theorem lagrangeCheckDecode_leftInverse (ρ : Fin w → K) (hρ : Function.Injective ρ)
    (hjs : j ≤ s) (e : Fin j ↪ Fin w) :
    lagrangeCheckDecode (ρ ∘ e) hjs * (repairCheck ρ s).submatrix id e = 1 := by
  let node := ρ ∘ e
  have hn : Function.Injective node := hρ.comp e.injective
  let C : Matrix (Fin j) (Fin j) K := fun i t => (lagrangeCoefficients node i)[t.val]
  let P : Matrix (Fin j) (Fin s) K := fun i t => if i.castLE hjs = t then 1 else 0
  let V := (Matrix.vandermonde node)ᵀ
  have hp : P * (repairCheck ρ s).submatrix id e = V := by
    ext i u
    rw [Matrix.mul_apply]
    simp [P, V, Matrix.submatrix, repairCheck, ite_mul, Matrix.vandermonde_apply, node]
  change (C * P) * (repairCheck ρ s).submatrix id e = 1
  rw [Matrix.mul_assoc, hp]
  ext i u
  rw [Matrix.mul_apply]
  simp only [C, V, Matrix.transpose_apply, Matrix.vandermonde_apply, lagrangeCoefficients_correct]
  have hd : (Lagrange.basis Finset.univ node i).natDegree < j := by
    rw [Lagrange.natDegree_basis hn.injOn (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (i.val.zero_le.trans_lt i.isLt) (by decide)
  rw [Fin.sum_univ_eq_sum_range (fun t => (Lagrange.basis Finset.univ node i).coeff t * node u ^ t),
    ← eval_eq_sum_range' hd]
  by_cases hi : i = u
  · subst u
    simp [Lagrange.eval_basis_self hn.injOn]
  · simp [hi]

open private restrictedSyndrome from OAI.LinearAlgebra.FiniteFourier.PrimeRepair

/-- Apply the two-check correction at the current frequency. The inverse
depends only on the selected nodes. The diagonal depends on the predictor
values at those nodes. -/
def binaryHermiteCorrection (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w)
    (hjs : j ≤ s) (checks : (Fin s → K) × (Fin s → K)) : (Fin s → K) × (Fin s → K) :=
  let L := lagrangeCheckDecode (ρ ∘ e) hjs
  let residual := L *ᵥ (checks.1 - z • checks.2)
  let d (i : Fin j) := -(p (e i) + 2 * z) / 2
  let a := Lᵀ *ᵥ (d * residual)
  (a, z • a)

/-- The explicitly computed binary correction repairs the input at each
selected node and leaves the already exact nodes repaired by the filter alone. -/
theorem binaryHermiteCorrection_correct (ρ p : Fin w → K) (hρ : Function.Injective ρ)
    (z : K) (hz : z ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (e : Fin j ↪ Fin w) (hjs : j ≤ s) (hsupp : ∀ i ∉ Set.range e, p i = z)
    (x : Fin w → K) (i : Fin w) :
    let H := repairCheck ρ s
    let t := binaryHermiteCorrection ρ p z e hjs (H *ᵥ (p * x), H *ᵥ x)
    (p i - (2 : K)⁻¹ * (p i ^ 3 - p i)) * x i -
      p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i = z * x i := by
  let H := repairCheck ρ s
  let L := lagrangeCheckDecode (ρ ∘ e) hjs
  let err (k : Fin j) := (p (e k) - z) * x (e k)
  let d (k : Fin j) := -(p (e k) + 2 * z) / 2
  let a := Lᵀ *ᵥ (d * (L *ᵥ (H *ᵥ (p * x) - z • H *ᵥ x)))
  change _ - p i * (Hᵀ *ᵥ a) i + (Hᵀ *ᵥ (z • a)) i = _
  rw [Matrix.mulVec_smul]
  change _ - p i * (Hᵀ *ᵥ a) i + z * (Hᵀ *ᵥ a) i = _
  have filter (y : K) :
      y - (2 : K)⁻¹ * (y ^ 3 - y) - z = (y - z) ^ 2 * (-(y + 2 * z) / 2) := by
    field_simp
    linear_combination (2 * z - 3 * y) * hz
  by_cases hit : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hit
    have hL : L * H.submatrix id e = 1 := lagrangeCheckDecode_leftInverse ρ hρ hjs e
    have left : L *ᵥ (H *ᵥ (p * x) - z • H *ᵥ x) = err := by
      rw [restrictedSyndrome H e x p z hsupp, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    have right : (H.submatrix id e)ᵀ * Lᵀ = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hzAt : (Hᵀ *ᵥ a) (e k) = d k * err k := by
      change ((H.submatrix id e)ᵀ *ᵥ a) k = _
      dsimp only [a]
      rw [left, Matrix.mulVec_mulVec, right, Matrix.one_mulVec]
      rfl
    rw [hzAt]
    dsimp only [d, err]
    linear_combination (x (e k)) * filter (p (e k))
  · rw [hsupp i hit, pow_succ _ 2, hz]
    ring

end AdaptiveTape

#print axioms AdaptiveTape.lagrangeCoefficients_correct
#print axioms AdaptiveTape.lagrangeCheckDecode_leftInverse
#print axioms AdaptiveTape.binaryHermiteCorrection_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
