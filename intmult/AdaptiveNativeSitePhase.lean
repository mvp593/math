/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! Phase matrix for multiplication by a power of the cyclotomic root `q`,
in the `cyclotomicCoord` power basis over `ZMod p` (chapter 03, §2:
`A = F_p[q] / Φ_h(q)`, phase `q^i`). No downstream/WalshVisit imports. -/

namespace AdaptiveTape.NativeSite

open Polynomial
open NativeCycle

variable {p h : ℕ} [Fact p.Prime]

/-- The phase matrix of multiplication by `q^i` (`q = cyclotomicRoot h p`)
in the `cyclotomicCoord` basis. Its `(j, k)` entry (row `j`, column `k`)
is the `j`-th coordinate of `q ^ (i + k)`. -/
noncomputable def phaseMatrix (hp : 0 < h) (i : ℕ) :
    Matrix (Fin h.totient) (Fin h.totient) (ZMod p) :=
  fun j k =>
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ (i + (k : ℕ))) j

/-- Entry characterization: the `(j, k)` entry of the `q^i` phase matrix
is the `j`-th `cyclotomicCoord` coordinate of `q ^ (i + k)`. -/
theorem phaseMatrix_apply (hp : 0 < h) (i : ℕ)
    (j k : Fin h.totient) :
    phaseMatrix hp i j k =
      cyclotomicCoord hp ((cyclotomicRoot h p) ^ (i + (k : ℕ))) j :=
  rfl

/-- Entry characterization via the polynomial remainder used by
`cyclotomicCoord`: the `(j, k)` entry is the coefficient of `X ^ j` in
`X ^ (i + k)` reduced modulo `cyclotomic h (ZMod p)`. -/
theorem phaseMatrix_apply_coeff (hp : 0 < h) (i : ℕ)
    (j k : Fin h.totient) :
    phaseMatrix hp i j k =
      ((X : (ZMod p)[X]) ^ (i + (k : ℕ)) %ₘ
        (cyclotomic h (ZMod p))).coeff (j : ℕ) :=
  cyclotomicCoord_root_pow_nat_apply hp (i + (k : ℕ)) j

/-- Expansion of an arbitrary element in root powers with
`cyclotomicCoord` coefficients. -/
theorem eq_sum_smul_root_pow (hp : 0 < h)
    (x : AdjoinRoot (cyclotomic h (ZMod p))) :
    x = ∑ k : Fin h.totient,
      cyclotomicCoord hp x k • (cyclotomicRoot h p) ^ (k : ℕ) := by
  conv_lhs => rw [← Module.Basis.sum_repr (cyclotomicBasis h p) x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cyclotomicBasis_apply]
  rfl

/-- **Main effect theorem.** For every `x`, the coordinates of
`q^i * x` are obtained by applying the phase matrix
`phaseMatrix hp i` to the coordinates of `x` (matrix-vector product). -/
theorem cyclotomicCoord_mul_root_pow (hp : 0 < h) (i : ℕ)
    (x : AdjoinRoot (cyclotomic h (ZMod p))) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ i * x) =
      Matrix.mulVec (phaseMatrix hp i) (cyclotomicCoord hp x) := by
  funext j
  conv_lhs => rw [eq_sum_smul_root_pow hp x]
  rw [Finset.mul_sum]
  have hterm : ∀ k : Fin h.totient,
      (cyclotomicRoot h p) ^ i *
          (cyclotomicCoord hp x k • (cyclotomicRoot h p) ^ (k : ℕ)) =
        cyclotomicCoord hp x k •
          (cyclotomicRoot h p) ^ (i + (k : ℕ)) := by
    intro k
    rw [mul_smul_comm, ← pow_add]
  simp_rw [hterm]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [phaseMatrix_apply, mul_comm]

/-- Basis case: multiplying the basis vector `q^k` by `q^i` gives
column `k` of the phase matrix, i.e. the coordinates of `q ^ (i + k)`. -/
theorem cyclotomicCoord_mul_root_pow_basis (hp : 0 < h) (i : ℕ)
    (k : Fin h.totient) :
    cyclotomicCoord hp
        ((cyclotomicRoot h p) ^ i * (cyclotomicRoot h p) ^ (k : ℕ)) =
      fun j => phaseMatrix hp i j k := by
  funext j
  rw [← pow_add]
  rfl

/-- Basis case as a matrix product against the unit coordinate vector. -/
theorem phaseMatrix_mulVec_single (hp : 0 < h) (i : ℕ)
    (k : Fin h.totient) :
    Matrix.mulVec (phaseMatrix hp i) (Pi.single k (1 : ZMod p)) =
      cyclotomicCoord hp ((cyclotomicRoot h p) ^ (i + (k : ℕ))) := by
  funext j
  rw [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single k]
  · simp [phaseMatrix_apply]
  · intro b _ hb
    simp [hb]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Composition: the phase matrix of `q ^ (i + j)` is the matrix product
of the phase matrices of `q ^ i` and `q ^ j`. -/
theorem phaseMatrix_add (hp : 0 < h) (i : ℕ) (jj : ℕ) :
    @phaseMatrix p h _ hp (i + jj) =
      @phaseMatrix p h _ hp i * @phaseMatrix p h _ hp jj := by
  ext a k
  have hh := cyclotomicCoord_mul_root_pow hp i
    ((cyclotomicRoot h p) ^ (jj + (k : ℕ)))
  have hpow : (cyclotomicRoot h p) ^ i *
        (cyclotomicRoot h p) ^ (jj + (k : ℕ)) =
      (cyclotomicRoot h p) ^ (i + jj + (k : ℕ)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hh
  have ha := congrFun hh a
  rw [phaseMatrix_apply, ha]
  rw [Matrix.mul_apply]
  rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [phaseMatrix_apply, phaseMatrix_apply, mul_comm]

/-- The zero phase is the identity matrix. -/
theorem phaseMatrix_zero (hp : 0 < h) :
    phaseMatrix hp 0 = (1 : Matrix (Fin h.totient) (Fin h.totient) (ZMod p)) := by
  ext a k
  rw [phaseMatrix_apply]
  simp only [zero_add]
  rw [cyclotomicCoord_root_pow_apply hp k a]
  by_cases hak : a = k
  · subst hak
    simp
  · simp [hak]

#print axioms phaseMatrix_apply_coeff
#print axioms cyclotomicCoord_mul_root_pow
#print axioms cyclotomicCoord_mul_root_pow_basis
#print axioms phaseMatrix_mulVec_single
#print axioms phaseMatrix_add
#print axioms phaseMatrix_zero

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
