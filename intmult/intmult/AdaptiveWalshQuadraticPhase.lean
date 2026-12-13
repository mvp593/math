/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshXorElimination

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier
open Matrix
open scoped BigOperators

/-- Store the phase of two binary linear coordinates as a square coefficient
array. Each entry needs just one dot product of two coordinate columns. -/
def walshQuadraticMatrix {A D : ℕ} (l r : Bits A →ₗ[ZMod 2] Bits D) :
    Matrix (Fin A) (Fin A) (ZMod 2) :=
  Matrix.of (fun i j => l (Pi.single i 1) ⬝ᵥ r (Pi.single j 1))

theorem walshQuadraticMatrix_eval {A D : ℕ} (l r : Bits A →ₗ[ZMod 2] Bits D)
    (x : Bits A) : x ⬝ᵥ (walshQuadraticMatrix l r *ᵥ x) = l x ⬝ᵥ r x := by
  change x ⬝ᵥ ((l.toMatrix'ᵀ * r.toMatrix') *ᵥ x) = _
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]

/-- Encode the quadratic coefficient array in row-major order. -/
def walshQuadraticRows {A : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2)) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => q i j == 1

theorem walshQuadraticRows_count {A : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2)) :
    (walshQuadraticRows q).length = A ∧
    ∀ row ∈ walshQuadraticRows q, row.length = A := by
  constructor
  · simp [walshQuadraticRows]
  · intro row h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    simp

#print axioms walshQuadraticMatrix_eval
#print axioms walshQuadraticRows_count

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
