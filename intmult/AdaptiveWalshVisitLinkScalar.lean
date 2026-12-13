/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshEmittedRates

/-! # Scalar volume bound for the Walsh visit link

`nativeVolume k = 2^k * (2 * (componentBits k + 1))` (upstream
`PhysicalWalsh.GatherProgram.nativeVolume`) with
`componentBits k = 96 * k + 4` (upstream `FixedPoint.componentBits`).
Hence `k + 1 ≤ 2 * (componentBits k + 1)`, so as reals
`(k + 1) * 2^k ≤ nativeVolume k`, and `Real.sqrt (k + 1) ≤ Real.sqrt (2 + k)`
by monotonicity of the square root.  Multiplying gives the scalar bound,
and `2` times it gives the fixed-factor variant through `componentBits`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter
open PhysicalWalsh.GatherProgram
open scoped Topology

noncomputable section

/-- `(k + 1) ≤ 2 * (componentBits k + 1)` since `componentBits k = 96 * k + 4`. -/
theorem add_one_le_two_mul_componentBits_add_one (k : ℕ) :
    k + 1 ≤ 2 * (componentBits k + 1) := by
  have hcb : componentBits k = 96 * k + 4 := rfl
  rw [hcb]
  omega

/-- The native volume dominates `(k + 1) * 2^k` as a real number:
`nativeVolume k = 2^k * (2 * (componentBits k + 1))`. -/
theorem add_one_mul_two_pow_le_nativeVolume (k : ℕ) :
    ((k : ℝ) + 1) * (2 : ℝ) ^ k ≤ (nativeVolume k : ℝ) := by
  have hge : (k : ℝ) + 1 ≤ 2 * ((componentBits k : ℝ) + 1) := by
    have h := add_one_le_two_mul_componentBits_add_one k
    have h' : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (componentBits k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have hvol_eq : (nativeVolume k : ℝ) =
      (2 : ℝ) ^ k * (2 * ((componentBits k : ℝ) + 1)) := by
    unfold nativeVolume
    push_cast
    ring
  rw [hvol_eq]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  calc ((k : ℝ) + 1) * (2 : ℝ) ^ k
      = (2 : ℝ) ^ k * ((k : ℝ) + 1) := by ring
    _ ≤ (2 : ℝ) ^ k * (2 * ((componentBits k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hge hpow

/-- **Scalar bound:** `(k + 1) * 2^k * sqrt (k + 1) ≤ nativeVolume k * sqrt (2 + k)`. -/
theorem scalar_le_nativeVolume_sqrt (k : ℕ) :
    (k + 1 : ℝ) * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) ≤
      (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) := by
  have hsqrt : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (2 + (k : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hvol := add_one_mul_two_pow_le_nativeVolume k
  have hcast : ((k + 1 : ℝ)) = (k : ℝ) + 1 := by ring
  rw [hcast, show ((k + 1 : ℝ)) = (k : ℝ) + 1 from hcast]
  calc ((k : ℝ) + 1) * (2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1)
      ≤ (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) :=
        mul_le_mul hvol hsqrt (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- Fixed-factor variant through `componentBits`:
the scalar quantity is at most twice `nativeVolume k * sqrt (2 + k)`. -/
theorem scalar_le_two_mul_nativeVolume_sqrt (k : ℕ) :
    (k + 1 : ℝ) * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) ≤
      2 * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) := by
  have h := scalar_le_nativeVolume_sqrt k
  have hnn : (0 : ℝ) ≤ (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  linarith

#print axioms add_one_le_two_mul_componentBits_add_one
#print axioms add_one_mul_two_pow_le_nativeVolume
#print axioms scalar_le_nativeVolume_sqrt
#print axioms scalar_le_two_mul_nativeVolume_sqrt

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
