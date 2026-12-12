/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Joint
import Submission.CatalanMeasure.GenD.Analytic.ShiftedDecay

namespace Astra
open Polynomial OAI.InternalCatalan Set Finset MeasureTheory Matrix Filter CatalanMeasure.Parametric
open CatalanMeasure CatalanMeasure.GenD.Analytic
open scoped Topology BigOperators
noncomputable section

abbrev J (P : Parameters) (N : ℕ) := (P.n0-P.g0)*N
abbrev nodesW (P : Parameters) (τ : (N : ℕ) → Fin (J P N) → ℝ) (N : ℕ) {m : ℕ}
    (a : Fin m → Fin (J P N)) := pickW (Matrix.of (nodeAtomWeights P τ N)) a

def Good (P : Parameters) (τ : (N : ℕ) → Fin (J P N) → ℝ) (δ : ℝ → ℝ)
    (N p m : ℕ) (w : ℝ) :=
  ∀ (s : Fin p → ℝ), (∀ j, s j ∈ Ioo (0 : ℝ) 1) → ∀ (a : Fin m → Fin (J P N)) (j i : Fin m),
    |(rowCommonFactor P N).eval (τ N (a j))| *
      ((m:ℝ) * |residual s (nodesW P τ N a) j i|) ≤
        phys s * ((N:ℝ) * Real.exp ((w + δ (τ N (a j))) * N))

def Point (P : Parameters) (τ : (N : ℕ) → Fin (J P N) → ℝ) (G : ℝ → Prop) (target ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ (p m : ℕ) (hpm : p + m = P.n N)
      (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ) (a : Fin m → Fin (J P N)),
      Function.Injective a →
      (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
      (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) → (∀ j, G (y j)) →
      (∀ i, s i ∈ Ioo (0 : ℝ) 1) → Function.Injective (Fin.append x y) → Function.Injective s →
      (∀ j, realCoordinateInv (y j) = τ N (a j)) →
      |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
        (nodesW P τ N a) (realCoordinateInv ∘ x) s| ≤
      sheetPrefactor P N * (5 * (N : ℝ)) ^ m *
        Real.exp (((P.n0 : ℝ) * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) + ρ * N * m)
end
end Astra
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
