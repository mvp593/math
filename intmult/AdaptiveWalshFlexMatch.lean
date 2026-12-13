/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRawKernel
import AdaptiveWalshFlexCutEnd

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
variable {n d m h c a : ℕ}

theorem cut_matches (p q : Dual d n) (out : Bool) (u : Cut d h c)
    (dual : ∀ x y, x ⬝ᵥ y = walshSplitDot (p x) (q y))
    (axis : ∀ z, (u z).2 = 0 → (p z).1 = 0 ∧ (q z).1 = 0)
    (raw : Bits a ≃ₗ[ZMod 2] Raw m n)
    (slots : Bits a ≃ₗ[ZMod 2] Bits (h+h) × Bits (c+c) × Bits (m+m))
    (j : Fin (m+1)) :
    let T := cutEnd p q out u dual axis raw slots
    Matches out u (raw.trans (physicalLinear j p q)) (T j) (T 0) := by
  intro T
  let phys (i : Fin (m+1)) := raw.trans (physicalLinear i p q)
  exact ⟨Eq.refl ((phys j).trans (regroupFree m out u)),Eq.refl (phase (phys j)),
    Eq.refl ((phys 0).trans (regroupFree m out u)),Eq.refl slots,Eq.refl (phase (phys 0))⟩

#print axioms cut_matches
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
