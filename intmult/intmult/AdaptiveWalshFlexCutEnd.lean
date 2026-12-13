/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexHeads
import AdaptiveWalshFlexFreeKeys

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 460000
variable {d m n h c a : ℕ}

theorem heads_sub (x y : Raw m n) : heads (x-y) = heads x - heads y := rfl

def cutEnd (p q : Dual d n) (out : Bool) (u : Cut d h c)
    (dual : ∀ x y, x ⬝ᵥ y = walshSplitDot (p x) (q y))
    (axis : ∀ z, (u z).2 = 0 → (p z).1 = 0 ∧ (q z).1 = 0)
    (raw : Bits a ≃ₗ[ZMod 2] Raw m n)
    (slots : Bits a ≃ₗ[ZMod 2] Bits (h+h) × Bits (c+c) × Bits (m+m))
    (j : Fin (m+1)) : FreeEnd a (h+h) (c+c) (m+m) := by
  let phys (i : Fin (m+1)) := raw.trans (physicalLinear i p q)
  let chart (i : Fin (m+1)) := (phys i).trans (regroupFree m out u)
  have zero (x : Bits a) (e : (chart 0 x).2 = 0) : heads (raw x) = 0 :=
    pure_heads p q out u axis (raw x) 0 e
  refine { base := chart 0, alt := chart j, slots := slots,
           refPhase := phase (phys 0), altPhase := phase (phys j),
           fixed := ?_, constant := ?_ }
  · intro z
    let x := (chart 0).symm (z,0)
    have b : chart 0 x = (z,0) := LinearEquiv.apply_symm_apply _ _
    have same := same_physical p q (raw x) j 0 (zero x (by rw [b]))
    exact (congrArg (regroupFree m out u) same).trans b
  · intro x y e
    have hxy : (chart 0 (x-y)).2 = 0 := by rw [map_sub,Prod.snd_sub,e,sub_self]
    have t := zero _ hxy
    rw [map_sub,heads_sub,sub_eq_zero] at t
    exact (phase_change p q dual (raw x) j 0).trans (by rw [t]; exact (phase_change p q dual (raw y) j 0).symm)

#print axioms cutEnd
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
