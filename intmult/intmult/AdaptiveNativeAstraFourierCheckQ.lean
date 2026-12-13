/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPredict

/-! The ordinal left after removing the shift axis. -/
namespace AdaptiveTape.NativeFourier.Batch
noncomputable section
set_option maxHeartbeats 900000
variable (B : Batch)

def checkQ (j : Fin B.m) (z : Fin (B.span * B.S)) :=
  let h := finProdFinEquiv (m := B.span) (n := B.S)
  h ((h.symm z).1,B.swaps.Q j (h.symm z).2)

theorem checkQ_at (j : Fin B.m) (r : Fin B.span) (k : Fin B.S) :
    B.checkQ j (finProdFinEquiv (r,k)) = finProdFinEquiv (r,B.swaps.Q j k) := by
  simp only [checkQ,Equiv.symm_apply_apply]

theorem checkQ_global {n : ℕ} (hn : B.N = n) (j : Fin B.m) (i : Fin B.R)
    (z : Fin (B.span * B.S)) :
    B.addr hn (i,B.checkQ j z) = B.Q hn j (B.addr hn (i,z)) := by
  simp only [Q,Equiv.symm_apply_apply,checkQ]


theorem checkQ_involutive (j : Fin B.m) : Function.Involutive (B.checkQ j) := by
  intro z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [checkQ_at,checkQ_at,B.swaps.invol j]

#print axioms checkQ_global
#print axioms checkQ_involutive
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
