/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreeKeys
import AdaptiveWalshFlexCenter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.FreeEnd
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization SynchronizedPair
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
variable {n h c s : ℕ} (E : FreeEnd n h c s)

theorem cost_eq (z x : Bits n) (e : (E.slots z).2 = (E.base x).2) :
    E.cost z + ((E.slots z).1 ⬝ᵥ (E.base x).1) + E.refPhase x x =
    ((E.slots z).1 ⬝ᵥ (E.alt x).1) + E.altPhase x x := by
  have a : (E.base (E.wire z)).2 = (E.base x).2 := by rw [E.wire_eq,e]
  rw [cost,(E.fiber _ _ a).2,E.constant _ _ a,ShearBlock.delta,dotProduct_sub]
  calc
    _ = ((E.slots z).1 ⬝ᵥ (E.alt x).1) + E.altPhase x x + (E.refPhase x x + E.refPhase x x) := by abel
    _ = _ := by rw [ZModModule.add_self,add_zero]

variable (T : FreeEnd n c h s) (S : FreeEnd n h c s)

def term (y x z : Bits n) := T.fourier (T.wire.symm y) z *
  (character ((bridge T S).phase z) * S.fourier (link T S z) (S.wire.symm x))

theorem vanish (y x z : Bits n) (bad : ¬ (z = pivot T S y x ∧ (T.alt y).2.2 = (S.alt x).2.2)) :
    term T S y x z = 0 := by
  rw [← support] at bad
  unfold term fourier partialChart
  rw [T.unwire,S.unwire]
  by_cases e : (T.base y).2 = (T.slots z).2
  · rw [if_neg (show (S.slots (link T S z)).2 ≠ (S.base x).2 from fun a => bad ⟨e.symm,a⟩),mul_zero,mul_zero]
  · rw [if_neg e,zero_mul]

theorem contract (y x : Bits n) :
    (T.back.mat * (T.fourier * ((bridge T S).mat * S.fourier)) * S.front.mat) y x =
    character (T.refPhase y y) * term T S y x (pivot T S y x) * character (S.refPhase x x) := by
  rw [Port.sandwich]
  simp only [back,front,LinearEquiv.apply_symm_apply]
  congr 2
  rw [Matrix.mul_apply]
  have row (z : Bits n) : ((bridge T S).mat * S.fourier) z (S.wire.symm x) =
      character ((bridge T S).phase z) * S.fourier (link T S z) (S.wire.symm x) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single ((bridge T S).address z)]
    · simp [Signed.mat,bridge]
    · intro i _ hi; simp [Signed.mat,Ne.symm hi]
    · simp
  simp only [row]
  rw [Finset.sum_eq_single (pivot T S y x)]
  · rfl
  · intro z _ ne; exact vanish T S y x z (fun e => ne e.1)
  · simp

#print axioms cost_eq
#print axioms contract
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.FreeEnd
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
