/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexContraction

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.FreeEnd
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization SynchronizedPair
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 540000
variable {n h c s : ℕ} (T : FreeEnd n c h s) (S : FreeEnd n h c s)

def pairing (y x : Bits n) := ((S.alt x).2.1 ⬝ᵥ (T.alt y).1) + ((T.alt y).2.1 ⬝ᵥ (S.alt x).1)

theorem phase_eq (y x : Bits n) (e : (T.alt y).2.2 = (S.alt x).2.2) :
    let z := pivot T S y x
    T.altPhase y y + pairing T S y x + S.altPhase x x =
    T.refPhase y y + ((T.base y).1 ⬝ᵥ (T.slots z).1) + (bridge T S).phase z +
      ((S.slots (link T S z)).1 ⬝ᵥ (S.base x).1) + S.refPhase x x := by
  intro z
  obtain ⟨a,b⟩ := (support T S z y x).mpr ⟨rfl,e⟩
  have k : T.keys z = ((S.alt x).2.1,(T.alt y).2) := T.keys.apply_symm_apply _
  have f : (T.slots z).1 = (S.alt x).2.1 := by rw [← T.fst,k]
  have g : (S.slots (link T S z)).1 = (T.alt y).2.1 := by rw [← S.fst,linked,k]
  unfold pairing
  rw [← f,← g,dotProduct_comm (T.base y).1]
  calc
    _ = (((T.slots z).1 ⬝ᵥ (T.alt y).1) + T.altPhase y y) +
        (((S.slots (link T S z)).1 ⬝ᵥ (S.alt x).1) + S.altPhase x x) := by abel
    _ = _ := by rw [← T.cost_eq _ _ a,← S.cost_eq _ _ b]; simp only [bridge]; abel

theorem exact_kernel (y x : Bits n) :
    (T.back.mat * (T.fourier * ((bridge T S).mat * S.fourier)) * S.front.mat) y x =
    character (T.altPhase y y) * (if (T.alt y).2.2 = (S.alt x).2.2 then
      (w : ℂ)^(c+h) * character (pairing T S y x) else 0) * character (S.altPhase x x) := by
  rw [contract]
  by_cases e : (T.alt y).2.2 = (S.alt x).2.2
  · obtain ⟨a,b⟩ := (support T S (pivot T S y x) y x).mpr ⟨rfl,e⟩
    unfold term fourier partialChart
    rw [T.unwire,S.unwire,if_pos a.symm,if_pos b,if_pos e,pow_add]
    have q := phase_eq T S y x e
    calc
      _ = (w : ℂ)^c * (w : ℂ)^h * character (T.altPhase y y + pairing T S y x + S.altPhase x x) := by
        rw [q]; simp only [character,AddChar.map_add_eq_mul]; ring
      _ = _ := by simp only [character,AddChar.map_add_eq_mul]; ring
  · rw [vanish T S y x _ (fun h => e h.2),if_neg e,mul_zero,mul_zero,zero_mul,zero_mul]

#print axioms exact_kernel
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.FreeEnd
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
