/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintFinale

/-! A single launch interface for the two fixed exponents and the open
exchange tariff. Dynamic dispatch and reachability are already discharged
by the nested Score traces. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} {E Q D F G : I → ℕ} {t : Beat A → List Packet}

def Live (A : Score I) (E : I → ℕ) :=
  ∀ x : A.Family, NativeAstraChart.Fits E (fun i => Code.size (A.start x i))

def PlaysAll (A : Score I) (G : I → ℕ) (t : Beat A → List Packet) :=
  ∀ x : A.Family, Ribbon G (A.start x) (fun i => (A.endState x i).2) (A.trace t x)

theorem launch (a : ReadyMint.Performs A Q) (b : Scheduled A D) (c : Replies A F t)
    (d : Live A F) (hq : ∀ i, Q i ≤ E i) (hd : ∀ i, D i ≤ E i) (hf : ∀ i, F i ≤ E i)
    (hp : NativeAstraChart.Fits G (A.outer E)) : PlaysAll A G t := by
  have e : Scheduled A E := BoundedTask.mono b hd hd
  have q : ReadyMint.Performs A E := BoundedTask.mono a (fun v : Beat A => hq v.i) (fun v => hq v.i)
  have replies : Replies A E t := by
    unfold Replies at c ⊢
    exact c.reprice ((NativeAstraChart.Fits.budget _).mono (fun v => hf v.i))
  have live : Live A E := by
    intro x; obtain ⟨K,k⟩ := d x
    exact ⟨K,fun i => (k i).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hf i)))⟩
  have hm : NativeAstraChart.Fits E (fun i => Code.size (A.context i)) := by
    unfold Scheduled at e; exact e.counts.1
  intro x
  have r := perform (pulse q hm replies) e x (live x) (live (fun i => (A.b i).sweep (A.size i) (x i)))
  exact (r.reprice hp).post Prod.snd Easy.snd

#print axioms launch
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
