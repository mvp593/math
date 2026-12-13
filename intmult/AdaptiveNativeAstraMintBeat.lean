/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRequest
import AdaptiveNativeAstraMintScore

/-! Packet events for an entire predictor, at every packet of one clock.
The algebraic collector prefix is ghost data only; the wire carries two
canonical banks and a ticket from the schedule. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

def score : Score (WidePacket cutoff) where
  b i := (plan H i).B
  n i := (destBits H.clock i).length
  p i := Batch.modulus parameter i
  size i := (plan H i).size
  prime i := (modulus_spec parameter i).1
  odd i := by
    rw [Batch.modulus,AdaptiveNativeStagePrime.value_stagePrimeWord]
    exact AdaptiveNativeStagePrime.framePrime_odd _ _
  small i := (page H i).small
  context := H.clock.radices.context

open NativeAstraChart

def Performs {I : Type} (A : Score I) (E : I → ℕ) :=
    NativeAstraChart.Pass (fun v : Score.Beat A => E v.i)
      (fun v => (v.ticket,v.start,v.step.other)) Score.Beat.finish

theorem uniform : ∃ d, ∀ {I : Type} (A : Score I) (E : I → ℕ),
    NativeAstraChart.Fits E (bill (fun i => (A.b i).R) A.n d) →
    Performs A E := by
  obtain ⟨d,h⟩ := Step.update
  refine ⟨d,?_⟩
  intro I A E e
  obtain ⟨K,k⟩ := e
  have cost : NativeAstraChart.Fits (fun v : Score.Beat A => E v.i)
      (fun v => bill Step.R Step.N d v.step) := ⟨K,fun v => k v.i⟩
  exact Pass.ofTask (h.on Score.Beat.step) cost cost

theorem funded {I : Type} (A : Score I) (E : I → ℕ) (d : ℕ)
    (h : NativeAstraChart.Fits E (fun i => ((A.b i).N+1)*((A.b i).R+1)^d)) :
    NativeAstraChart.Fits E (bill (fun i => (A.b i).R) A.n d) :=
  h.mono (fun i => Nat.mul_le_mul_right _ (Nat.succ_le_succ (A.size i).ge))

theorem update : ∃ d, ∀ {k r : ℕ} (L : Ready k r),
    Performs (score L) (budget r d) := by
  obtain ⟨d,h⟩ := uniform
  refine ⟨d,?_⟩
  intro k r L
  exact h (score L) (budget r d) (funded (score L) (budget r d) d (paid L d))

#print axioms score
#print axioms update
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
