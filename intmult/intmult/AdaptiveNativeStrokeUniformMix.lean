/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookMix
import AdaptiveNativeStrokeSharedRows

namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
variable {I : Type} {J : I → Type} (A : ∀ i, Score (J i))

/-- A single score across a family, so that the Fast exponent is uniform. -/
def totalScore : Score (Sigma J) where
  b u := (A u.1).b u.2
  n u := (A u.1).n u.2
  p u := (A u.1).p u.2
  size u := (A u.1).size u.2
  prime u := (A u.1).prime u.2
  odd u := (A u.1).odd u.2
  small u := (A u.1).small u.2
  context u := (A u.1).context u.2

def liftMix (i : I) (w : Stroke.Mix (A i)) : Stroke.Mix (totalScore A) :=
  ⟨⟨⟨i,w.u.i⟩,w.u.s,w.u.x⟩,w.feed⟩

theorem uniformMix (w : ∀ i, Stroke.Mix (A i)) :
    Fast (fun i => (w i).R) (fun i => (w i).N)
      (fun i => (w i).input) (fun i => residueBuffer (w i).output) :=
  (Stroke.Mix.task (totalScore A)).on (fun i => liftMix A i (w i))

#print axioms uniformMix
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
