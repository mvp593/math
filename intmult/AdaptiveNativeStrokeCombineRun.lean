/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeUniformMix
import AdaptiveNativeStrokeFullMix

namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {I : Type} {J : I → Type} (A : ∀ i, Score (J i))

theorem combineRun (s : ∀ i, Stroke (A i)) (x : ∀ i, (s i).Data)
    (y : ∀ i, Fin (s i).B.m → (s i).Data) {N : I → ℕ}
    (hn : ∀ i, (A i).n (s i).i ≤ N i) :
    Fast (fun i => (s i).B.R) N
      (fun i => (List.ofFn fun j : Fin (s i).B.m => ((s i).key j.succ,residueBuffer (y i j)),
        (s i).tickets,residueBuffer (x i)))
      (fun i => residueBuffer ((s i).combine (x i) (y i)).output) :=
  (uniformMix A (fun i => (s i).combine (x i) (y i))).enlarge hn

#print axioms combineRun
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
