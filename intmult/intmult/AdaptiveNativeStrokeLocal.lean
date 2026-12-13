/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAllowance
import AdaptiveNativeAstraMintRequest

namespace AdaptiveTape.NativeSite.AstraMint.StrokeAllowance
open OAI.Computability.IntegerMultiplication Code
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec
open NativeAstraChart NativeAstraChart.Layout ReadyMint
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512
variable {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y}
  (cut param : I → ℕ) (h : ∀ u, Ready (cut u) (param u)) (i : ∀ u, WidePacket (cut u))

/-- Uniformize before restricting to a particular Ready clock. The fixed
constants in the mint-width estimate are needed here, not just per-clock Dom. -/
theorem uniform (run : Fast (fun u => 2 * mintWidth (m (Jb (h u) (i u))) + 1)
    (fun u => PP (h u) (i u) * TT (h u) (i u)) x y) :
    Fast (fun u => RR (h u) (i u)) (fun u => NN (h u) (i u)) x y := by
  refine converts ⟨1,11,?_⟩ (fun u => PT_le_NN (h u) (i u)) run
  intro u
  have a := mintWidth_le (h u) (i u)
  have b := clog_le_RR (h u) (i u)
  simp only [pow_one]; omega

/-- Apply the same compiled command at every address in any reached
subfamily, with the exponent chosen before `parameter`, `H` and `J`. -/
theorem localRequest (run : Fast (fun u => 2 * mintWidth (m (Jb (h u) (i u))) + 1)
    (fun u => PP (h u) (i u) * TT (h u) (i u)) x y) :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (a : J → I),
      (∀ j, RR (h (a j)) (i (a j)) ≤ RR H (w j)) →
      (∀ j, NN (h (a j)) (i (a j)) ≤ NN H (w j)) →
      Pass (fun j => budget parameter d (w j)) (fun j => x (a j)) (fun j => y (a j)) :=
  request (uniform cut param h i run)

#print axioms uniform
#print axioms localRequest
end
end AdaptiveTape.NativeSite.AstraMint.StrokeAllowance
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
