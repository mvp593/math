/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDisplay

namespace AdaptiveTape.NativeAstraChart.Pass
open OAI.Computability.IntegerMultiplication Code
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeSite.AstraMint.ReadyMint
noncomputable section
variable {I A B X Y Z : Type} [Codec A] [Codec B] [Codec X] [Codec Y] [Codec Z]
  {E : I → ℕ} {a : I → A} {b : I → B} {x : I → X} {y : I → Y} {z : I → Z}

/-- Pull the state-independent portion out of the bank-run ABI. -/
theorem header (h : Pass E (fun i => (a i,b i,x i,y i)) z) :
    Pass E (fun i => ((a i,b i,x i),y i)) z := by
  have start : Fits E (fun i => size ((a i,b i,x i),y i)) := by
    refine h.counts.1.mono ?_
    intro i; simp only [size_prod]; omega
  exact (easy start (fun q : (A × B × X) × Y => (q.1.1,q.1.2.1,q.1.2.2,q.2))
    (Easy.fst.fstCompose.pair (Easy.fst.sndCompose.fstCompose.pair
      (Easy.fst.sndCompose.sndCompose.pair Easy.snd)))).trans h

theorem promote {cutoff parameter d e : ℕ} {w : I → WidePacket cutoff}
    (h : Pass (fun i => budget parameter d (w i)) x y) (de : d ≤ e) :
    Pass (fun i => budget parameter e (w i)) x y := by
  have pay : Fits (fun i => budget parameter e (w i)) (fun i => budget parameter d (w i)) := by
    refine ⟨1,fun i => ?_⟩
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) de)).trans (Nat.le_succ _)
  exact ofTask h pay pay

#print axioms header
#print axioms promote
end
end AdaptiveTape.NativeAstraChart.Pass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
