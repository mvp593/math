/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePassRoute
import AdaptiveNativeStageSeq

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter}

theorem Stock.Acts.thenDo {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    {x : Stock cutoff parameter X} {y : Stock cutoff parameter Y} {z : Stock cutoff parameter Z}
    (h : x.Acts y) (g : y.Acts z) : x.Acts z := by
  obtain ⟨r,⟨hr⟩⟩ := h
  obtain ⟨s,⟨hs⟩⟩ := g
  exact ⟨r.seq s,hr.seq hs⟩

namespace RunData
variable (a : RunData D)

/-- Four predictor visits (X, PX, P²X and Z), one solve. All saved data
are physical tape subtrees. No stage is charged for the internals of a
callback; the proof composes the actual ordered lists of packets. -/
theorem before (p : a.Passes) :
    ∃ r : D.BeforeRepair a.b, Nonempty (FieldMeter r parameter) := by
  have h1 := (forkX D).thenDo (p.p₁.keep (inputX (D := D)))
  have h2 := (h1.thenDo a.toSolve).thenDo (p.solve.keep (D.metaStock.pair a.px))
  have h3 := (h2.thenDo a.toSquare).thenDo (p.p₂.keep a.later)
  have h4 := (h3.thenDo a.toCube).thenDo (p.p₃.keep a.later)
  have h5 := (h4.thenDo a.toPz).thenDo (p.pz.keep a.last)
  exact h5.thenDo a.toBack

#print axioms before
end RunData
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
