/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTaggedCall

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 510000
variable {I H X Y : Type} [Codec X] [Codec Y] [Codec H] {D : I → Type}
  {R N : I → ℕ} {h : I → H}

/-- Expand all the control rows while retaining their source indices, in
exact destination order. The row computation can reuse the packet registers. -/
theorem Fast.rankedRows (l : ∀ i, List (D i)) (rank : ∀ i, D i → Tally)
    (x : ∀ i, D i → X) (y : ∀ i, D i → Y)
    (len : Dom R (fun i => (l i).length)) (header : Fits R N h)
    (tags : Fits (fun j : Sigma D => R j.1) (fun j => N j.1) (fun j => rank j.1 j.2))
    (step : Fast (fun j : Sigma D => R j.1) (fun j => N j.1)
      (fun j => (h j.1,x j.1 j.2)) (fun j => y j.1 j.2)) :
    Fast R N (fun i => (h i,(l i).map (fun d => (rank i d,x i d))))
      (fun i => (l i).map (fun d => (rank i d,y i d))) :=
  Fast.sharedRows l (fun i d => (rank i d,x i d)) (fun i d => (rank i d,y i d))
    len header (step.keepTag tags)

#print axioms Fast.rankedRows
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
