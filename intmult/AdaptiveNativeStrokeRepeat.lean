/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment

namespace AdaptiveTape
namespace NativeSite.AstraMint.StrokeRepeat
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000

variable {I : Type} {R N k : I → ℕ} {xs : I → List Tally}

/-- Whole-list replication with varying tally `k i` and varying list
`xs i`: from the fitting paired source `(tally (k i), xs i)` and the
linear (in `k i`) cost `(k i + 1) * size (xs i)`, produce the flattened
replication.  This is replication of the whole list `xs i`, not a
per-entry replication.  No polynomial in `k i` beyond the stated linear
factor is charged: `Code.generate` is charged
`(length + 1) * size value` once for the whole list, and flattening is
an `Easy` (linear-size) operation. -/
theorem strokeRepeat_flatten
    (hsrc : Fits R N (fun i => (tally (k i), xs i)))
    (hc : Cost R N (fun i => (k i + 1) * size (xs i))) :
    Fast R N (fun i => (tally (k i), xs i))
      (fun i => (List.replicate (k i) (xs i)).flatten) := by
  let u : I → Tally × List Tally := fun i => (tally (k i), xs i)
  have hcost : Cost R N (fun i => ((u i).1.length + 1) * size (u i).2) := by
    simpa only [u, tally_length] using hc
  have hrep : Fast R N u (fun i => List.replicate (k i) (xs i)) := by
    have hgen := Fast.task hsrc hcost ((Code.generate (X := List Tally)).on u)
    exact hgen.eq (fun i => by simp only [u, tally_length])
  exact hrep.thenDo (Fast.easy hrep.finish Easy.flatten)

#print axioms strokeRepeat_flatten

end NativeSite.AstraMint.StrokeRepeat
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
