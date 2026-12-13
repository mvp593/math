/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexProgram
import AdaptiveWalshFlexBatch

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 420000
variable {X Y : Type} [Codec Y] {r : Regime X} {n : X → ℕ}

def indices (h : r.Has (fun i => tally (n i))) :
    Program r (A:=fun i => Fin (n i)) (fun i => List.finRange (n i)) Tally where
  tag _ j := tally j.val
  small := by
    apply (h.extent.map Sigma.fst).mono
    intro z
    change size (tally z.2.val) ≤ size (tally (n z.1))
    have := z.2.isLt
    simp only [size_tally,tally_length]; omega
  build := by
    have t := h.thenDo Iter.poly_line
    simp only [Iter.lined,List.ofFn_eq_map] at t
    exact t

/-- Compile a dependent finite table by asking only for a uniform entry
algorithm, with the original descriptor and the entry's unary index. -/
theorem tabulate (h : r.Has (fun i => tally (n i))) (v : (i : X) → Fin (n i) → Y)
    (entry : (indices h).item.Has (fun z => v z.1 z.2)) : r.Has (fun i => List.ofFn (v i)) := by
  let u (i : X) (j : Fin (n i)) := (indices h).item.header ⟨i,j⟩
  have input : r.Has (fun i => List.ofFn (u i)) := by
    simp only [List.ofFn_eq_map]; exact (indices h).plan
  obtain ⟨d,C,run⟩ := Mint.bounded_of_has entry
  let t i := C*(r.scale i+1)^d
  have step := batchRows (t:=t) u v run.forget
  have cost : Dom r.scale t := (Dom.const _ C).mul (((Dom.base _).add (Dom.const _ 1)).pow d)
  have len : Dom r.scale n := by
    apply h.extent.mono
    intro i
    change n i ≤ size (tally (n i))
    simp only [size_tally,tally_length]; omega
  exact input.chain ⟨_,(len.mul cost).add input.extent,step⟩

#print axioms tabulate
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
