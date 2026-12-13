/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment
import AdaptiveNativeAstraFourierMeasuring

namespace AdaptiveTape
namespace NativeSite.AstraMint.StrokeSpread
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000

variable {I X A Y : Type} [Codec X] [Codec A] [Codec Y]
  {R N k : I → ℕ} {x : I → X} {xs : I → List Tally}

/-- Length is bounded by encoded size, on the real tape encoding. -/
private theorem length_le_size (l : List Tally) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [size_cons, List.length_cons]
    have := size_pos a
    omega

/-- Zip two equal-length streams using the real `Code.zip_spec` tape task. -/
private theorem zipFast {a : I → List A} {b : I → List Y}
    (ha : Fast R N x a) (hb : Fast R N x b)
    (e : ∀ i, (a i).length = (b i).length) :
    Fast R N x (fun i => (a i).zip (b i)) := by
  have h := ha.pair hb
  exact h.thenDo (Fast.task h.finish h.finish
    (Code.zip_spec.on (fun i => ⟨(a i, b i), e i⟩)))

/-- The per-entry `Code.generate` charges along the replicated zip are
bounded by `(w + 1) * size l`: a long-run (full list) charge, not a
per-entry polynomial in `w`. -/
private theorem costBound (w : ℕ) (l : List Tally) :
    costSum (fun z : Tally × Tally => (z.1.length + 1) * size z.2)
      ((List.replicate l.length (tally w)).zip l) ≤ (w + 1) * size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons,
      costSum_cons, size_cons, tally_length]
    simp only
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Zipping the replicated tallies against the entries and generating each
replication gives the per-entry replication of the whole list. -/
private theorem copiesBound (w : ℕ) (l : List Tally) :
    ((List.replicate l.length (tally w)).zip l).map
      (fun z => List.replicate z.1.length z.2) = l.map (List.replicate w) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons,
      List.map_cons, List.map_cons, ih, tally_length]

/-- Grouped form: from the tally `k i` and the shorter tally list `xs i`,
uniformly generate `(xs i).map (List.replicate (k i))`.  The charges are
exactly `Cost` of `k i` (for the length product) bundled into
`Fast.lengths`, `Fits` of the paired zip (from the two `Fast` inputs), and
`Cost` of `k i * size (xs i)` for the mapped `Code.generate` step; no
`Dom` bound on `k i` is used. -/
theorem spreadGrouped
    (hk : Fast R N x (fun i => tally (k i)))
    (hl : Fast R N x xs)
    (hc : Cost R N (fun i => k i * size (xs i))) :
    Fast R N x (fun i => (xs i).map (List.replicate (k i))) := by
  have len : Fast R N x (fun i => tally (xs i).length) := by
    refine (hl.thenDo (Fast.easy hl.finish Easy.identity.ruler)).eq ?_
    intro i
    simp [tally, ruler, List.map_const']
  have hp : Cost R N (fun i => (xs i).length * k i) :=
    hc.mono (fun i => by
      rw [Nat.mul_comm ((xs i).length) (k i)]
      exact Nat.mul_le_mul_left _ (length_le_size (xs i)))
  have m := Fast.lengths len hk hp
  have h := zipFast m hl (fun i => List.length_replicate)
  have c' : Cost R N (fun i => (k i + 1) * size (xs i)) := by
    simp only [Nat.succ_mul]
    exact hc.add hl.finish
  have u := h.thenDo (Fast.task h.finish ((Cost.add h.finish c').mono
    (fun i => Nat.add_le_add_left (costBound (k i) (xs i)) _))
    ((Computes.mapping (Code.generate (X := Tally))).on
      (fun i => (List.replicate (xs i).length (tally (k i))).zip (xs i))))
  exact u.eq (fun i => copiesBound (k i) (xs i))

/-- Main spread theorem: the flattened list obtained by replicating each
tally entry of the shorter list `xs i` exactly `k i` times. -/
theorem spread
    (hk : Fast R N x (fun i => tally (k i)))
    (hl : Fast R N x xs)
    (hc : Cost R N (fun i => k i * size (xs i))) :
    Fast R N x (fun i => ((xs i).map (List.replicate (k i))).flatten) := by
  have h := spreadGrouped hk hl hc
  exact h.thenDo (Fast.easy h.finish Easy.flatten)

/-- Pair-source form matching the stated hypotheses literally: the source
is `(tally (k i), xs i)`, with `Cost` of `k`, `Fits` of the list, and
`Cost` of `k * size list` assumed; the `Fits` of the pair source and the
two projections are then derived, and `spread` above is applied. -/
theorem spreadOfPair
    (hc : Cost R N k)
    (hl : Fits R N xs)
    (hcost : Cost R N (fun i => k i * size (xs i))) :
    Fast R N (fun i => (tally (k i), xs i))
      (fun i => ((xs i).map (List.replicate (k i))).flatten) := by
  have hsrc : Fits R N (fun i => (tally (k i), xs i)) := hc.unary.pair hl
  exact spread (Fast.easy hsrc Easy.fst) (Fast.easy hsrc Easy.snd) hcost

#print axioms spreadGrouped
#print axioms spread
#print axioms spreadOfPair

end NativeSite.AstraMint.StrokeSpread
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
