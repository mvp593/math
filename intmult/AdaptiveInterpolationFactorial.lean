/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedWeights

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

private def factorialNodes (p : (Tally × Tally) × Tally) : List Word :=
  interpolationDeleteNodeWord (sharedSampleNodeWordPrefix p.1, [])

private def factorialStep (width : Tally) (node acc : Word) : Word :=
  longShortWordMul (width, acc, node)

/-- Generate the positive interpolation nodes on tape and multiply them
in order in the denominator register supplied by the caller. -/
def interpolationFactorialWord (p : (Tally × Tally) × Tally) : Word :=
  resize (p.2, (factorialNodes p).foldl (fun acc node => factorialStep p.2 node acc) [true])

private theorem factorialStep_bounded :
    ∃ time room, BoundedTask time room
      (fun p : Word × Tally × Word => send p)
      (fun p => send (p.2.1, factorialStep p.2.1 p.1 p.2.2)) := by
  let args (p : Word × Tally × Word) : LongShortInput := (p.2.1, p.2.2, p.1)
  have prep : Easy (fun p : Word × Tally × Word => (args p, p.2.1)) := by
    unfold args
    fun_prop
  let run := (longShortWordMul_bounded.on args).left (fun p => send p.2.1)
  let childOut (p : Word × Tally × Word) := (longShortWordMul (args p), p.2.1)
  have swap : Easy (fun p : Word × Tally => (p.2, p.1)) := Easy.exchange
  have middle := run.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => show (send (args p)).fork (send p.2.1) = send (args p,p.2.1) from rfl)
    (fun p => show (send (longShortWordMul (args p))).fork (send p.2.1) = send (childOut p) from rfl)
  exact ⟨_,_,((BoundedTask.of_time prep).compose middle).compose
    ((BoundedTask.of_time swap).on childOut)⟩

theorem interpolationFactorialWord_bounded :
    ∃ time room, BoundedTask time room
      (fun p : (Tally × Tally) × Tally => send p)
      (fun p => send (interpolationFactorialWord p)) := by
  let I := (Tally × Tally) × Tally
  let factorArgs (p : I) : Tally × (Tally × Tally) := (p.1.1,p.1.2,[])
  have prep : Easy (fun p : I => (factorArgs p, p.2)) := by
    unfold factorArgs
    fun_prop
  obtain ⟨_,_,nodes⟩ := interpolationGeneratedNumeratorFactors_bounded
  have nodeRun := (nodes.on factorArgs).left (fun p : I => send p.2)
  have framed := nodeRun.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => show (send (factorArgs p)).fork (send p.2) = send (factorArgs p,p.2) from rfl)
    (fun p => show (send (factorialNodes p)).fork (send p.2) = send (factorialNodes p,p.2) from rfl)
  obtain ⟨t,s,step⟩ := factorialStep_bounded
  obtain ⟨_,_,fold⟩ := sharedListAccumulatorFold_bounded t s [true] factorialStep step
  have finish : Easy (fun p : Tally × Word => resize p) := easy_resize Easy.identity
  let last (p : I) :=
    (p.2, (factorialNodes p).foldl (fun acc node => factorialStep p.2 node acc) [true])
  have assembled := ((BoundedTask.of_time prep).compose framed).compose
    (fold.on (fun p : I => (factorialNodes p,p.2)))
  exact ⟨_,_,assembled.compose ((BoundedTask.of_time finish).on last)⟩

private theorem factorialNodes_values (h d : ℕ) (fit : d + 1 ≤ 2 ^ h) (w : Tally) :
    (factorialNodes ((tally h, tally (d + 1)), w)).map value =
      (List.range (d + 1)).drop 1 := by
  unfold factorialNodes
  rw [interpolationDeleteNodeWord_map_value, sharedSampleNodeWordPrefix_values _ _ fit]
  simp [cutLists]

private theorem range_tail_product (d : ℕ) : ((List.range (d + 1)).drop 1).prod = d.factorial := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.drop_append, List.length_range,
      show 1 - (d + 1) = 0 by omega, List.drop_zero, List.prod_append, List.prod_singleton,
      ih, Nat.factorial_succ, Nat.mul_comm]

private theorem factorialStep_fold_value (width : Tally) (nodes : List Word) (acc : Word)
    (fit : value acc < 2 ^ width.length) :
    value (nodes.foldl (fun u node => factorialStep width node u) acc) =
      (value acc * (nodes.map value).prod) % 2 ^ width.length := by
  induction nodes generalizing acc with
  | nil => simpa only [List.foldl_nil, List.map_nil, List.prod_nil, Nat.mul_one] using
      (Nat.mod_eq_of_lt fit).symm
  | cons node nodes ih =>
    have result := longShortWordMul_low (width,acc,node)
    have fits : value (factorialStep width node acc) < 2 ^ width.length := by
      change value (longShortWordMul (width,acc,node)) < _
      rw [result.2]
      exact Nat.mod_lt _ (by positivity)
    rw [List.foldl_cons, ih _ fits, List.map_cons, List.prod_cons]
    change ((value (longShortWordMul (width,acc,node))) * _) % _ = _
    rw [result.2, Nat.mod_mul_mod, Nat.mul_assoc]

/-- The actual register contents are the factorial of the interpolation
degree, padded to the same width as the signed weight magnitudes. -/
theorem interpolationFactorialWord_exact (h d width : ℕ)
    (hnodes : d + 1 ≤ 2 ^ h) (hwidth : 0 < width) :
    interpolationFactorialWord ((tally h,tally (d + 1)),tally width) =
      short width d.factorial := by
  let nodes := factorialNodes ((tally h,tally (d + 1)),tally width)
  have one : value ([true] : Word) = 1 := rfl
  have oneFits : value ([true] : Word) < 2 ^ (tally width).length := by
    rw [one, tally_length]
    exact one_lt_pow' (by decide) (Nat.ne_zero_of_lt hwidth)
  have counts := factorialStep_fold_value (tally width) nodes [true] oneFits
  have contents : value (nodes.foldl
      (fun acc node => factorialStep (tally width) node acc) [true]) = d.factorial % 2 ^ width := by
    rw [counts, one, Nat.one_mul, tally_length]
    change ((factorialNodes ((tally h,tally (d + 1)),tally width)).map value).prod %
      2 ^ width = _
    rw [factorialNodes_values _ _ hnodes, range_tail_product]
  change resize (tally width, _) = short width d.factorial
  rw [show resize (tally width, nodes.foldl
      (fun acc node => factorialStep (tally width) node acc) [true]) =
      sized width (nodes.foldl (fun acc node => factorialStep (tally width) node acc) [true]) by
        simp [resize, sized]]
  apply word_inject
  · simp
  · rw [sized_low, value_short, contents, Nat.mod_mod]

#print axioms interpolationFactorialWord_bounded
#print axioms interpolationFactorialWord_exact

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
