/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFold
import AdaptiveSignedReconstruct
import AdaptiveInterpolationSignedUpdate
import CarrySplit
import OAI.Computability.IntegerMultiplication.Code.Iter

/-! Bounded serial execution of the actual radix-width carry scan on wide
coefficient words. The radix is explicit input and remains independent of the
coefficient encoding width. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def radixCarryUpdate (width : Tally) (coefficient : Word)
    (state : Word × List Word) : Word × List Word :=
  let step := binaryCarryStep (width, coefficient, state.1)
  (step.2, step.1 :: state.2)

def radixCarryFoldOutput (coefficients : List Word) (width : Tally) :
    List Word × Word :=
  let state := coefficients.foldl (fun state coefficient =>
    radixCarryUpdate width coefficient state) ([], [])
  (state.2.reverse, state.1)

private theorem radixCarryFold_matches_scan (width : Tally) :
    ∀ (coefficients : List Word) (carry : Word) (output : List Word),
      coefficients.foldl (fun state coefficient =>
        radixCarryUpdate width coefficient state) (carry, output) =
        ((binaryCarryScan width coefficients carry).2,
          (binaryCarryScan width coefficients carry).1.reverse ++ output) := by
  intro coefficients
  induction coefficients with
  | nil => intro carry output; simp [binaryCarryScan]
  | cons coefficient rest ih =>
      intro carry output
      simp only [List.foldl_cons]
      let step := binaryCarryStep (width, coefficient, carry)
      change List.foldl (fun state coefficient =>
        radixCarryUpdate width coefficient state) (step.2, step.1 :: output) rest =
        ((binaryCarryScan width (coefficient :: rest) carry).2,
          (binaryCarryScan width (coefficient :: rest) carry).1.reverse ++ output)
      simpa [binaryCarryScan, step, List.reverse_cons, List.append_assoc] using
        (ih step.2 (step.1 :: output))

theorem radixCarryFoldOutput_eq_scan (coefficients : List Word)
    (width : Tally) :
    radixCarryFoldOutput coefficients width = binaryCarryScan width coefficients [] := by
  have h := radixCarryFold_matches_scan width coefficients [] []
  simpa [radixCarryFoldOutput] using congrArg
    (fun state : Word × List Word => (state.2.reverse, state.1)) h

/-- The actual radix scan is a bounded serial task on a bank of wide
coefficient words. The unary radix width is input data and is used directly by
each add/cut transition. -/
theorem radixCarryFold_bounded :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : List Word × Tally => send p)
      (fun p => send (radixCarryFoldOutput p.1 p.2)) := by
  let consume : BoundedTask
      (fun p : Word × (Tally × (Word × List Word)) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, radixCarryUpdate p.2.1 p.1 p.2.2)) := by
    have h : Easy (fun p : Word × (Tally × (Word × List Word)) =>
        (p.2.1, radixCarryUpdate p.2.1 p.1 p.2.2)) := by
      unfold radixCarryUpdate
      fun_prop
    exact (BoundedTask.of_time h).conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded
      (fun p : Word × (Tally × (Word × List Word)) => size p)
      (fun p => (send p).count + size p) ([], [])
      (radixCarryUpdate · · ·) consume
  let finish : Easy (fun p : Tally × (Word × List Word) =>
      (p.2.2.reverse, p.2.1)) := by fun_prop
  have finishTask := BoundedTask.of_time finish
  let runFold (p : List Word × Tally) :=
    p.1.foldl (fun state coefficient => radixCarryUpdate p.2 coefficient state)
      ([], [])
  have composed := fold.compose (finishTask.on fun p : List Word × Tally =>
    (p.2, runFold p))
  refine ⟨(fun p => foldTime p + size (p.2, runFold p)),
    (fun p => max (foldSpace p) ((send (p.2, runFold p)).count +
      size (p.2, runFold p))), ?_⟩
  exact composed.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send (radixCarryFoldOutput p.1 p.2) =
        send (radixCarryFoldOutput p.1 p.2)
      rfl)

/-- Finish the bounded radix scan by flattening its digit words. -/
theorem radixCarryFlattenedOutput_bounded :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : List Word × Tally => send p)
      (fun p => send (radixCarryFoldOutput p.1 p.2).1.flatten) := by
  obtain ⟨scanTime, scanSpace, scan⟩ := radixCarryFold_bounded
  let finish : Easy (fun p : List Word × Word => p.1.flatten) := by fun_prop
  have finishTask := BoundedTask.of_time finish
  have composed := scan.compose (finishTask.on
    (fun p : List Word × Tally => radixCarryFoldOutput p.1 p.2))
  exact ⟨_, _, composed⟩

/-- The exact padded product value for the signed reconstruction stream,
now expressed through the bounded radix executor. -/
theorem radixCarryFold_signedProduct_padded2n
    (xs ys : List ℕ) (u r : ℕ) (hr : 0 < r) (hu : 0 < u)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    let coeff := (signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
    let coefficientWidth := tally (2 * u + Nat.clog 2 r + 1)
    let radixWidth := tally u
    let coeffWords := coeff.map (short coefficientWidth.length)
    let words := (radixCarryFoldOutput coeffWords radixWidth).1
    words.flatten.length = 2 * (u * r) ∧
      (short (2 * (u * r)) (value words.flatten)).length = 2 * (u * r) ∧
      value (short (2 * (u * r)) (value words.flatten)) =
        littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
  simpa only [radixCarryFoldOutput_eq_scan] using
    signedProductCarryScan_padded2n xs ys u r hr hu hxlen hylen hx hy

def signedBankWeightUpdate (bank : List Word)
    (node : Tally × (Bool × Word))
    (state : Tally × (Bool × Word)) : Tally × (Bool × Word) :=
  (state.1, signedMagnitudeMerge state.1
    (state.2, (node.2.1,
      longShortWordMul (state.1, Iter.pick default (bank, node.1), node.2.2))))

def signedBankWeightFold (nodes : List (Tally × (Bool × Word))) (bank : List Word) (initial : Tally × (Bool × Word)) :=
  nodes.foldl (fun state node => signedBankWeightUpdate bank node state) initial


/-- Arithmetic contract for one indexed sample/weight update. Every width and
no-overflow side condition is exposed so callers can derive it from the
generated interpolation row bounds. -/
theorem signedBankWeightUpdate_value_correct
    (bank : List Word) (node : Tally × (Bool × Word))
    (state : Tally × (Bool × Word))
    (hfit : (Iter.pick (default : Word) (bank, node.1)).length +
      node.2.2.length ≤ state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word) (bank, node.1)) *
      value node.2.2 < 2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word) (bank, node.1)) *
        value node.2.2 < 2 ^ state.1.length) :
    signedMagnitudeValue (signedBankWeightUpdate bank node state).2 =
      signedMagnitudeValue state.2 +
        (if node.2.1 then
          -((value (Iter.pick (default : Word) (bank, node.1)) *
            value node.2.2 : ℕ) : ℤ)
        else ((value (Iter.pick (default : Word) (bank, node.1)) *
          value node.2.2 : ℕ) : ℤ)) := by
  let input : SignedMagnitudeUpdateInput :=
    (Iter.pick (default : Word) (bank, node.1),
      (state.1, (state.2, (node.2.1, node.2.2))))
  have h := signedMagnitudeUpdate_value_correct input hfit hacc hprod hsum
  simpa [input, signedBankWeightUpdate] using h
/-- A single-coefficient scan over a retained ordered sample bank and an
already generated indexed weight row. The sample bank is shared fold data;
each row entry carries only its sample index and signed weight. -/
theorem signedIndexedWeightBankFold_bounded
    (initial : Tally × (Bool × Word)) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun p : List (Tally × (Bool × Word)) × List Word => send p)
      (fun p => send (signedBankWeightFold p.1 p.2 initial)) := by
  obtain ⟨updateTime, updateSpace, weighted⟩ :=
    signedMagnitudeWeightedUpdate_bounded (A := Tally × (Bool × Word))
      (D := List Word) (term := fun node => node.2) (by fun_prop)
  let prepare (p : (Tally × (Bool × Word)) ×
      (List Word × (Tally × (Bool × Word)))) :=
    (Iter.pick (default : Word) (p.2.1, p.1.1),
      (p.1, (p.2.1, p.2.2)))
  have prepareEasy : Easy prepare := by
    have hpair : Easy (fun p : (Tally × (Bool × Word)) ×
        (List Word × (Tally × (Bool × Word))) => (p.2.1, p.1.1)) := by
      fun_prop
    have hlookup : Easy (fun q : List Word × Tally =>
        Iter.pick (default : Word) q) := Iter.facile (x := (default : Word))
    have hpick := hpair.compose hlookup
    unfold prepare
    fun_prop
  have prepareTask0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : (Tally × (Bool × Word)) ×
        (List Word × (Tally × (Bool × Word))) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (prepare p)) :=
    prepareTask0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by exact send_prod p) (fun _ => rfl)
  let consumeTime := fun p : (Tally × (Bool × Word)) ×
      (List Word × (Tally × (Bool × Word))) => size p + updateTime (prepare p)
  let consumeSpace := fun p : (Tally × (Bool × Word)) ×
      (List Word × (Tally × (Bool × Word))) =>
    max ((send p).count + size p) (updateSpace (prepare p))
  have consume : BoundedTask consumeTime consumeSpace
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (p.2.1, signedBankWeightUpdate p.2.1 p.1 p.2.2)) := by
    have combined := prepareTask.compose (weighted.on prepare)
    exact combined.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun p => by simp [prepare, signedBankWeightUpdate, send_prod])
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded
      consumeTime consumeSpace initial signedBankWeightUpdate consume
  let finish : Easy (fun p : List Word × (Tally × (Bool × Word)) => p.2) := by
    fun_prop
  have finishTask := BoundedTask.of_time finish
  have composed := fold.compose (finishTask.on fun p :
      List (Tally × (Bool × Word)) × List Word =>
        (p.2, signedBankWeightFold p.1 p.2 initial))
  exact ⟨_, _, composed⟩

def signedBankWeightTerm (bank : List Word)
    (node : Tally × (Bool × Word)) : ℤ :=
  if node.2.1 then
    -((value (Iter.pick (default : Word) (bank, node.1)) *
      value node.2.2 : ℕ) : ℤ)
  else
    ((value (Iter.pick (default : Word) (bank, node.1)) *
      value node.2.2 : ℕ) : ℤ)

/-- If a caller proves an invariant that keeps every signed update in range,
the physical row fold's signed value is the exact sum of its sample/weight
products. This separates the generated-row numeric obligations from the
bounded executor proof. -/
theorem signedBankWeightFold_value_of_stepInvariant
    (bank : List Word) (nodes : List (Tally × (Bool × Word)))
    (initial : Tally × (Bool × Word)) (P : Tally × (Bool × Word) → Prop)
    (hinitial : P initial)
    (hstep : ∀ state node, P state →
      P (signedBankWeightUpdate bank node state) ∧
        signedMagnitudeValue (signedBankWeightUpdate bank node state).2 =
          signedMagnitudeValue state.2 + signedBankWeightTerm bank node) :
    P (signedBankWeightFold nodes bank initial) ∧
      signedMagnitudeValue (signedBankWeightFold nodes bank initial).2 =
        signedMagnitudeValue initial.2 + (nodes.map (signedBankWeightTerm bank)).sum := by
  induction nodes generalizing initial with
  | nil => simpa [signedBankWeightFold]
  | cons node rest ih =>
      simp only [signedBankWeightFold, List.foldl_cons]
      have hfirst := hstep initial node hinitial
      have htail := ih (signedBankWeightUpdate bank node initial) hfirst.1
      refine ⟨htail.1, ?_⟩
      change signedMagnitudeValue (signedBankWeightFold rest bank (signedBankWeightUpdate bank node initial)).2 = _
      rw [htail.2, hfirst.2]
      simp [List.map, add_assoc]

/-- Signed-magnitude words use a leading sign bit followed by little-endian
magnitude bits. This wrapper is an internal table encoding, not the machine's
external operand convention. -/
def interpolationSignedEncode (x : Bool × Word) : Word := x.1 :: x.2

def interpolationSignedDecode (x : Word) : Bool × Word :=
  let parts := cutLists (tally 1, x)
  (x.headD false, parts.2)

def interpolationSignedZero : Word := interpolationSignedEncode (false, [])

theorem interpolationSignedDecode_encode (x : Bool × Word) :
    interpolationSignedDecode (interpolationSignedEncode x) = x := by
  cases x with
  | mk sign mag => simp [interpolationSignedDecode, interpolationSignedEncode, cutLists]

def interpolationFactorNodes (row : List Word) :
    List (Word × Word) :=
  List.zip (interpolationSignedZero :: row) (row ++ [interpolationSignedZero])

abbrev InterpolationFactorPairInput :=
  {p : List Word × List Word // p.1.length = p.2.length}

instance : Codec InterpolationFactorPairInput :=
  ⟨fun p => send p.1⟩

def interpolationFactorPairLists (row : List Word) : List Word × List Word :=
  (interpolationSignedZero :: row, row ++ [interpolationSignedZero])

def interpolationFactorPairInput (row : List Word) : InterpolationFactorPairInput :=
  ⟨interpolationFactorPairLists row, by
    simp [interpolationFactorPairLists]⟩

theorem interpolationFactorNodes_bounded :
    ∃ time space, BoundedTask time space
      (fun row : List Word => send row)
      (fun row => send (interpolationFactorNodes row)) := by
  have prepareEasy : Easy interpolationFactorPairLists := by
    unfold interpolationFactorPairLists interpolationSignedZero interpolationSignedEncode
    fun_prop
  have prepare0 := BoundedTask.of_time prepareEasy
  have prepare : BoundedTask
      (fun row : List Word => size row)
      (fun row => (send row).count + size row)
      (fun row => send row) (fun row => send (interpolationFactorPairLists row)) := by
    exact prepare0.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have zip0 := BoundedTask.of_time
    (OAI.Computability.IntegerMultiplication.Code.zip_spec.on interpolationFactorPairInput)
  have zip : BoundedTask
      (fun row : List Word => size (interpolationFactorPairLists row))
      (fun row => (send (interpolationFactorPairLists row)).count +
        size (interpolationFactorPairLists row))
      (fun row => send (interpolationFactorPairLists row))
      (fun row => send ((interpolationFactorPairLists row).1.zip
        (interpolationFactorPairLists row).2)) := by
    exact zip0.conform (fun _ => rfl) (fun _ => rfl)
      (fun row => by simp [interpolationFactorPairInput, interpolationFactorPairLists])
      (fun _ => rfl)
  let full := prepare.compose zip
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun row => by
      simp [interpolationFactorNodes, interpolationFactorPairLists])⟩

def interpolationFactorTerm (node : Word × Word) : Bool × Word :=
  let current := interpolationSignedDecode node.2
  (!current.1, current.2)

@[fun_prop] theorem interpolationSignedDecode_easy : Easy interpolationSignedDecode := by
  unfold interpolationSignedDecode
  have hpair : Easy (fun x : Word => (tally 1, x)) := by fun_prop
  have hcut := hpair.compose (easy_cut Easy.identity)
  have hsign : Easy (fun x : Word => x.headD false) := Iter.leader false
  fun_prop

@[fun_prop] theorem interpolationFactorTerm_easy : Easy interpolationFactorTerm := by
  unfold interpolationFactorTerm
  have hdecode : Easy (fun node : Word × Word => interpolationSignedDecode node.2) :=
    (Easy.snd).compose interpolationSignedDecode_easy
  fun_prop

/-- One coefficient of P(X)*(X-factor) is previousCoefficient minus
factor*currentCoefficient. -/
def interpolationFactorResult (factor : Word) (width : Tally)
    (node : Word × Word) : Word :=
  let previous := interpolationSignedDecode node.1
  let term := interpolationFactorTerm node
  interpolationSignedEncode
    (signedMagnitudeMerge width
      (previous, (term.1, longShortWordMul (width, factor, term.2))))

/-- Exact integer meaning of one emitted factor coefficient, with the three
no-overflow obligations kept explicit for the caller's coefficient bounds. -/
theorem interpolationFactorResult_value_correct (factor : Word) (width : Tally)
    (node : Word × Word)
    (hfit : factor.length + (interpolationFactorTerm node).2.length ≤ width.length)
    (hacc : value (interpolationSignedDecode node.1).2 < 2 ^ width.length)
    (hprod : value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length)
    (hsum : value (interpolationSignedDecode node.1).2 +
      value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length) :
    signedMagnitudeValue (interpolationSignedDecode
      (interpolationFactorResult factor width node)) =
      signedMagnitudeValue (interpolationSignedDecode node.1) -
        (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2) := by
  let previous := interpolationSignedDecode node.1
  let current := interpolationSignedDecode node.2
  let term := interpolationFactorTerm node
  have htermEq : term = (!current.1, current.2) := by rfl
  have hmul := longShortWordMul_correct (width, (factor, term.2)) hfit
  have hterm : value (longShortWordMul (width, (factor, term.2))) < 2 ^ width.length := by
    rw [hmul.2]
    exact hprod
  have hsum' : value previous.2 +
      value (longShortWordMul (width, (factor, term.2))) < 2 ^ width.length := by
    rw [hmul.2]
    exact hsum
  have hmerge := signedMagnitudeMerge_value_of_bounds width previous
    (term.1, longShortWordMul (width, (factor, term.2))) hacc hterm hsum'
  have hdecode := interpolationSignedDecode_encode
    (signedMagnitudeMerge width
      (previous, (term.1, longShortWordMul (width, (factor, term.2)))))
  have htermSign : signedMagnitudeValue term = -signedMagnitudeValue current := by
    rw [htermEq]
    cases hsign : current.1 <;> simp [signedMagnitudeValue, hsign, current]
  have hmulval := hmul.2
  rw [htermEq] at hmulval
  have hmulSigned : signedMagnitudeValue
      (term.1, longShortWordMul (width, (factor, term.2))) =
      signedMagnitudeValue term * (value factor : ℤ) := by
    rw [htermEq]
    cases hsign : current.1 <;>
      simp [signedMagnitudeValue, current, hmulval, hsign] <;> ring
  unfold interpolationFactorResult
  rw [interpolationSignedDecode_encode, hmerge, hmulSigned]
  rw [htermSign]
  ring

/-- A real bounded per-entry factor update. It invokes LongShortMul and the
signed merge for one adjacent coefficient pair. -/
theorem interpolationFactorEntry_bounded (factor : Word) (width : Tally) :
    ∃ time space, BoundedTask time space
      (fun node : Word × Word => send node)
      (fun node => send (interpolationFactorResult factor width node)) := by
  obtain ⟨updateTime, updateSpace, weighted⟩ :=
    signedMagnitudeWeightedUpdate_bounded (A := Word × Word) (D := Unit)
      (term := interpolationFactorTerm) interpolationFactorTerm_easy
  let prepare (node : Word × Word) :=
    (factor, (node,
      ((), (width, interpolationSignedDecode node.1))))
  have prepareEasy : Easy prepare := by
    unfold prepare
    fun_prop
  have prepareTask := BoundedTask.of_time prepareEasy
  let finish : Easy (fun p : Unit × (Tally × (Bool × Word)) =>
      interpolationSignedEncode p.2.2) := by
    unfold interpolationSignedEncode
    fun_prop
  have finishTask := BoundedTask.of_time finish
  let call := prepareTask.compose (weighted.on prepare)
  let finishOn := finishTask.on (fun node : Word × Word =>
    ((), (width, signedMagnitudeMerge width
      (interpolationSignedDecode node.1,
        (interpolationFactorTerm node).1,
        longShortWordMul (width, factor, (interpolationFactorTerm node).2)))))
  let full := call.compose finishOn
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun node => by
      simp [prepare, finish, interpolationFactorResult,
        interpolationFactorTerm, signedBankWeightUpdate, send_prod])⟩

/-- Uniform factor entry: factor and register width are tape data, so one
compiled command can be reused across all factors in a Lagrange numerator. -/
theorem interpolationFactorDynamicEntry_bounded :
    ∃ time space, BoundedTask time space
      (fun p : Word × (Tally × (Word × Word)) => send p)
      (fun p => send (interpolationFactorResult p.1 p.2.1 p.2.2)) := by
  obtain ⟨updateTime, updateSpace, weighted⟩ :=
    signedMagnitudeWeightedUpdate_bounded (A := Word × Word) (D := Unit)
      (term := interpolationFactorTerm) interpolationFactorTerm_easy
  let prepare (p : Word × (Tally × (Word × Word))) :=
    (p.1, (p.2.2, ((), (p.2.1, interpolationSignedDecode p.2.2.1))))
  have prepareEasy : Easy prepare := by
    unfold prepare
    fun_prop
  have prepareTask := BoundedTask.of_time prepareEasy
  let finish : Easy (fun p : Unit × (Tally × (Bool × Word)) =>
      interpolationSignedEncode p.2.2) := by
    unfold interpolationSignedEncode
    fun_prop
  have finishTask := BoundedTask.of_time finish
  let first := prepareTask.compose (weighted.on prepare)
  let finishOn := finishTask.on (fun p : Word × (Tally × (Word × Word)) =>
    ((), (p.2.1, signedMagnitudeMerge p.2.1
      (interpolationSignedDecode p.2.2.1,
        (interpolationFactorTerm p.2.2).1,
        longShortWordMul (p.2.1, p.1, (interpolationFactorTerm p.2.2).2)))))
  let full := first.compose finishOn
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      simp [prepare, finish, interpolationFactorResult, interpolationFactorTerm,
        send_prod])⟩

/-- Run one generated factor over its adjacent coefficient-pair table. The
table is explicitly retained as input. Each coefficient uses the bounded
LongShortMul/signed-merge entry task, and the final reverse restores ascending
coefficient order. -/
theorem interpolationFactorPairPass_bounded (factor : Word) (width : Tally) :
    ∃ time space, BoundedTask time space
      (fun nodes : List (Word × Word) => send nodes)
      (fun nodes => send (nodes.map (interpolationFactorResult factor width))) := by
  obtain ⟨entryTime, entrySpace, entry⟩ := interpolationFactorEntry_bounded factor width
  let update (_ : Unit) (node : Word × Word) (acc : List Word) :=
    interpolationFactorResult factor width node :: acc
  let finish (p : Word × (Unit × List Word)) :=
    ((), p.1 :: p.2.2)
  have finishEasy : Easy finish := by
    unfold finish
    fun_prop
  have finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : Word × (Unit × List Word) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) := by
    exact finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let consumeTime (p : (Word × Word) × (Unit × List Word)) :=
    entryTime p.1 + size (interpolationFactorResult factor width p.1, p.2)
  let consumeSpace (p : (Word × Word) × (Unit × List Word)) :=
    max (entrySpace p.1 + (send p.2).count)
      ((send (interpolationFactorResult factor width p.1, p.2)).count +
        size (interpolationFactorResult factor width p.1, p.2))
  have consume : BoundedTask consumeTime consumeSpace
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish (interpolationFactorResult factor width p.1, p.2))) := by
    have reindexed := entry.on (fun p : (Word × Word) × (Unit × List Word) => p.1)
    have lifted := reindexed.left
      (fun p : (Word × Word) × (Unit × List Word) => send p.2)
    let finishOn := finishTask.on (fun p : (Word × Word) × (Unit × List Word) =>
      (interpolationFactorResult factor width p.1, p.2))
    have composed := lifted.compose finishOn
    exact composed.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime consumeSpace ([] : List Word) update consume
  let finishRow : Easy (fun p : Unit × List Word => p.2.reverse) := by
    fun_prop
  have finishRowTask := BoundedTask.of_time finishRow
  let fullBase := fold.compose (finishRowTask.on (fun p : List (Word × Word) × Unit =>
    ((), p.1.foldl (fun acc node => update () node acc) [])))
  let prepareRow : Easy (fun nodes : List (Word × Word) => (nodes, ())) := by
    fun_prop
  have prepareRowTask := BoundedTask.of_time prepareRow
  let full := prepareRowTask.compose
    (fullBase.on (fun nodes : List (Word × Word) => (nodes, ())))
  have foldReverse : ∀ (nodes : List (Word × Word)),
      nodes.foldl (fun acc node => update () node acc) [] =
        (nodes.map (interpolationFactorResult factor width)).reverse := by
    intro nodes
    induction nodes with
    | nil => rfl
    | cons node rest ih =>
        simp [update, ih, List.reverse_cons]
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by simp [finishRow, foldReverse])⟩

/-- Uniform row pass with factor and width carried as shared tape data. This is
the form needed when a generated Lagrange factor table is traversed by one
reusable command. -/
theorem interpolationFactorDynamicPairPass_bounded :
    ∃ time space, BoundedTask time space
      (fun p : List (Word × Word) × (Word × Tally) => send p)
      (fun p => send (p.1.map
        (fun node => interpolationFactorResult p.2.1 p.2.2 node))) := by
  obtain ⟨entryTime, entrySpace, entry⟩ := interpolationFactorDynamicEntry_bounded
  let update (d : Word × Tally) (node : Word × Word) (acc : List Word) :=
    interpolationFactorResult d.1 d.2 node :: acc
  let finish (p : Word × (Word × Tally) × List Word) :=
    (p.2.1, p.1 :: p.2.2)
  have finishEasy : Easy finish := by
    unfold finish
    fun_prop
  have finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : Word × (Word × Tally) × List Word => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) := by
    exact finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let consumeTime (p : (Word × Word) × ((Word × Tally) × List Word)) :=
    size p + entryTime (p.2.1.1, (p.2.1.2, p.1)) +
      size (interpolationFactorResult p.2.1.1 p.2.1.2 p.1, p.2)
  let consumeSpace (p : (Word × Word) × ((Word × Tally) × List Word)) :=
    max ((send p).count + size p)
      (max (entrySpace (p.2.1.1, (p.2.1.2, p.1)) + (send p.2).count)
        ((send (interpolationFactorResult p.2.1.1 p.2.1.2 p.1, p.2)).count +
          size (interpolationFactorResult p.2.1.1 p.2.1.2 p.1, p.2)))
  have consume : BoundedTask consumeTime consumeSpace
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish (interpolationFactorResult p.2.1.1 p.2.1.2 p.1, p.2))) := by
    let mapInput (p : (Word × Word) × ((Word × Tally) × List Word)) :=
      (p.2.1.1, (p.2.1.2, p.1))
    have prepareEasy : Easy (fun p : (Word × Word) × ((Word × Tally) × List Word) =>
        (mapInput p, p.2)) := by
      unfold mapInput
      fun_prop
    have prepare0 := BoundedTask.of_time prepareEasy
    have prepareTask : BoundedTask
        (fun p : (Word × Word) × ((Word × Tally) × List Word) => size p)
        (fun p => (send p).count + size p)
        (fun p => .fork (send p.1) (send p.2))
        (fun p => .fork (send (mapInput p)) (send p.2)) := by
      exact prepare0.conform (fun _ => rfl) (fun _ => rfl)
        (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
    have reindexed := entry.on mapInput
    have lifted := reindexed.left
      (fun p : (Word × Word) × ((Word × Tally) × List Word) => send p.2)
    let finishOn := finishTask.on (fun p : (Word × Word) × ((Word × Tally) × List Word) =>
      (interpolationFactorResult p.2.1.1 p.2.1.2 p.1, p.2))
    have composed := (prepareTask.compose lifted).compose finishOn
    exact composed.conform (fun _ => rfl) (fun p => by simp [consumeSpace, mapInput, max_assoc])
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime consumeSpace ([] : List Word) update consume
  let finishRow : Easy (fun p : (Word × Tally) × List Word => p.2.reverse) := by
    fun_prop
  have finishRowTask := BoundedTask.of_time finishRow
  let full := fold.compose (finishRowTask.on (fun p : List (Word × Word) × (Word × Tally) =>
    (p.2, p.1.foldl (fun acc node => update p.2 node acc) [])))
  have foldReverse : ∀ (nodes : List (Word × Word)) (d : Word × Tally),
      nodes.foldl (fun acc node => update d node acc) [] =
        (nodes.map (fun node => interpolationFactorResult d.1 d.2 node)).reverse := by
    intro nodes
    induction nodes with
    | nil => intro d; rfl
    | cons node rest ih =>
        intro d
        simp [update, List.reverse_cons]
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by simp [finishRow, foldReverse])⟩

/-- Construct the adjacent coefficient pairs on tape and execute a full
factor multiplication from a coefficient row. -/
theorem interpolationFactorRow_bounded (factor : Word) (width : Tally) :
    ∃ time space, BoundedTask time space
      (fun row : List Word => send row)
      (fun row => send ((interpolationFactorNodes row).map
        (interpolationFactorResult factor width))) := by
  obtain ⟨time, space, rowTask⟩ := interpolationFactorPairPass_bounded factor width
  obtain ⟨prepTime, prepSpace, prepare⟩ := interpolationFactorNodes_bounded
  exact ⟨_, _, (prepare.compose (rowTask.on interpolationFactorNodes)).conform
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

/-- The generated output row has the exact signed-integer coefficient update
at every adjacent pair, provided each fixed-width multiply and merge is
within its explicit register bounds. -/
theorem interpolationFactorRow_value_map (factor : Word) (width : Tally)
    (row : List Word)
    (hfit : ∀ node ∈ interpolationFactorNodes row,
      factor.length + (interpolationFactorTerm node).2.length ≤ width.length)
    (hacc : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 < 2 ^ width.length)
    (hprod : ∀ node ∈ interpolationFactorNodes row,
      value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length)
    (hsum : ∀ node ∈ interpolationFactorNodes row,
      value (interpolationSignedDecode node.1).2 +
        value factor * value (interpolationFactorTerm node).2 < 2 ^ width.length) :
    List.map (fun node => signedMagnitudeValue
        (interpolationSignedDecode (interpolationFactorResult factor width node)))
      (interpolationFactorNodes row) =
    List.map (fun node => signedMagnitudeValue (interpolationSignedDecode node.1) -
        (value factor : ℤ) * signedMagnitudeValue (interpolationSignedDecode node.2))
      (interpolationFactorNodes row) := by
  apply List.map_congr_left
  intro node hnode
  exact interpolationFactorResult_value_correct factor width node
    (hfit node hnode) (hacc node hnode) (hprod node hnode) (hsum node hnode)

/-- One runtime-data factor pass from a signed coefficient row. The adjacent
pair list and factor header are each retained once; the dynamic row executor
uses the common LongShortMul call across the whole coefficient scan. -/
theorem interpolationFactorDynamicRow_bounded :
    ∃ time space, BoundedTask time space
      (fun p : Word × (Tally × List Word) => send p)
      (fun p => send ((interpolationFactorNodes p.2.2).map
        (fun node => interpolationFactorResult p.1 p.2.1 node))) := by
  obtain ⟨nodeTime, nodeSpace, nodesTask⟩ := interpolationFactorNodes_bounded
  obtain ⟨passTime, passSpace, passTask⟩ := interpolationFactorDynamicPairPass_bounded
  let prepare (p : Word × (Tally × List Word)) := (p.2.2, (p.1, p.2.1))
  have prepareEasy : Easy prepare := by
    unfold prepare
    fun_prop
  have prepareTask := BoundedTask.of_time prepareEasy
  let nodeOn := nodesTask.on (fun p : List Word × (Word × Tally) => p.1)
  let nodePark := nodeOn.left (fun p : List Word × (Word × Tally) => send p.2)
  have nodeCarry : BoundedTask
      (fun p : List Word × (Word × Tally) => nodeTime p.1)
      (fun p => nodeSpace p.1 + (send p.2).count)
      (fun p => send p)
      (fun p => send (interpolationFactorNodes p.1, p.2)) := by
    exact nodePark.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
  let full := (prepareTask.compose (nodeCarry.on prepare)).compose
    (passTask.on (fun p : Word × (Tally × List Word) =>
      (interpolationFactorNodes p.2.2, (p.1, p.2.1))))
  exact ⟨_, _, full.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

def interpolationFactorSequenceFold (factors : List Word) (width : Tally)
    (initial : List Word) : List Word :=
  factors.foldl (fun row factor =>
    (interpolationFactorNodes row).map
      (fun node => interpolationFactorResult factor width node)) initial

/-- Execute a complete supplied factor sequence. The coefficient row is the
only evolving accumulator; each factor is scanned once and its row pass gets
the same fixed width register. -/
theorem interpolationFactorSequence_bounded (width : Tally) (initial : List Word) :
    ∃ time space, BoundedTask time space
      (fun factors : List Word => send (factors, width))
      (fun factors => send (width, interpolationFactorSequenceFold factors width initial)) := by
  obtain ⟨rowTime, rowSpace, rowTask⟩ := interpolationFactorDynamicRow_bounded
  let update (w : Tally) (factor : Word) (row : List Word) :=
    (interpolationFactorNodes row).map
      (fun node => interpolationFactorResult factor w node)
  let finish (p : List Word × Tally) := (p.2, p.1)
  have finishEasy : Easy finish := by
    unfold finish
    fun_prop
  have finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : List Word × Tally => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) := by
    exact finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let consumeTime (p : Word × (Tally × List Word)) :=
    size p + rowTime (p.1, (p.2.1, p.2.2)) +
      size (update p.2.1 p.1 p.2.2, p.2.1)
  let consumeSpace (p : Word × (Tally × List Word)) :=
    max ((send p).count + size p)
      (max (rowSpace (p.1, (p.2.1, p.2.2)) + (send p.2.1).count)
        ((send (update p.2.1 p.1 p.2.2, p.2.1)).count +
          size (update p.2.1 p.1 p.2.2, p.2.1)))
  have consume : BoundedTask consumeTime consumeSpace
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (p.2.1, update p.2.1 p.1 p.2.2)) := by
    let prepare (p : Word × (Tally × List Word)) := (p, p.2.1)
    have prepareEasy : Easy prepare := by
      unfold prepare
      fun_prop
    have prepare0 := BoundedTask.of_time prepareEasy
    have prepareTask : BoundedTask
        (fun p : Word × (Tally × List Word) => size p)
        (fun p => (send p).count + size p)
        (fun p => .fork (send p.1) (send p.2))
        (fun p => .fork (send p) (send p.2.1)) := by
      exact prepare0.conform (fun _ => rfl) (fun _ => rfl)
        (fun p => by simp [send_prod]) (fun p => by simp [prepare, send_prod])
    let rowOn := rowTask.on (fun p : Word × (Tally × List Word) => p)
    let rowPark := rowOn.left (fun p : Word × (Tally × List Word) => send p.2.1)
    let finishOn := finishTask.on (fun p : Word × (Tally × List Word) =>
      (update p.2.1 p.1 p.2.2, p.2.1))
    have composed := (prepareTask.compose rowPark).compose finishOn
    exact composed.conform (fun _ => rfl)
      (fun p => by simp [consumeSpace, update, max_assoc])
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime consumeSpace initial update consume
  let finishRow : Easy (fun p : Tally × List Word => p) := by fun_prop
  have finishRowTask := BoundedTask.of_time finishRow
  let full := fold.compose (finishRowTask.on (fun p : List Word × Tally =>
    (p.2, interpolationFactorSequenceFold p.1 p.2 initial)))
  let final := full.on (fun factors : List Word => (factors, width))
  exact ⟨_, _, final.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

/-- Binary spelling used by the runtime Lagrange numerator generator. Its
width is chosen from the value itself, so this encoder has no caller-side
overflow premise. -/
def interpolationNaturalWord (n : ℕ) : Word := phrase (n.log2 + 1) n

theorem interpolationNaturalWord_value (n : ℕ) :
    value (interpolationNaturalWord n) = n := by
  apply value_phrase
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (Nat.log2_lt hn.ne').1 (Nat.lt_succ_self _)

/-- Ordered integer factors in the `j`th common-denominator Lagrange
numerator: every index in `[0, degree]` occurs once except `j`. Here
`degree` is the polynomial degree, so there are exactly `degree` factors. -/
def interpolationNumeratorFactorValues (degree index : ℕ) : List ℕ :=
  List.range index ++ (List.range (degree - index)).map (fun k => k + index + 1)

def interpolationNumeratorFactors (degree index : ℕ) : List Word :=
  (interpolationNumeratorFactorValues degree index).map interpolationNaturalWord

theorem interpolationNumeratorFactorValues_length (degree index : ℕ)
    (hindex : index ≤ degree) :
    (interpolationNumeratorFactorValues degree index).length = degree := by
  simp [interpolationNumeratorFactorValues]
  omega

theorem interpolationNumeratorFactors_values (degree index : ℕ) :
    (interpolationNumeratorFactors degree index).map value =
      interpolationNumeratorFactorValues degree index := by
  simp only [interpolationNumeratorFactors, List.map_map]
  calc
    List.map (fun n => value (interpolationNaturalWord n))
        (interpolationNumeratorFactorValues degree index) =
      List.map id (interpolationNumeratorFactorValues degree index) := by
        apply List.map_congr_left
        intro n hn
        exact interpolationNaturalWord_value n
    _ = interpolationNumeratorFactorValues degree index := List.map_id _

theorem interpolationNumeratorFactors_length (degree index : ℕ)
    (hindex : index ≤ degree) :
    (interpolationNumeratorFactors degree index).length = degree := by
  simp [interpolationNumeratorFactors,
    interpolationNumeratorFactorValues_length degree index hindex]

end AdaptiveTape

#print axioms AdaptiveTape.radixCarryFold_bounded
#print axioms AdaptiveTape.radixCarryFlattenedOutput_bounded
#print axioms AdaptiveTape.radixCarryFold_signedProduct_padded2n

#print axioms AdaptiveTape.signedIndexedWeightBankFold_bounded

#print axioms AdaptiveTape.signedBankWeightUpdate_value_correct
#print axioms AdaptiveTape.signedBankWeightFold_value_of_stepInvariant
#print axioms AdaptiveTape.interpolationFactorResult_value_correct
#print axioms AdaptiveTape.interpolationFactorRow_bounded
#print axioms AdaptiveTape.interpolationFactorDynamicPairPass_bounded
#print axioms AdaptiveTape.interpolationFactorDynamicEntry_bounded
#print axioms AdaptiveTape.interpolationFactorDynamicRow_bounded
#print axioms AdaptiveTape.interpolationFactorRow_value_map
#print axioms AdaptiveTape.interpolationFactorSequence_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
