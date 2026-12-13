/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEntryWire

/-!
# Word distance flags on tally-coded words (`wordFlags`)

Per chapters 03-04 of `intmult-handoff/completion-proof`, this file builds,
for arbitrary (varying) `p k` and words `x y : Interchange.Word p (2^k)`
(nothing hardcoded), a single `Code.Poly` function

`wordFlags : Tally × List Tally × List Tally → Bool × Bool`

which, on `(tally p, codedWord x, codedWord y)` with
`codedWord x = List.ofFn (fun i => tally (x i).val)`, returns the pair of
Booleans `(decide (x = y), decide (hammingDist x y = p))` exactly, using the
actual OAI `hammingDist` through `StrokeEntryWire.innerDistOf`
(`innerDistOf_encWord_length`: its length is `hammingDist x y`).

Namespace `AdaptiveTape.StrokeMinor.WordDistanceSlim38`.  No downstream
imports, no dependence on other workers.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.WordDistanceSlim38

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.StrokeMinor.EntryWire

/-- Coded word of `x : Interchange.Word p (2^k)`: `List.ofFn fun i => tally (x i).val`. -/
def codedWord {p k : ℕ} (x : Word p (2 ^ k)) : List Tally :=
  List.ofFn (fun i => tally (x i).val)

theorem codedWord_eq_encWord {p k : ℕ} (x : Word p (2 ^ k)) :
    codedWord x = encWord x := rfl

/-- The two Booleans: inner distance `0`, and inner distance equal to the
prime tally length. -/
def wordFlags (q : Tally × List Tally × List Tally) : Bool × Bool :=
  (decide ((innerDistOf (q.2.1, q.2.2)).length = 0),
    decide ((innerDistOf (q.2.1, q.2.2)).length = q.1.length))

/-- **`wordFlags` is `Poly`**, uniformly in the prime tally and both coded
words (all parameters vary).  The distance tests are `Iter.linked` against
`[]` and against the prime tally. -/
theorem wordFlags_poly : Poly wordFlags := by
  have hpair : Poly (fun q : Tally × List Tally × List Tally =>
      ((q.2.1, q.2.2) : List Tally × List Tally)) := by fun_prop
  have hdist : Poly (fun q : Tally × List Tally × List Tally =>
      innerDistOf (q.2.1, q.2.2)) :=
    hpair.compose innerDistOf_poly
  have hfst : Poly (fun q : Tally × List Tally × List Tally => q.1) := by fun_prop
  have heq0 : Poly (fun q : Tally × List Tally × List Tally =>
      decide ((innerDistOf (q.2.1, q.2.2)).length = 0)) := by
    have hpair2 : Poly (fun q : Tally × List Tally × List Tally =>
        ((innerDistOf (q.2.1, q.2.2), ([] : Tally)) : Tally × Tally)) :=
      hdist.pair (by fun_prop)
    exact hpair2.compose Iter.linked.poly
  have heqp : Poly (fun q : Tally × List Tally × List Tally =>
      decide ((innerDistOf (q.2.1, q.2.2)).length = q.1.length)) := by
    have hpair2 : Poly (fun q : Tally × List Tally × List Tally =>
        ((innerDistOf (q.2.1, q.2.2), q.1) : Tally × Tally)) :=
      hdist.pair hfst
    exact hpair2.compose Iter.linked.poly
  exact heq0.pair heqp

/-- **Semantics of `wordFlags`.** On `(tally p, codedWord x, codedWord y)`
for arbitrary `p k` and `x y : Interchange.Word p (2^k)`, it returns exactly
`(decide (x = y), decide (hammingDist x y = p))`. -/
theorem wordFlags_tally {p k : ℕ} (x y : Word p (2 ^ k)) :
    wordFlags (tally p, codedWord x, codedWord y) =
      (decide (x = y), decide (hammingDist x y = p)) := by
  have hdistlen : (innerDistOf (codedWord x, codedWord y)).length =
      hammingDist x y := by
    rw [codedWord_eq_encWord, codedWord_eq_encWord]
    exact innerDistOf_encWord_length x y
  simp only [wordFlags, hdistlen, tally_length]
  congr 1
  · by_cases h : x = y
    · simp [h]
    · have hd : hammingDist x y ≠ 0 := hammingDist_eq_zero.not.mpr h
      simp [h, hd]

/-- First flag iff equality. -/
theorem wordFlags_fst_iff {p k : ℕ} (x y : Word p (2 ^ k)) :
    (wordFlags (tally p, codedWord x, codedWord y)).1 = true ↔ x = y := by
  rw [wordFlags_tally]
  simp

/-- Second flag iff `hammingDist x y = p`. -/
theorem wordFlags_snd_iff {p k : ℕ} (x y : Word p (2 ^ k)) :
    (wordFlags (tally p, codedWord x, codedWord y)).2 = true ↔
      hammingDist x y = p := by
  rw [wordFlags_tally]
  simp

#print axioms wordFlags_poly
#print axioms wordFlags_tally
#print axioms wordFlags_fst_iff
#print axioms wordFlags_snd_iff

end AdaptiveTape.StrokeMinor.WordDistanceSlim38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
