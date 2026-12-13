/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.NearSquareRoot.InterchangeLabelRectangles

/-!
# Stroke-minor bit letter: tally pair `(tally k, tally x.val)` to binary letter, uniformly `Poly`

Per chapters 03 (§3: deterministic label/anchor generation from tally data)
and 04 (trace-by-construction: the emitted list is exactly the list the
interpreter would write) of `intmult-handoff/completion-proof`, this file
builds, for *arbitrary* `k` and every `x : Fin (2^k)` (no hardcoded values),
the deterministic map

`bitLetterTally (tally k, tally x.val) = List.ofFn (binaryLetter k x)`

where `binaryLetter` is the (private) encoding of
`OAI.Computability.NearSquareRoot.InterchangeLabelRectangles`:

`binaryLetter k = finFunctionFinEquiv.symm.trans
  (Equiv.piCongrRight fun _ => finTwoEquiv)`,
`binaryLetter k x : LetterRectangles.Letter k = Fin k → Bool`.

## Bit order (exact)

`finFunctionFinEquiv` (`Mathlib/Algebra/BigOperators/Fin.lean`) has
`(finFunctionFinEquiv f).val = ∑ i, (f i).val * 2^i.val` and inverse
`(finFunctionFinEquiv.symm a) i = ⟨a.val / 2^i.val % 2, _⟩` (its defining
right inverse).  Composing with `finTwoEquiv` (`⟨i,_⟩ ↦ i == 1`), the
`j`-th bit of `binaryLetter k x` (as a `Bool`) is `x.val.testBit j.val`:
position `0` is the *least* significant bit.  This is the same order as
`Bits.phrase k x.val = List.ofFn (fun i => x.val.testBit i.val)`
(LSB-first, cf. `phrase_testBit` in `AdaptiveWalshChargedFlatRow`).
`binaryLetter_eq_phrase` below proves
`List.ofFn (binaryLetter k x) = Bits.phrase k x.val` directly from the
defining right inverse (no unfolding of the private def).

## The `Poly` generator (tally div/mod, no `phrase` at runtime)

`phrase` itself has no checked `Poly`/`Easy` instance upstream, so the
generator is built here from the checked `NativePrice` tally leaves
(`modTally`, `subTally`, `Staff.quot`-based division, via
`AdaptiveNativePolyMul` / `AdaptiveNativePriceStep`), `fill`/`cutLists`,
and `Carry.trek`:

* `halfTally`: `n ↦ n/2`, `Poly` via `Staff.quot`.
* `bitStep (p, (acc, n), unit)`: append the one-bit word
  `[decide (n.length % p.length = 1)]` — realised as
  `(cutLists (tally 1, fill true (modTally (n,p)))).1 ++
   fill false (subTally (tally 1, modTally (n,p)))`, of length `≤ 2`
  for *every* common tally `p` — and halve the value tally.
* `bitLetterTally (tk, tx) = (trek bitStep (tk, tally 2, ([], tx))).1`:
  fold over the `k` tally ticks appends bit `0`, then bit `1`, ...,
  halving the value tally each step.  Hence exactly `List.ofFn` in
  *increasing* index order (LSB first), matching `binaryLetter`.
  Guarded: the output length is `≤` the tick tally length for arbitrary
  (malformed) inputs.

Generation theorem: `bitLetterTally_poly : Poly bitLetterTally` and, for
every `k` and `x : Fin (2^k)`,
`bitLetterTally (tally k, tally x.val) = List.ofFn (binaryLetter k x)`
with output length exactly `k` (and `Bits.value` of the output `= x.val`).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.BitLetter

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.NearSquareRoot
open AdaptiveTape.NativePrice

/-! ## The binary letter, replicated definitionally from the private encoding -/

/-- The binary letter encoding, definitionally identical to the private
`Interchange.binaryLetter`: `finFunctionFinEquiv.symm` followed by
`finTwoEquiv` at every coordinate. -/
def binaryLetter (k : ℕ) : Fin (2 ^ k) ≃ LetterRectangles.Letter k :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finTwoEquiv)

/-- Pointwise value of the binary letter: the `j`-th bit is `1` iff
`x.val / 2^j.val % 2 = 1`, i.e. `x.val.testBit j.val`.  From the defining
right inverse of `finFunctionFinEquiv` and `finTwoEquiv` (`i ↦ i == 1`). -/
theorem binaryLetter_apply (k : ℕ) (x : Fin (2 ^ k)) (j : Fin k) :
    binaryLetter k x j = x.val.testBit j.val := by
  have hdigit : (finFunctionFinEquiv.symm x) j =
      ⟨x.val / 2 ^ j.val % 2, Nat.mod_lt _ (by norm_num)⟩ := rfl
  have h01 : x.val / 2 ^ j.val % 2 = 0 ∨ x.val / 2 ^ j.val % 2 = 1 := by
    have h := Nat.mod_lt (x.val / 2 ^ j.val) (show 0 < 2 by norm_num)
    omega
  rw [binaryLetter, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    hdigit]
  rw [Nat.testBit]
  rcases h01 with h | h
  · simp only [h, finTwoEquiv, Equiv.coe_fn_mk, Nat.shiftRight_eq_div_pow]
    have e : (1 &&& x.val / 2 ^ j.val) = 0 := by simp [h]
    simp [e]
  · simp only [h, finTwoEquiv, Equiv.coe_fn_mk, Nat.shiftRight_eq_div_pow]
    have e : (1 &&& x.val / 2 ^ j.val) = 1 := by simp [h]
    simp [e]

/-- `Bits.phrase k n`, LSB-first, as `List.ofFn` of `testBit`
(proved here exactly as in `AdaptiveWalshChargedFlatRow.phrase_testBit`). -/
theorem phrase_eq_ofFn (m n : ℕ) :
    phrase m n = List.ofFn (fun i : Fin m => n.testBit i) := by
  induction m generalizing n with
  | zero => simp [phrase]
  | succ m ih =>
    have hhead : (if n % 2 = 0 then false else true) = n.testBit 0 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [phrase, ih (n / 2), List.ofFn_succ, hhead]
    congr 1
    rw [List.ofFn_inj]
    funext i
    exact (Nat.testBit_succ n i.val).symm

/-- **Exact bit order**: the `List.ofFn` of the binary letter is
`Bits.phrase k x.val`, least significant bit first. -/
theorem binaryLetter_eq_phrase (k : ℕ) (x : Fin (2 ^ k)) :
    List.ofFn (binaryLetter k x) = phrase k x.val := by
  rw [phrase_eq_ofFn, List.ofFn_inj]
  funext j
  exact binaryLetter_apply k x j

/-! ## Tally leaves for halving -/

/-- Division by two on tallies, via `Staff.quot` (the same leaf as
`modTally`). -/
def halfTally (t : Tally) : Tally := (quot (t, tally 2)).1

@[fun_prop]
theorem halfTally_poly : Poly halfTally := by
  have h : Poly (fun t : Tally => (t, tally 2)) := by fun_prop
  exact h.compose stable_q.fstCompose

theorem halfTally_tally (n : ℕ) : halfTally (tally n) = tally (n / 2) := by
  have h := quot_r n 2
  simpa [halfTally, box] using congrArg Prod.fst h

/-! ## One LSB step -/

/-- The one-bit word of the remainder tally `r = modTally (n, p)`:
`[true]` if `r.length = 1`, `[false]` if `r.length = 0`, and (for
malformed common data `p` with `r.length ≥ 2`) the truncated `[true]`.
Realised with `fill`/`cutLists`/`subTally` only, hence `Poly`, and its
length is `≤ 2` for every `p`. -/
def bitWord (q : Tally × Tally) : List Bool :=
  (cutLists (tally 1, fill true (modTally q))).1 ++
    fill false (subTally (tally 1, modTally q))

@[fun_prop]
theorem bitWord_poly : Poly bitWord := by
  have hmod : Poly (fun q : Tally × Tally => modTally q) := modTally_poly
  have h1 : Poly (fun q : Tally × Tally => (tally 1, fill true (modTally q))) := by
    have hf : Poly (fun q : Tally × Tally => fill true (modTally q)) :=
      hmod.compose (easy_fill true Easy.identity).poly
    exact ((Easy.const (tally 1)).poly).pair hf
  have hcut : Poly (fun q : Tally × Tally =>
      (cutLists (tally 1, fill true (modTally q))).1) :=
    (h1.compose (easy_cut Easy.identity).poly).fstCompose
  have h2 : Poly (fun q : Tally × Tally =>
      fill false (subTally (tally 1, modTally q))) := by
    have hs : Poly (fun q : Tally × Tally => subTally (tally 1, modTally q)) := by
      exact (((Easy.const (tally 1)).poly).pair hmod).compose subTally_poly
    exact hs.compose (easy_fill false Easy.identity).poly
  unfold bitWord
  exact hcut.app h2

theorem bitWord_length_le (q : Tally × Tally) : (bitWord q).length ≤ 2 := by
  unfold bitWord cutLists
  simp only [List.length_append, List.length_take, tally_length]
  have h1 : min 1 (fill true (modTally q)).length ≤ 1 := Nat.min_le_left _ _
  have h2 : (fill false (subTally (tally 1, modTally q))).length ≤ 1 := by
    rw [fill_eq]
    simp only [List.length_replicate]
    unfold subTally
    simp only [tally_length, List.length_drop]
    omega
  omega

/-- On `(tally 2, tally n)` the bit word is the singleton LSB. -/
theorem bitWord_tally_two (n : ℕ) :
    bitWord (tally n, tally 2) = [decide (n % 2 = 1)] := by
  unfold bitWord
  rw [modTally_tally, subTally_tally, fill_eq, fill_eq]
  simp only [tally_length, cutLists, List.length_take]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, tally]

/-- One LSB step: append the current least significant bit to the
accumulator and halve the value tally.  Common data is the divisor
tally (supplied as `tally 2` by the generator); the step element is the
tick `()`. -/
def bitStep (q : Tally × (List Bool × Tally) × Unit) :
    List Bool × Tally :=
  (q.2.1.1 ++ bitWord (q.2.1.2, q.1), halfTally q.2.1.2)

@[fun_prop]
theorem bitStep_poly : Poly bitStep := by
  unfold bitStep
  fun_prop

theorem bitStep_size_le (p : Tally) (x : List Bool × Tally) (u : Unit) :
    size (bitStep (p, x, u)) ≤ size x + 3 * (size p + size u) := by
  obtain ⟨acc, n⟩ := x
  have hmod : (modTally (n, p)).length ≤ n.length := by
    conv_lhs => rw [AdaptiveTape.NativePoly.tally_eq_len n,
      AdaptiveTape.NativePoly.tally_eq_len p]
    simp only [modTally_tally, tally_length]
    exact Nat.mod_le _ _
  have hhalf : (halfTally n).length ≤ n.length := by
    conv_lhs => rw [AdaptiveTape.NativePoly.tally_eq_len n]
    simp only [halfTally_tally, tally_length]
    exact Nat.div_le_self _ _
  have hbit := bitWord_length_le (n, p)
  have hsizeu : size u = 1 := rfl
  have h1 : size (bitStep (p, (acc, n), u)) =
      (2 * (acc ++ bitWord (n, p)).length + 1) + (2 * (halfTally n).length + 1) + 1 := by
    rw [bitStep, size_prod, size_word, size_tally]
  have h2 : size ((acc, n) : List Bool × Tally) =
      (2 * acc.length + 1) + (2 * n.length + 1) + 1 := by
    rw [size_prod, size_word, size_tally]
  rw [h1, h2, size_tally, hsizeu]
  simp only [List.length_append] at hbit ⊢
  omega

/-! ## The generator -/

/-- `bitLetterTally (tk, tx)`: fold `bitStep` over the `tk.length` ticks
with divisor tally `tally 2`, starting from the empty accumulator and
the value tally `tx`.  On `tally k, tally x.val` this is
`phrase k x.val` (LSB first). -/
def bitLetterTally (q : Tally × Tally) : List Bool :=
  (trek bitStep (q.1, tally 2, ([], q.2))).1

theorem bitLetterTally_poly : Poly bitLetterTally := by
  have hprep : Poly (fun q : Tally × Tally =>
      (q.1, tally 2, (([] : List Bool), q.2))) := by fun_prop
  have htrek : Poly (trek bitStep) :=
    polyTrek bitStep bitStep_poly 3 bitStep_size_le
  exact (hprep.compose htrek).fstCompose

/-- The output length is at most the tick tally length, universally. -/
theorem bitLetterTally_length_le (q : Tally × Tally) :
    (bitLetterTally q).length ≤ q.1.length := by
  unfold bitLetterTally trek
  have h : ∀ (l : List Unit) (acc : List Bool) (n : Tally),
      (l.foldl (fun a u => bitStep (tally 2, a, u)) (acc, n)).1.length ≤
        acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc n; simp
    | cons u l ih =>
      intro acc n
      simp only [List.foldl_cons]
      have hstep : (bitStep (tally 2, (acc, n), u)).1.length ≤ acc.length + 1 := by
        have hn : n = tally n.length := AdaptiveTape.NativePoly.tally_eq_len n
        rw [bitStep, hn]
        simp only [List.length_append, bitWord_tally_two]
        simp
      have h2 := ih (bitStep (tally 2, (acc, n), u)).1
        (bitStep (tally 2, (acc, n), u)).2
      show (l.foldl (fun a u => bitStep (tally 2, a, u))
        ((bitStep (tally 2, (acc, n), u)).1,
          (bitStep (tally 2, (acc, n), u)).2)).1.length ≤ acc.length + (u :: l).length
      rw [List.length_cons]
      omega
  simpa using h q.1 [] q.2

/-! ## Exact generation on tally inputs -/

/-- The fold over `k` ticks from `(acc, tally n)` accumulates the first
`k` bits of `n` after `acc`: `acc ++ phrase k n`. -/
theorem foldl_bitStep_phrase (k : ℕ) (n : ℕ) (acc : List Bool) :
    (List.replicate k ()).foldl (fun a u => bitStep (tally 2, a, u))
        (acc, tally n) =
      (acc ++ phrase k n, tally (n / 2 ^ k)) := by
  induction k generalizing n acc with
  | zero => simp [phrase]
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : bitStep (tally 2, (acc, tally n), ()) =
        (acc ++ [decide (n % 2 = 1)], tally (n / 2)) := by
      unfold bitStep
      rw [bitWord_tally_two, halfTally_tally]
    rw [hstep, ih (n / 2)]
    have hdiv : n / 2 / 2 ^ k = n / 2 ^ (k + 1) := by
      rw [pow_succ']; exact Nat.div_div_eq_div_mul n 2 (2 ^ k)
    rw [hdiv]
    congr 1
    rw [phrase, List.append_assoc]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- **Generation (phrase form)**: on tally inputs the generator outputs
`Bits.phrase k n`. -/
theorem bitLetterTally_tally_phrase (k : ℕ) (n : ℕ) :
    bitLetterTally (tally k, tally n) = phrase k n := by
  unfold bitLetterTally trek
  rw [show (tally k) = List.replicate k () from rfl]
  have h := foldl_bitStep_phrase k n ([] : List Bool)
  simpa using congrArg Prod.fst h

/-- **Generation (binary letter form)**: for every `k` and
`x : Fin (2^k)`, `bitLetterTally (tally k, tally x.val) =
List.ofFn (binaryLetter k x)` — the exact deterministic label letter. -/
theorem bitLetterTally_tally (k : ℕ) (x : Fin (2 ^ k)) :
    bitLetterTally (tally k, tally x.val) = List.ofFn (binaryLetter k x) := by
  rw [bitLetterTally_tally_phrase, binaryLetter_eq_phrase]

/-- Length and value readback: output length is exactly `k` and its
binary value is `x.val` (using `x.val < 2^k`). -/
theorem bitLetterTally_length (k : ℕ) (x : Fin (2 ^ k)) :
    (bitLetterTally (tally k, tally x.val)).length = k ∧
      value (bitLetterTally (tally k, tally x.val)) = x.val := by
  rw [bitLetterTally_tally_phrase]
  exact ⟨phrase_length k x.val, value_phrase x.isLt⟩

/-- **Main theorem**: uniformly in all parameters `k x`, the generator is
`Poly`, outputs exactly `List.ofFn (binaryLetter k x)` on tally inputs,
and its output length is exactly `k`. -/
theorem bitLetter_generation_main (k : ℕ) (x : Fin (2 ^ k)) :
    Poly bitLetterTally ∧
    bitLetterTally (tally k, tally x.val) = List.ofFn (binaryLetter k x) ∧
    (bitLetterTally (tally k, tally x.val)).length = k := by
  exact ⟨bitLetterTally_poly, bitLetterTally_tally k x,
    (bitLetterTally_length k x).1⟩

#print axioms binaryLetter_apply
#print axioms phrase_eq_ofFn
#print axioms binaryLetter_eq_phrase
#print axioms halfTally_poly
#print axioms halfTally_tally
#print axioms bitWord_poly
#print axioms bitWord_length_le
#print axioms bitWord_tally_two
#print axioms bitStep_poly
#print axioms bitStep_size_le
#print axioms bitLetterTally_poly
#print axioms bitLetterTally_length_le
#print axioms foldl_bitStep_phrase
#print axioms bitLetterTally_tally_phrase
#print axioms bitLetterTally_tally
#print axioms bitLetterTally_length
#print axioms bitLetter_generation_main

end AdaptiveTape.StrokeMinor.BitLetter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
