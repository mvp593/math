/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeRangeMint
import AdaptiveNativeTermMask

/-!
# Range-mask operator action

Adapting `AdaptiveNativeTermMask` (the diagonal-mask operator) and
`AdaptiveNativeMatrixMask` (`decodedFactors_diagMask`) to the half-open
digit interval `[lo, hi)` minted in `AdaptiveNativeRangeMint`
(`rangeFactors`, `rangeMaskWord`): for limits `l`, positive dimensions
`P b S` with `P * b * S = l.n`, `b ≤ l.b`, `b ^ 2 ≤ l.steps` and
`1 ≤ l.w`, the range-mask control `rangeControl` (the packed factors of
`rangeMaskWord lo hi` at `⟨P, b, S, l.k, l.w⟩`, prime word `l.p`) is legal,
and its flat operator over `ZMod M` (`M` prime) on an arbitrary flat
vector `y` is the pointwise mask: `y j` when the digit of `j`,
`(j.val / S) % b`, lies in `[lo, hi)`, and `0` otherwise.
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- The width-one range-mask word read over `ZMod M` is `1` exactly on the
diagonal entries with digit in `[lo, hi)`: the controlled diagonal
coefficient form `fun j h => if h = j then (if lo ≤ j.val ∧ j.val < hi then 1 else 0) else 0`. -/
theorem wordValZ_rangeMaskWord {b : ℕ} (lo hi : ℕ) (j h : Fin b) :
    wordValZ M (rangeMaskWord lo hi j h)
      = if h = j then (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0 := by
  by_cases hj : h = j
  · by_cases hr : lo ≤ j.val ∧ j.val < hi
    · have hword : rangeMaskWord lo hi j h = [true] := by
        unfold rangeMaskWord
        rw [if_pos ⟨hj.symm, hr.1, hr.2⟩]
      rw [if_pos hj, if_pos hr]
      show ((value (rangeMaskWord lo hi j h) : ℕ) : ZMod M) = 1
      rw [hword]
      exact Nat.cast_one
    · have hword : rangeMaskWord lo hi j h = [false] := by
        unfold rangeMaskWord
        rw [if_neg (fun hh => hr ⟨hh.2.1, hh.2.2⟩)]
      rw [if_pos hj, if_neg hr]
      show ((value (rangeMaskWord lo hi j h) : ℕ) : ZMod M) = 0
      rw [hword]
      exact Nat.cast_zero
  · have hword : rangeMaskWord lo hi j h = [false] := by
      unfold rangeMaskWord
      rw [if_neg (fun hh => hj hh.1.symm)]
    rw [if_neg hj]
    show ((value (rangeMaskWord lo hi j h) : ℕ) : ZMod M) = 0
    rw [hword]
    exact Nat.cast_zero

/-- **Decoded range-mask factors.**  The decoded legal factors of the
range-mask word matrix are exactly the `matrixPairs` enumeration of the
controlled diagonal coefficients with `d j = 1` iff `lo ≤ j.val < hi`,
of length `i.b ^ 2`.  (Adaptation of `decodedFactors_diagMask`.) -/
theorem decodedFactors_rangeMask {i : Shape} (lo hi : ℕ) (hw : 1 ≤ i.w) :
    decodedFactors (M := M)
        (AdaptiveTape.NativePairLoop.legalFactors (rangeMaskWord lo hi) (rangeMaskWordBound lo hi hw))
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j h => if h = j then
            (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0)
    ∧ (decodedFactors (M := M)
        (AdaptiveTape.NativePairLoop.legalFactors (rangeMaskWord lo hi) (rangeMaskWordBound lo hi hw))).length
      = i.b ^ 2 := by
  refine ⟨?_, AdaptiveTape.NativePairLoop.decodedFactors_legalFactors_length _ _⟩
  rw [AdaptiveTape.NativePairLoop.decodedFactors_legalFactors]
  congr 1
  funext j h
  exact wordValZ_rangeMaskWord lo hi j h

/-- Range-mask control: range-mask factors, prime word `l.p`, and tally
dimensions `P`, `b`, `S`.  (Adaptation of `diagControl`.) -/
def rangeControl {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b) (hS : 0 < S)
    (hw : 1 ≤ l.w) (lo hi : ℕ) : Control :=
  (rangeFactors P hb hS hw lo hi, (l.p, tally P, tally b, tally S))

theorem rangeFactors_length {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    (rangeFactors P hb hS hw lo hi).length = b ^ 2 := by
  simp [rangeFactors, diagShape, AdaptiveTape.NativePairLoop.legalFactors_length, pow_two]

theorem rangeFactors_legal {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    ∀ f ∈ rangeFactors P hb hS hw lo hi, legal (diagShape l P b S hb hS) f := by
  intro f hf
  obtain ⟨⟨g, hg⟩, -, hf⟩ := List.mem_map.mp hf
  rw [← hf]
  exact hg

/-- **The range-mask control is legal under `l`.** -/
theorem rangeLegal {l : Limits} {P b S : ℕ} (hP : 0 < P) (hb : 0 < b)
    (hS : 0 < S) (hvol : P * b * S = l.n) (hle : b ≤ l.b)
    (hsteps : b ^ 2 ≤ l.steps) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    Legal l (rangeControl P hb hS hw lo hi) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rangeControl] using hP
  · simpa [rangeControl] using hb
  · simpa [rangeControl] using hS
  · simpa [rangeControl] using hvol
  · simpa [rangeControl] using hle
  · rw [rangeControl, rangeFactors_length P hb hS hw lo hi]; exact hsteps
  · intro f hf
    have hf' := rangeFactors_legal P hb hS hw lo hi f hf
    refine ⟨hf'.1, ?_, ?_⟩
    · simpa [rangeControl, diagShape] using hf'.2.1
    · simpa [rangeControl, diagShape] using hf'.2.2

/-- The shape attached to the legal range control agrees with `diagShape`. -/
theorem shape_rangeLegal {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (lo hi : ℕ) :
    shape (rangeLegal hP hb hS hvol hle hsteps hw lo hi)
      = diagShape l P b S hb hS := by
  simp [shape, diagShape, rangeControl]

/-- **Decoded range-mask pairs of `rangeControl`.**  Over any prime
`ZMod M`, the decoded factor pairs of the range control are exactly the
full enumeration `matrixPairs` of the controlled diagonal coefficients
at the shape's own digit radix: `1` on diagonal entries `hh = j` with
`lo ≤ j.val < hi`, and `0` elsewhere. -/
theorem decodedOf_rangeControl {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (lo hi : ℕ) :
    decodedOf (M := M) (rangeControl P hb hS hw lo hi)
        (rangeLegal hP hb hS hvol hle hsteps hw lo hi)
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin (shape (rangeLegal hP hb hS hvol hle hsteps hw lo hi)).b =>
            if hh = j then (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0) := by
  set hc := rangeLegal hP hb hS hvol hle hsteps hw lo hi with hc_def
  have hshape : shape hc = diagShape l P b S hb hS :=
    shape_rangeLegal hP hb hS hvol hle hsteps hw lo hi
  have hb' : (shape hc).b = b := congrArg Shape.b hshape
  have hmap : (legalFactors (rangeControl P hb hS hw lo hi) hc).map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors (i := diagShape l P b S hb hS)
          (rangeMaskWord lo hi)
          (rangeMaskWordBound (i := diagShape l P b S hb hS) lo hi hw)).map Subtype.val := by
    rw [legalFactors_map_val]
    rfl
  have key : cast (congrArg (fun i => List (Pair i.b (ZMod M))) hshape)
        (decodedOf (M := M) (rangeControl P hb hS hw lo hi) hc)
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin b => if hh = j then
            (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0) := by
    have hcast := decodedFactors_cast (M := M) hshape hmap
    have hdec := (decodedFactors_rangeMask (M := M)
      (i := diagShape l P b S hb hS) lo hi hw).1
    exact hcast.trans hdec
  have key2 : cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
        (AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin (shape hc).b =>
            if hh = j then (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0))
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin b => if hh = j then
            (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0) := by
    rw [matrixPairs_cast]
    congr 1
    all_goals first
      | exact hb'
      | (funext j hh; simp [Fin.ext_iff])
  have hinj : cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
        (decodedOf (M := M) (rangeControl P hb hS hw lo hi) hc)
      = cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
          (AdaptiveNativeClockWrap.matrixPairs
            (fun j hh : Fin (shape hc).b =>
              if hh = j then (if lo ≤ j.val ∧ j.val < hi then (1 : ZMod M) else 0) else 0)) :=
    key.trans key2.symm
  have hcancel := congrArg
    (cast (congrArg (fun n => List (Pair n (ZMod M))) hb'.symm)) hinj
  simpa using hcancel

/-- **Pointwise range-mask form of the range operator.**  Over `ZMod M`
(`M` prime), for every word coordinate `t` and every flat input vector
`y : Fin l.n → ZMod M`, the operator of the range control at flat index
`j` is `y j` when the digit of `j`, `(j.val / S) % b`, satisfies
`lo ≤ digit ∧ digit < hi`, and `0` otherwise. -/
theorem operator_rangeControl_apply {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (lo hi : ℕ) (t : ℕ) (y : Fin l.n → ZMod M) (j : Fin l.n) :
    operator (M := M) (rangeControl P hb hS hw lo hi)
        (rangeLegal hP hb hS hvol hle hsteps hw lo hi) t y j
      = if lo ≤ j.val / S % b ∧ j.val / S % b < hi then y j else 0 := by
  set hc := rangeLegal hP hb hS hvol hle hsteps hw lo hi with hc_def
  have hshape : shape hc = diagShape l P b S hb hS :=
    shape_rangeLegal hP hb hS hvol hle hsteps hw lo hi
  have hb' : (shape hc).b = b := congrArg Shape.b hshape
  have hS' : (shape hc).S = S := congrArg Shape.S hshape
  obtain ⟨⟨⟨p, h⟩, r⟩, hj⟩ := idx_surjective (Fin.cast (shape_volume hc).symm j)
  have hdec := decodedOf_rangeControl (M := M) hP hb hS hvol hle hsteps hw lo hi
  have hjval : j.val = (p.val * (shape hc).b + h.val) * (shape hc).S + r.val := by
    have hv := congrArg Fin.val hj
    rw [idx_val] at hv
    simpa using hv.symm
  have hcastj : Fin.cast (shape_volume hc) (idx p h r) = j := by
    apply Fin.ext
    show (idx p h r).val = j.val
    rw [idx_val]
    exact hjval.symm
  have hdigit : j.val / S % b = h.val := by
    have h1 : ((p.val * (shape hc).b + h.val) * (shape hc).S + r.val) / (shape hc).S
        = p.val * (shape hc).b + h.val := by
      have e : ((p.val * (shape hc).b + h.val) * (shape hc).S + r.val)
          = r.val + (shape hc).S * (p.val * (shape hc).b + h.val) := by ring
      rw [e, Nat.add_mul_div_left _ _ (shape hc).pos, Nat.div_eq_of_lt r.isLt, zero_add]
    have hdigit' : j.val / (shape hc).S % (shape hc).b = h.val := by
      rw [hjval, h1]
      have ee : p.val * (shape hc).b + h.val = h.val + (shape hc).b * p.val := by ring
      rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.isLt]
    have htr1 : j.val / S = j.val / (shape hc).S := by rw [hS']
    have htr2 : j.val / S % b = j.val / (shape hc).S % (shape hc).b := by
      rw [htr1, hb']
    rw [htr2]
    exact hdigit'
  unfold operator
  rw [← hj, toFlat_idx, hdec]
  rw [AdaptiveNativeClockWrap.runPairs_diagPairs_zero]
  show (if lo ≤ h.val ∧ h.val < hi then (1 : ZMod M) else 0)
      * (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
          y (Fin.cast (shape_volume hc) q)) p h r)
    = if lo ≤ j.val / S % b ∧ j.val / S % b < hi then y j else 0
  have hof : ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
        y (Fin.cast (shape_volume hc) q)) p h r = y j := by
    simp [ofFlat, hcastj]
  rw [hof, hdigit]
  by_cases hr : lo ≤ h.val ∧ h.val < hi <;> simp [hr]

/-- Specialization of `operator_rangeControl_apply` to the prime modulus
`M = value l.p`. -/
theorem operator_rangeControl_apply_value {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (lo hi : ℕ) (t : ℕ) (y : Fin l.n → ZMod (value l.p)) (j : Fin l.n)
    [Fact (value l.p).Prime] :
    operator (M := value l.p) (rangeControl P hb hS hw lo hi)
        (rangeLegal hP hb hS hvol hle hsteps hw lo hi) t y j
      = if lo ≤ j.val / S % b ∧ j.val / S % b < hi then y j else 0 :=
  operator_rangeControl_apply hP hb hS hvol hle hsteps hw lo hi t y j

#print axioms wordValZ_rangeMaskWord
#print axioms decodedFactors_rangeMask
#print axioms rangeLegal
#print axioms decodedOf_rangeControl
#print axioms operator_rangeControl_apply
#print axioms operator_rangeControl_apply_value

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
