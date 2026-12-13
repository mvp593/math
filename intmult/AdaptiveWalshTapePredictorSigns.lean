/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapePredictor
import AdaptiveWalshTapeExceptional
import OAI.Computability.IntegerMultiplication.Carry.Shrink

/-! Read the spectral sign word and one shifted row, and produce the signed
displacement and phase for the predictor scan. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier
open private countTrueTally countTrueTally_poly ofFn_true_count from AdaptiveWalshTapeExceptional

private def predictorPhaseFromSigns (p : Grid.S × Word) : Bool :=
  p.1.2.headD false ^^ (Carry.born (countTrueTally p.2).length).headD false

private theorem predictorPhaseFromSigns_poly : Poly predictorPhaseFromSigns := by
  have start : Easy (fun p : Grid.S × Word => p.1.2) := by fun_prop
  have shift : Easy (fun p : Grid.S × Word => p.2) := Easy.snd
  have bit := Iter.leader false
  have phase := ((shift.poly.compose countTrueTally_poly).compose Carry.easy_chart.poly).compose bit.poly
  exact (((start.compose bit).poly).pair phase).compose (Easy.finite (fun b : Bool × Bool => b.1 ^^ b.2)).poly

private theorem predictorLowBit (w : Word) : w.headD false = ((value w : ZMod 2) == 1) := by
  cases w with
  | nil => decide
  | cons b w =>
    have h : ((value (b::w) : ℕ) : ZMod 2) = (digit b : ZMod 2) := by
      rw [value_cons, Nat.cast_add, Nat.cast_mul]
      have two : (2 : ZMod 2) = 0 := by decide
      rw [Nat.cast_ofNat, two]
      simp
    rw [h]
    change b = ((digit b : ZMod 2) == 1)
    cases b <;> decide

private theorem predictorPhaseFromSigns_correct {m : ℕ} (start : Grid.S) (shift : Fin m → ZMod 2) :
    predictorPhaseFromSigns (start,List.ofFn (fun i => shift i == 1)) =
      (((Grid.whole start : ZMod 2) - ∑ i, shift i) == 1) := by
  have startCast : (Grid.whole start : ZMod 2) = (value start.2 : ZMod 2) := by
    have tagCast (b : Bool) : (Grid.tag b : ZMod 2) = 1 := by cases b <;> decide
    rw [Grid.whole, Int.cast_mul, Int.cast_natCast, tagCast, one_mul]
  have ds (q : ZMod 2) : (digit (q == 1) : ZMod 2) = q := by decide +revert
  have hsum : ((countTrueTally (List.ofFn (fun i => shift i == 1))).length : ZMod 2) =
      ∑ i, shift i := by
    unfold countTrueTally
    rw [List.length_map, ofFn_true_count, Nat.cast_sum]
    simp only [ds]
  have xor (a b : ZMod 2) : ((a == 1) ^^ (b == 1)) = (a - b == 1) := by decide +revert
  unfold predictorPhaseFromSigns
  rw [predictorLowBit, predictorLowBit, Carry.birthValue, hsum, xor, startCast]

abbrev WalshPredictorSignsInput := (Grid.S × Tally) × (Word × Word)

private def walshPredictorInputFromSigns (p : WalshPredictorSignsInput) : WalshPredictorTapeInput :=
  let count := Carry.born (tapeShiftedCount p.2).length
  ((Grid.plus ((false,count),Grid.neg p.1.1),p.1.2),predictorPhaseFromSigns (p.1.1,p.2.2))

private theorem walshPredictorInputFromSigns_poly : Poly walshPredictorInputFromSigns := by
  have start : Easy (fun p : WalshPredictorSignsInput => p.1.1) := by fun_prop
  have degree : Easy (fun p : WalshPredictorSignsInput => p.1.2) := by fun_prop
  have phase : Easy (fun p : WalshPredictorSignsInput => (p.1.1,p.2.2)) := by fun_prop
  have words : Easy (fun p : WalshPredictorSignsInput => p.2) := Easy.snd
  have count := (words.poly.compose tapeShiftedCount_poly).compose Carry.easy_chart.poly
  have signed : Easy (fun w : Word => ((false,w) : Grid.S)) := by fun_prop
  have x := ((count.compose signed.poly).pair (start.compose Grid.easy_neg).poly).compose Grid.easy_plus.poly
  exact (x.pair degree.poly).pair (phase.poly.compose predictorPhaseFromSigns_poly)

/-- Evaluate a predictor from the spectral sign bits and projected shift bits.
The signed window start and the unary degree are shared header data. -/
def walshPredictorFromSigns (p : WalshPredictorSignsInput) : HermiteFraction :=
  walshPredictorTape (walshPredictorInputFromSigns p)

theorem walshPredictorFromSigns_poly : Poly walshPredictorFromSigns :=
  walshPredictorInputFromSigns_poly.compose walshPredictorTape_poly

theorem walshPredictorFromSigns_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshPredictorSignsInput) := C*(size p+1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshPredictorFromSigns p)) := by
  obtain ⟨_,⟨e,C,bound⟩,run⟩ := walshPredictorFromSigns_poly
  exact ⟨C,e,BoundedTask.of_time (run.mono bound)⟩

theorem walshPredictorFromSigns_correct {m : ℕ} (start : Grid.S) (d : ℕ)
    (sign shift : Fin m → ZMod 2) :
    let out := walshPredictorFromSigns ((start,tally d),
      (List.ofFn (fun i => sign i == 1),List.ofFn (fun i => shift i == 1)))
    hermiteFractionValid out ∧ hermiteFractionValue out =
      (binaryPredictorValue ((Grid.whole start : ZMod 2) - ∑ i, shift i)
        (shiftedCount sign shift) (Grid.whole start) d : ℚ) := by
  intro out
  let signs := List.ofFn (fun i => sign i == 1)
  let shifts := List.ofFn (fun i => shift i == 1)
  let x := Grid.plus ((false,Carry.born (tapeShiftedCount (signs,shifts)).length),Grid.neg start)
  have hx : Grid.whole x = (shiftedCount sign shift : ℤ) - Grid.whole start := by
    unfold x
    rw [Grid.plus_v, Grid.neg_r]
    have cnt : (tapeShiftedCount (signs,shifts)).length = shiftedCount sign shift :=
      tapeShiftedCount_correct sign shift
    change (1 : ℤ) * ↑(value (Carry.born (tapeShiftedCount (signs,shifts)).length)) +
      -Grid.whole start = _
    simp only [one_mul, Carry.birthValue, cnt, sub_eq_add_neg]
  change hermiteFractionValid (walshPredictorTape ((x,tally d),predictorPhaseFromSigns (start,shifts))) ∧
    hermiteFractionValue (walshPredictorTape ((x,tally d),predictorPhaseFromSigns (start,shifts))) = _
  rw [predictorPhaseFromSigns_correct start shift]
  exact walshPredictorTape_correct _ (shiftedCount sign shift) (Grid.whole start) d x hx

private def predictorHalfWord (t : Tally) : Word := Carry.born (Carry.half t).1.length

private theorem predictorHalfWord_easy : Easy predictorHalfWord :=
  (Carry.halfCost.compose Easy.fst).compose Carry.easy_chart

private theorem predictorHalfWord_value (t : Tally) : value (predictorHalfWord t) = t.length / 2 := by
  simp only [predictorHalfWord, Carry.birthValue, Carry.half_v, tally_length]

private def predictorWindowHeader (p : Tally × Word) : Grid.S × Tally :=
  (Grid.plus ((false,predictorHalfWord (ruler p.2)),(true,predictorHalfWord p.1)),p.1)

private theorem predictorWindowHeader_easy : Easy predictorWindowHeader := by
  have width : Easy (fun p : Tally × Word => ruler p.2) := by fun_prop
  have pos : Easy (fun w : Word => ((false,w) : Grid.S)) := by fun_prop
  have neg : Easy (fun w : Word => ((true,w) : Grid.S)) := by fun_prop
  exact (((width.compose predictorHalfWord_easy).compose pos).pair
    ((Easy.fst.compose predictorHalfWord_easy).compose neg) |>.compose Grid.easy_plus).pair Easy.fst

abbrev WalshPredictorWindowInput := Tally × (Word × Word)

/-- Compute the signed window start from the two unary halves. The degree
is the same unary threshold already supplied to the exceptional-row scan. -/
def walshPredictorFromWindow (p : WalshPredictorWindowInput) : HermiteFraction :=
  walshPredictorFromSigns (predictorWindowHeader (p.1,p.2.1),p.2)

theorem walshPredictorFromWindow_poly : Poly walshPredictorFromWindow := by
  have header : Easy (fun p : WalshPredictorWindowInput => (p.1,p.2.1)) := by fun_prop
  exact ((header.compose predictorWindowHeader_easy).pair Easy.snd).poly.compose walshPredictorFromSigns_poly

theorem walshPredictorFromWindow_correct (k : ℕ) (sign shift : Fin (walshQueryCount k) → ZMod 2) :
    let out := walshPredictorFromWindow (tally (walshWindowDegree k),
      (List.ofFn (fun i => sign i == 1),List.ofFn (fun i => shift i == 1)))
    hermiteFractionValid out ∧ hermiteFractionValue out =
      (binaryPredictorValue ((walshWindowStart k : ZMod 2) - ∑ i, shift i)
        (shiftedCount sign shift) (walshWindowStart k) (walshWindowDegree k) : ℚ) := by
  intro out
  let degree := tally (walshWindowDegree k)
  let signs := List.ofFn (fun i => sign i == 1)
  let shifts := List.ofFn (fun i => shift i == 1)
  let start := (predictorWindowHeader (degree,signs)).1
  have startVal : Grid.whole start = walshWindowStart k := by
    unfold start predictorWindowHeader
    rw [Grid.plus_v]
    simp only [Grid.whole, Grid.tag, Bool.cond_false, Bool.cond_true, neg_one_mul, one_mul,
      predictorHalfWord_value, ruler_length, degree, signs, List.length_ofFn, tally_length]
    rw [show walshWindowDegree k / 2 = 2 * walshWindowRadius k by unfold walshWindowDegree; omega]
    simp only [walshWindowStart, Nat.cast_mul, Nat.cast_ofNat, sub_eq_add_neg]
  have result := walshPredictorFromSigns_correct start (walshWindowDegree k) sign shift
  rw [startVal] at result
  exact result

#print axioms walshPredictorFromSigns_bounded
#print axioms walshPredictorFromSigns_correct
#print axioms walshPredictorFromWindow_poly
#print axioms walshPredictorFromWindow_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
