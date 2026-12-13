/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBinaryRemainder
import OAI.Computability.IntegerMultiplication.Code.Iter
import OAI.Computability.NearSquareRoot.BoundedProgram

/-! Compile the Walsh shift field's binary long division on little-endian
words. The divisor and dividend widths are data for one shared tape command. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial

private def xorPrefix (p : Word × Word) : Word :=
  (cutLists (ruler p.1, (zipSafe false false p).map (fun q => Bool.xor q.1 q.2))).1

@[fun_prop] private theorem xorPrefix_easy : Easy xorPrefix := by
  have hx : Easy (fun q : Bool × Bool => Bool.xor q.1 q.2) := Easy.finite _
  have cut : Easy (fun p : Word × Word =>
      cutLists (ruler p.1, (zipSafe false false p).map (fun q => Bool.xor q.1 q.2))) :=
    easy_cut (by fun_prop)
  exact cut.fstCompose

private theorem xorPrefix_length (a b : Word) : (xorPrefix (a,b)).length = a.length := by
  simp [xorPrefix, cutLists, zipSafe]

private def modulusDegreeRuler (q : Word) : Tally := (cutLists (tally 1, ruler q)).2

@[fun_prop] private theorem modulusDegreeRuler_easy : Easy modulusDegreeRuler := by
  have cut : Easy (fun q : Word => cutLists (tally 1, ruler q)) := easy_cut (by fun_prop)
  exact cut.sndCompose

private theorem modulusDegreeRuler_length (q : Word) :
    (modulusDegreeRuler q).length = q.length - 1 := by
  simp [modulusDegreeRuler, cutLists]

/-- A single cancellation. The shift, modulus and word are carried as data. -/
def binaryWordCancel (p : Tally × (Word × Word)) : Word :=
  bif Iter.pick false (p.2.2, p.1 ++ modulusDegreeRuler p.2.1) then
    xorPrefix (p.2.2, fill false p.1 ++ p.2.1)
  else p.2.2

@[fun_prop] theorem binaryWordCancel_easy : Easy binaryWordCancel := by
  let lead (p : Tally × (Word × Word)) := Iter.pick false (p.2.2, p.1 ++ modulusDegreeRuler p.2.1)
  have choose : Easy (fun p : Tally × (Word × Word) => (lead p, p)) := by
    unfold lead
    fun_prop
  have skip : Easy (fun p : Tally × (Word × Word) => p.2.2) := by fun_prop
  have cancel : Easy (fun p : Tally × (Word × Word) =>
      xorPrefix (p.2.2, fill false p.1 ++ p.2.1)) := by fun_prop
  exact choose.compose (Easy.ifst skip cancel)

theorem binaryWordCancel_length (p : Tally × (Word × Word)) :
    (binaryWordCancel p).length = p.2.2.length := by
  cases h : Iter.pick false (p.2.2, p.1 ++ modulusDegreeRuler p.2.1) <;>
    simp [binaryWordCancel, h, xorPrefix_length]

private def binaryWordOffsets (p : Word × Word) : List Tally :=
  (Iter.lineup (cutLists (modulusDegreeRuler p.1, ruler p.2)).2).reverse

private def binaryWordCancelFold (p : (Word × Word) × Tally) : Word × Word :=
  (p.1.1, binaryWordCancel (p.2, p.1))

/-- Scan descending offsets while keeping the modulus and a fixed-width
dividend on tape. Input order is modulus, dividend. -/
def binaryWordRemainder (p : Word × Word) : Word :=
  ((binaryWordOffsets p).foldl (fun a off => binaryWordCancelFold (a,off)) p).2

private theorem binaryWordCancelFold_lengths (a : Word × Word) (l : List Tally) :
    let b := l.foldl (fun a off => binaryWordCancelFold (a,off)) a
    b.1 = a.1 ∧ b.2.length = a.2.length := by
  induction l generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons off l ih =>
    simpa [List.foldl_cons, binaryWordCancelFold, binaryWordCancel_length] using
      ih (binaryWordCancelFold (a, off))

private theorem size_binaryWord (a : Word) : size a = 2 * a.length + 1 := by
  induction a with
  | nil => rfl
  | cons b a ih => cases b <;> simp [size_cons, ih, show size true = 1 from rfl,
      show size false = 1 from rfl] <;> omega

theorem binaryWordRemainder_poly : Poly binaryWordRemainder := by
  have offsets : Poly binaryWordOffsets := by
    have cut : Easy (fun p : Word × Word => cutLists (modulusDegreeRuler p.1, ruler p.2)) :=
      easy_cut (by fun_prop)
    exact (cut.sndCompose.poly.compose Iter.poly_line).rev
  have easyStep : Easy binaryWordCancelFold := by
    unfold binaryWordCancelFold
    fun_prop
  have fold := Poly.fold_left easyStep.poly 1 1 (by
    intro s l _
    have h := binaryWordCancelFold_lengths s.2 l
    dsimp only at h
    simp only [size_prod, size_binaryWord, h.1, h.2, pow_one, Nat.one_mul]
    omega)
  exact ((offsets.pair Poly.identity).compose fold).sndCompose

/-- Polynomial-cost fixed tape code for the exact remainder word. -/
theorem binaryWordRemainder_bounded :
    ∃ C d : ℕ,
      let budget (p : Word × Word) := C * (size p + 1) ^ d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordRemainder p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := binaryWordRemainder_poly
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

def binaryCoefficientWord {n : ℕ} (a : Vector (ZMod 2) n) : Word :=
  List.ofFn fun (i : Fin n) => a[i.val] == 1

@[simp] theorem binaryCoefficientWord_length {n : ℕ} (a : Vector (ZMod 2) n) :
    (binaryCoefficientWord a).length = n := by simp [binaryCoefficientWord]

theorem binaryCoefficientWord_get {n : ℕ} (a : Vector (ZMod 2) n) (i : ℕ)
    (hi : i < (binaryCoefficientWord a).length) :
    (binaryCoefficientWord a)[i] = (binaryCoeff a i == 1) := by
  have h : i < n := by simpa using hi
  simp [binaryCoefficientWord, binaryCoeff, h]

private theorem binaryCoefficientWord_getD {n : ℕ} (a : Vector (ZMod 2) n) (i : ℕ) :
    ((binaryCoefficientWord a)[i]?).getD false = (binaryCoeff a i == 1) := by
  by_cases h : i < n
  · have hi : i < (binaryCoefficientWord a).length := by simpa using h
    rw [List.getElem?_eq_getElem hi]
    exact binaryCoefficientWord_get a i hi
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    simp [binaryCoeff, h]

private theorem tally_length_eq (a : Tally) : a = tally a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x
    rw [List.length_cons, tally_succ]
    exact congrArg (List.cons ()) ih

private theorem xorPrefix_get (a b : Word) (i : ℕ) (hi : i < a.length) :
    (xorPrefix (a,b))[i]'(by simpa [xorPrefix_length] using hi) = Bool.xor a[i] (b[i]?.getD false) := by
  simp only [xorPrefix, cutLists, List.getElem_take, List.getElem_map, zipSafe, List.getElem_zip,
    List.getElem_append_left hi]
  by_cases hb : i < b.length
  · rw [List.getElem_append_left hb, List.getElem?_eq_getElem hb]
    rfl
  · rw [List.getElem_append_right (Nat.le_of_not_lt hb), List.getElem_replicate,
      List.getElem?_eq_none (Nat.le_of_not_lt hb)]
    rfl

private theorem binaryCoefficientWord_pick {n : ℕ} (a : Vector (ZMod 2) n) (i : ℕ) :
    Iter.pick false (binaryCoefficientWord a, tally i) = (binaryCoeff a i == 1) := by
  by_cases h : i < n
  · rw [Iter.search _ _ _ (by simpa using h), binaryCoefficientWord_get]
  · have hi : (binaryCoefficientWord a).length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [Iter.pick, List.drop_eq_nil_of_le hi, binaryCoeff, h]

private theorem shiftedCoefficientWord_getD {n : ℕ} (a : Vector (ZMod 2) n) (s i : ℕ) :
    ((fill false (tally s) ++ binaryCoefficientWord a)[i]?).getD false =
      if s ≤ i then binaryCoeff a (i - s) == 1 else false := by
  rw [fill_eq, tally_length, List.getElem?_append, List.length_replicate]
  by_cases h : s ≤ i
  · simpa [h, Nat.not_lt_of_ge h] using binaryCoefficientWord_getD a (i - s)
  · have hi : i < s := Nat.lt_of_not_ge h
    simp [h, hi]

private theorem encodeBinaryCancel_coefficient (x lead y : ZMod 2) :
    (bif lead == 1 then Bool.xor (x == 1) (y == 1) else x == 1) = (x - lead * y == 1) := by
  decide +revert

theorem binaryWordCancel_encode {e n : ℕ} (a : Vector (ZMod 2) n)
    (q : Vector (ZMod 2) (e + 1)) (s : ℕ) :
    binaryWordCancel (tally s, (binaryCoefficientWord q, binaryCoefficientWord a)) =
      binaryCoefficientWord (binaryCancel a q s) := by
  have hlead : tally s ++ modulusDegreeRuler (binaryCoefficientWord q) = tally (e + s) := by
    rw [tally_length_eq (tally s ++ modulusDegreeRuler (binaryCoefficientWord q))]
    simp [modulusDegreeRuler_length, Nat.add_comm]
  have hbit := binaryCoefficientWord_pick a (e + s)
  apply List.ext_getElem
  · simp [binaryWordCancel_length]
  · intro i hi hright
    have hn : i < n := by simpa using hright
    have ha : i < (binaryCoefficientWord a).length := by simpa using hn
    have hcancel : (binaryCoefficientWord (binaryCancel a q s))[i] =
        ((if s ≤ i then binaryCoeff a i - binaryCoeff a (e + s) * binaryCoeff q (i - s)
          else binaryCoeff a i) == 1) := by
      rw [binaryCoefficientWord_get]
      simp [binaryCoeff, hn, binaryCancel]
    cases hb : (binaryCoeff a (e + s) == 1) with
    | false =>
      have eq : binaryWordCancel (tally s, (binaryCoefficientWord q, binaryCoefficientWord a)) =
          binaryCoefficientWord a := by simp [binaryWordCancel, hlead, hbit, hb]
      simp only [eq, binaryCoefficientWord_get, hcancel]
      by_cases hs : s ≤ i
      · simpa [hb, hs] using encodeBinaryCancel_coefficient (binaryCoeff a i)
          (binaryCoeff a (e + s)) (binaryCoeff q (i - s))
      · simp [hs]
    | true =>
      have eq : binaryWordCancel (tally s, (binaryCoefficientWord q, binaryCoefficientWord a)) =
          xorPrefix (binaryCoefficientWord a, fill false (tally s) ++ binaryCoefficientWord q) := by
        simp [binaryWordCancel, hlead, hbit, hb]
      simp only [eq, xorPrefix_get _ _ i ha, binaryCoefficientWord_get, hcancel,
        shiftedCoefficientWord_getD]
      by_cases hs : s ≤ i
      · simpa [hb, hs] using encodeBinaryCancel_coefficient (binaryCoeff a i)
          (binaryCoeff a (e + s)) (binaryCoeff q (i - s))
      · simp [hs]

private theorem lineup_tally_succ (j : ℕ) :
    Iter.lineup (tally (j + 1)) = Iter.lineup (tally j) ++ [tally j] := by
  rw [Iter.lined, Iter.lined, List.ofFn_succ_last]
  rfl

private theorem binaryWordCancelFold_encode {e n : ℕ} (q : Vector (ZMod 2) (e + 1))
    (steps : ℕ) (a : Vector (ZMod 2) n) :
    ((Iter.lineup (tally (steps - e))).reverse.foldl (fun p off => binaryWordCancelFold (p,off))
      (binaryCoefficientWord q, binaryCoefficientWord a)).2 =
        binaryCoefficientWord (binaryMonicRemainder q steps a) := by
  induction steps generalizing a with
  | zero => simp [binaryMonicRemainder, Iter.lined]
  | succ j ih =>
    by_cases h : e ≤ j
    · rw [show j + 1 - e = (j - e) + 1 by omega, lineup_tally_succ,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
      simp only [binaryWordCancelFold, binaryWordCancel_encode, binaryMonicRemainder, ite_eq_left h]
      exact ih _
    · simp [show j + 1 - e = 0 by omega, Iter.lined, binaryMonicRemainder, h]

theorem binaryWordRemainder_encode {e n : ℕ} (q : Vector (ZMod 2) (e + 1))
    (a : Vector (ZMod 2) n) :
    binaryWordRemainder (binaryCoefficientWord q, binaryCoefficientWord a) =
      binaryCoefficientWord (binaryMonicRemainder q n a) := by
  have hoffset : binaryWordOffsets (binaryCoefficientWord q, binaryCoefficientWord a) =
      (Iter.lineup (tally (n - e))).reverse := by
    unfold binaryWordOffsets
    rw [tally_length_eq (cutLists (modulusDegreeRuler (binaryCoefficientWord q),
      ruler (binaryCoefficientWord a))).2]
    simp [cutLists, modulusDegreeRuler_length]
  rw [binaryWordRemainder, hoffset]
  exact binaryWordCancelFold_encode q n a

private theorem wordHasOne_poly : Poly (fun w : Word => w.any id) := by
  let step (p : Bool × Bool) := p.1 || p.2
  have hstep : Easy step := Easy.finite _
  have fold := Poly.fold_left hstep.poly 1 1 (by
    intro s l _
    have one (b : Bool) : size b = 1 := by cases b <;> rfl
    rw [one]
    simp)
  have append {b : Bool} (w : Word) : w.foldl (fun a c => step (a,c)) b = (b || w.any id) := by
    induction w generalizing b with
    | nil => cases b <;> rfl
    | cons h w ih => simp [ih, step, Bool.or_assoc]
  have start : Poly (fun w : Word => (w, false)) := by fun_prop
  simpa [append] using start.compose fold

private theorem wordHasOne_encode {n : ℕ} (a : Vector (ZMod 2) n) :
    (binaryCoefficientWord a).any id = !binaryVectorZero a := by
  have hbit (v : ZMod 2) : v = 1 ↔ v ≠ 0 := by decide +revert
  have hzero : binaryVectorZero a = true ↔ ∀ i : Fin n, a[i.val] = 0 := by
    simp [binaryVectorZero, List.all_eq_true]
  have hany : (binaryCoefficientWord a).any id = true ↔ ∃ i : Fin n, a[i.val] ≠ 0 := by
    simp only [List.any_eq_true, binaryCoefficientWord, List.mem_ofFn, id_eq]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, (hbit _).mp (beq_iff_eq.mp hi)⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, beq_iff_eq.mpr ((hbit _).mpr hi)⟩
  apply Bool.eq_iff_iff.mpr
  rw [hany, Bool.not_eq_true', Bool.eq_false_iff]
  change _ ↔ ¬ (binaryVectorZero a = true)
  rw [hzero, not_forall]

private def binaryTrialStep (p : (Word × Bool) × Word) : Word × Bool :=
  (p.1.1, p.1.2 && (binaryWordRemainder (p.2,p.1.1)).any id)

/-- Test a monic candidate against the provided ordered divisor bank. The
candidate is kept once in the accumulator. -/
def binaryWordModulusTest (p : List Word × Word) : Bool :=
  (p.1.foldl (fun a q => binaryTrialStep (a,q)) (p.2,true)).2

private theorem binaryTrialFold_candidate (l : List Word) (p : Word × Bool) :
    (l.foldl (fun a q => binaryTrialStep (a,q)) p).1 = p.1 := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih => exact ih (binaryTrialStep (p,q))

theorem binaryWordModulusTest_poly : Poly binaryWordModulusTest := by
  have rem : Poly (fun p : (Word × Bool) × Word => binaryWordRemainder (p.2,p.1.1)) :=
    (show Poly (fun p : (Word × Bool) × Word => (p.2,p.1.1)) by fun_prop).compose
      binaryWordRemainder_poly
  have both : Easy (fun p : Bool × Bool => p.1 && p.2) := Easy.finite _
  have combine := ((show Poly (fun p : (Word × Bool) × Word => p.1.2) by fun_prop).pair
    (rem.compose wordHasOne_poly)).compose both.poly
  have step : Poly binaryTrialStep := (show Poly (fun p : (Word × Bool) × Word => p.1.1)
    by fun_prop).pair combine
  have fold := Poly.fold_left step 1 1 (by
    intro s l _
    have one (b : Bool) : size b = 1 := by cases b <;> rfl
    simp only [size_prod, one, binaryTrialFold_candidate, pow_one, Nat.one_mul]
    omega)
  have start : Poly (fun p : List Word × Word => (p.1,(p.2,true))) := by fun_prop
  exact (start.compose fold).sndCompose

theorem binaryWordModulusTest_bounded :
    ∃ C d : ℕ,
      let budget (p : List Word × Word) := C * (size p + 1) ^ d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordModulusTest p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := binaryWordModulusTest_poly
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

theorem binaryWordModulusTest_spec (l : List Word) (w : Word) :
    binaryWordModulusTest (l,w) = l.all (fun q => (binaryWordRemainder (q,w)).any id) := by
  have foldSpec (b : Bool) (l : List Word) :
      (l.foldl (fun a q => binaryTrialStep (a,q)) (w,b)).2 =
        (b && l.all (fun q => (binaryWordRemainder (q,w)).any id)) := by
    induction l generalizing b with
    | nil => cases b <;> rfl
    | cons q l ih =>
      rw [List.foldl_cons]
      change (l.foldl (fun a q => binaryTrialStep (a,q))
        (w, b && (binaryWordRemainder (q,w)).any id)).2 = _
      rw [ih]
      simp [Bool.and_assoc]
  simpa [binaryWordModulusTest] using foldSpec true l

theorem binaryWordMonicTest_iff {e n : ℕ} (q : Vector (ZMod 2) (e + 1)) (hq : q[e] = 1)
    (a : Vector (ZMod 2) n) :
    (binaryWordRemainder (binaryCoefficientWord q, binaryCoefficientWord a)).any id = true ↔
      binaryVectorPolynomial a %ₘ binaryVectorPolynomial q ≠ 0 := by
  rw [binaryWordRemainder_encode, wordHasOne_encode, Bool.not_eq_true', Bool.eq_false_iff]
  apply not_congr
  rw [binaryVectorZero_iff, binaryMonicRemainder_polynomial q hq]

end AdaptiveTape

#print axioms AdaptiveTape.binaryWordRemainder_bounded
#print axioms AdaptiveTape.binaryWordRemainder_encode
#print axioms AdaptiveTape.binaryWordModulusTest_bounded
#print axioms AdaptiveTape.binaryWordMonicTest_iff
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
