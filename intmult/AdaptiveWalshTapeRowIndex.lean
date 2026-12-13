/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Decode a packed predictor row index into consecutive field words. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

private abbrev CoefficientState := Tally × (Word × List Word)

private def takeCoefficient (s : CoefficientState) : CoefficientState :=
  let p := cutLists (s.1,s.2.1)
  (s.1,(p.2,p.1 :: s.2.2))

private theorem takeCoefficient_easy : Easy takeCoefficient := by
  have cut : Easy (fun s : CoefficientState => cutLists (s.1,s.2.1)) := by fun_prop
  have keep : Easy (fun s : CoefficientState => (s.1,s.2.2)) := by fun_prop
  have put : Easy (fun s : (Tally × List Word) × (Word × Word) => (s.1.1,(s.2.2,s.2.1 :: s.1.2))) := by
    fun_prop
  exact (keep.pair cut).compose put

private theorem takeCoefficient_size (s : CoefficientState) : size (takeCoefficient s) = size s + 2 := by
  have h : min s.1.length s.2.1.length + (s.2.1.length - s.1.length) = s.2.1.length := by omega
  simp only [takeCoefficient, cutLists, size_prod, size_cons, size_word, List.length_take, List.length_drop]
  omega

private theorem coefficientFold_size (v : Tally) (s : CoefficientState) :
    size (v.foldl (fun s _ => takeCoefficient s) s) = size s + 2 * v.length := by
  induction v generalizing s with
  | nil => simp
  | cons _ v ih =>
    rw [List.foldl_cons, ih, takeCoefficient_size, List.length_cons]
    omega

/-- Input is the field degree, the coefficient count, and the little-endian
packed row. Split off one coefficient at each tick. -/
def binaryCoefficientBlocks (p : (Tally × Tally) × Word) : List Word :=
  (p.1.2.foldl (fun s _ => takeCoefficient s) (p.1.1,(p.2,[]))).2.2.reverse

theorem binaryCoefficientBlocks_poly : Poly binaryCoefficientBlocks := by
  have input : Easy (fun p : (Tally × Tally) × Word => (p.1.2,(p.1.1,(p.2,([] : List Word))))) := by
    fun_prop
  have read : Easy (fun p : CoefficientState × Unit => takeCoefficient p.1) :=
    Easy.fst.compose takeCoefficient_easy
  have fold := Poly.fold_left read.poly 2 1 (by
    intro s l pre
    have hlen := List.IsPrefix.length_le pre
    have hsize : s.1.length ≤ size s.1 := by rw [size_tally]; omega
    change size (l.foldl (fun s _ => takeCoefficient s) s.2) ≤ 2 * (size s + 1) ^ 1
    rw [coefficientFold_size, pow_one]
    simp only [size_prod]
    omega)
  have finish : Easy (fun s : CoefficientState => s.2.2.reverse) := by fun_prop
  exact (input.poly.compose fold).compose finish.poly

private theorem phrase_split {d s r : ℕ} (hr : r < 2 ^ (d + s)) :
    phrase (d + s) r = phrase d (r % 2 ^ d) ++ phrase s (r / 2 ^ d) := by
  have hdiv : r / 2 ^ d < 2 ^ s := by
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simpa [pow_add, Nat.mul_comm] using hr)
  have hmod := Nat.mod_lt r (Nat.two_pow_pos d)
  apply word_inject
  · simp [phrase_length]
  · rw [value_phrase hr, value_append, phrase_length, value_phrase hmod, value_phrase hdiv]
    exact (Nat.mod_add_div r (2 ^ d)).symm

private theorem coefficientFold_eq (d : ℕ) (v : Tally) (r : Fin ((2 ^ d) ^ v.length))
    (acc : List Word) :
    let decode : Fin v.length → Fin (2 ^ d) := finFunctionFinEquiv.symm r
    (v.foldl (fun s _ => takeCoefficient s) (tally d,(phrase (d * v.length) r.val,acc))) =
      (tally d,([], (List.ofFn (fun i => phrase d (decode i).val)).reverse ++ acc)) := by
  induction v generalizing acc with
  | nil => simp [phrase]
  | cons tick v ih =>
    intro decode
    let a := 2 ^ d
    let q : Fin (a ^ v.length) := ⟨r.val / a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2
      (by simpa [a, List.length_cons, pow_succ] using r.isLt)⟩
    have hsum : d * (v.length + 1) = d + d * v.length := by simp [Nat.mul_succ, Nat.add_comm]
    have hrt : r.val < 2 ^ (d + d * v.length) := by
      simpa only [List.length_cons, ← hsum, pow_mul] using r.isLt
    have hsplit := phrase_split (d := d) (s := d * v.length) hrt
    have hc : cutLists (tally d,phrase (d * (tick :: v).length) r.val) =
        (phrase d (r.val % a),phrase (d * v.length) q.val) := by
      simp [cutLists, a, q, tally_length, hsum, hsplit, phrase_length]
    have hzero : (decode 0).val = r.val % a := by
      change r.val / a ^ 0 % a = _
      simp
    have hsucc (i : Fin v.length) : (decode i.succ).val = (finFunctionFinEquiv.symm q i).val := by
      change r.val / a ^ (i.val + 1) % a = r.val / a / a ^ i.val % a
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hstep : takeCoefficient (tally d,(phrase (d * (tick :: v).length) r.val,acc)) =
        (tally d,(phrase (d * v.length) q.val,phrase d (r.val % a) :: acc)) := by
      simp only [takeCoefficient, hc]
    rw [List.foldl_cons, hstep, ih q (phrase d (r.val % a) :: acc), List.ofFn_succ,
      List.reverse_cons, List.append_assoc, hzero]
    apply congrArg (fun z : List Word => (tally d,(([] : Word),z.reverse ++ phrase d (r.val % a) :: acc)))
    exact congrArg List.ofFn (funext fun i => congrArg (phrase d) (hsucc i).symm)

/-- The emitted coefficient list is in Mathlib's radix order, which the
abstract `shiftFieldRowOrder` uses. -/
theorem binaryCoefficientBlocks_correct (d v : ℕ) (r : Fin ((2 ^ d) ^ v)) :
    binaryCoefficientBlocks ((tally d,tally v),phrase (d * v) r.val) =
      List.ofFn (fun i : Fin v => phrase d ((finFunctionFinEquiv.symm r) i).val) := by
  let ticks := tally v
  have hv : ticks.length = v := tally_length _
  let r' : Fin ((2 ^ d) ^ ticks.length) := r.cast (congrArg (fun k => (2 ^ d) ^ k) hv.symm)
  have h := congrArg (fun s : CoefficientState => s.2.2.reverse) (coefficientFold_eq d ticks r' [])
  simp only [List.append_nil, List.reverse_reverse] at h
  change binaryCoefficientBlocks ((tally d,ticks),phrase (d * v) r.val) = _
  have hcast (n : ℕ) (w : n = v) :
      List.ofFn (fun i : Fin n => phrase d
        ((finFunctionFinEquiv.symm (r.cast (congrArg (fun k => (2 ^ d) ^ k) w.symm))) i).val) =
      List.ofFn (fun i : Fin v => phrase d ((finFunctionFinEquiv.symm r) i).val) := by
    subst n
    rfl
  rw [← hcast ticks.length hv, ← h]
  simp [binaryCoefficientBlocks, hv, r']

end AdaptiveTape

#print axioms AdaptiveTape.binaryCoefficientBlocks_poly
#print axioms AdaptiveTape.binaryCoefficientBlocks_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
