/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Uniform physical scan of packed predictor rows into coefficient words.

One uniform tape command `binaryRowChop` splits a little-endian packed word
`phrase (d * v) r` into its `v` coefficient words of length `d`, least
significant digit first.  The scan `physicalCoeffScan` applies this chop,
uniformly in `(d, v)`, to every row word in a list, producing a
`List (List Word)` whose `r`-th entry (for `r`-th packed row `phrase (d*v) r`)
is `List.ofFn (fun i : Fin v => phrase d ((r / (2^d)^i.val) % (2^d)))`. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-! ## `Bits.phrase` splits off its low `d` digits -/

private theorem phrase_split {d s r : ℕ} (hr : r < 2 ^ (d + s)) :
    phrase (d + s) r = phrase d (r % 2 ^ d) ++ phrase s (r / 2 ^ d) := by
  have hdiv : r / 2 ^ d < 2 ^ s := by
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simpa [pow_add, Nat.mul_comm] using hr)
  have hmod := Nat.mod_lt r (Nat.two_pow_pos d)
  apply word_inject
  · simp [phrase_length]
  · rw [value_phrase hr, value_append, phrase_length, value_phrase hmod, value_phrase hdiv]
    exact (Nat.mod_add_div r (2 ^ d)).symm

/-! ## One packed row: chop into `v` words of length `d` -/

private abbrev BlockState := (Tally × Word) × List Word

private def takeBlock (s : BlockState) : BlockState :=
  let p := cutLists (s.1.1, s.1.2)
  ((s.1.1, p.2), p.1 :: s.2)

private theorem takeBlock_easy : Easy takeBlock := by
  have cut : Easy (fun s : BlockState => cutLists (s.1.1, s.1.2)) := by fun_prop
  have keep : Easy (fun s : BlockState => (s.1.1, s.2)) := by fun_prop
  have put : Easy (fun s : (Tally × List Word) × (Word × Word) =>
      ((s.1.1, s.2.2), s.2.1 :: s.1.2)) := by fun_prop
  exact (keep.pair cut).compose put

private theorem takeBlock_size (s : BlockState) : size (takeBlock s) = size s + 2 := by
  have h : min s.1.1.length s.1.2.length + (s.1.2.length - s.1.1.length) = s.1.2.length := by omega
  simp only [takeBlock, cutLists, size_prod, size_cons, size_word, List.length_take,
    List.length_drop]
  omega

private theorem blockFold_size (v : Tally) (s : BlockState) :
    size (v.foldl (fun s _ => takeBlock s) s) = size s + 2 * v.length := by
  induction v generalizing s with
  | nil => simp
  | cons tick v ih =>
    rw [List.foldl_cons, ih, takeBlock_size, List.length_cons]
    omega

/-- Input is the word length `d`, the coefficient count `v`, and the
little-endian packed row.  Split off one coefficient word at each tick. -/
def binaryRowChop (p : (Tally × Tally) × Word) : List Word :=
  (p.1.2.foldl (fun s _ => takeBlock s) ((p.1.1, p.2), [])).2.reverse

theorem binaryRowChop_poly : Poly binaryRowChop := by
  have input : Easy (fun p : (Tally × Tally) × Word =>
      (p.1.2, ((p.1.1, p.2), ([] : List Word)))) := by fun_prop
  have read : Easy (fun p : BlockState × Unit => takeBlock p.1) :=
    Easy.fst.compose takeBlock_easy
  have fold := Poly.fold_left read.poly 2 1 (by
    intro s l pre
    have hlen := List.IsPrefix.length_le pre
    have hsize : s.1.length ≤ size s.1 := by rw [size_tally]; omega
    change size (l.foldl (fun s _ => takeBlock s) s.2) ≤ 2 * (size s + 1) ^ 1
    rw [blockFold_size, pow_one]
    simp only [size_prod]
    omega)
  have finish : Easy (fun s : BlockState => s.2.reverse) := by fun_prop
  exact (input.poly.compose fold).compose finish.poly

theorem binaryRowChop_bounded :
    ∃ C e : ℕ,
      let budget (p : (Tally × Tally) × Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryRowChop p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := binaryRowChop_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

private theorem blockFold_eq (d : ℕ) (v : Tally) (r : Fin ((2 ^ d) ^ v.length))
    (acc : List Word) :
    (v.foldl (fun s _ => takeBlock s) ((tally d, phrase (d * v.length) r.val), acc)) =
      ((tally d, ([] : Word)),
        (List.ofFn (fun i : Fin v.length =>
          phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d)))).reverse ++ acc) := by
  induction v generalizing acc with
  | nil => simp [phrase]
  | cons tick v ih =>
    let a := 2 ^ d
    let q : Fin (a ^ v.length) := ⟨r.val / a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2
      (by simpa [a, List.length_cons, pow_succ] using r.isLt)⟩
    have hsum : d * (v.length + 1) = d + d * v.length := by simp [Nat.mul_succ, Nat.add_comm]
    have hrt : r.val < 2 ^ (d + d * v.length) := by
      simpa only [List.length_cons, ← hsum, pow_mul] using r.isLt
    have hsplit := phrase_split (d := d) (s := d * v.length) hrt
    have hc : cutLists (tally d, phrase (d * (tick :: v).length) r.val) =
        (phrase d (r.val % a), phrase (d * v.length) q.val) := by
      simp [cutLists, a, q, tally_length, hsum, hsplit, phrase_length]
    have hzero : r.val % a = r.val / a ^ 0 % a := by simp
    have hsucc (i : Fin v.length) : r.val / a ^ i.succ.val % a = q.val / a ^ i.val % a := by
      change r.val / a ^ (i.val + 1) % a = r.val / a / a ^ i.val % a
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hstep : takeBlock ((tally d, phrase (d * (tick :: v).length) r.val), acc) =
        ((tally d, phrase (d * v.length) q.val), phrase d (r.val % a) :: acc) := by
      simp only [takeBlock, hc]
    have hofFn : List.ofFn (fun i : Fin v.length => phrase d (q.val / a ^ i.val % a)) =
        List.ofFn (fun i : Fin v.length => phrase d (r.val / a ^ i.succ.val % a)) :=
      congrArg List.ofFn (funext fun i => congrArg (phrase d) (hsucc i).symm)
    rw [List.foldl_cons, hstep, ih q (phrase d (r.val % a) :: acc), hofFn, List.ofFn_succ,
      List.reverse_cons]
    simp [a, hzero, List.append_assoc]

/-- The chop of the packed row `phrase (d * v) r` is its `v` coefficient
words, least significant digit first. -/
theorem binaryRowChop_correct (d v : ℕ) (r : Fin ((2 ^ d) ^ v)) :
    binaryRowChop ((tally d, tally v), phrase (d * v) r.val) =
      List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d))) := by
  let ticks := tally v
  have hv : ticks.length = v := tally_length _
  let r' : Fin ((2 ^ d) ^ ticks.length) := r.cast (congrArg (fun k => (2 ^ d) ^ k) hv.symm)
  have h := congrArg (fun s : BlockState => s.2.reverse) (blockFold_eq d ticks r' [])
  simp only [List.append_nil, List.reverse_reverse] at h
  have hcast (n : ℕ) (w : n = v) :
      List.ofFn (fun i : Fin n => phrase d ((r'.val / (2 ^ d) ^ i.val) % (2 ^ d))) =
        List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d))) := by
    subst n
    rfl
  change binaryRowChop ((tally d, ticks), phrase (d * v) r.val) = _
  rw [← hcast ticks.length hv, ← h]
  simp [binaryRowChop, hv, r']

/-- The same chop stated for a bare natural row index `r < 2 ^ (d * v)`. -/
theorem binaryRowChop_correct_nat (d v r : ℕ) (hr : r < 2 ^ (d * v)) :
    binaryRowChop ((tally d, tally v), phrase (d * v) r) =
      List.ofFn (fun i : Fin v => phrase d ((r / (2 ^ d) ^ i.val) % (2 ^ d))) := by
  have hr' : r < (2 ^ d) ^ v := by simpa [pow_mul] using hr
  exact binaryRowChop_correct d v ⟨r, hr'⟩

/-! ## The uniform scan over all packed rows -/

/-- Given tallies `d`, `v` and a list of packed rows, chop every row into
its `v` coefficient words of length `d` (little endian), uniformly. -/
def physicalCoeffScan (p : (Tally × Tally) × List Word) : List (List Word) :=
  polyPush binaryRowChop p

theorem physicalCoeffScan_poly : Poly physicalCoeffScan :=
  Poly.push (tally 0, tally 0) ([] : Word) binaryRowChop_poly

theorem physicalCoeffScan_bounded :
    ∃ C e : ℕ,
      let budget (p : (Tally × Tally) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (physicalCoeffScan p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := physicalCoeffScan_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

theorem physicalCoeffScan_length (d v : ℕ) (rows : List Word) :
    (physicalCoeffScan ((tally d, tally v), rows)).length = rows.length := by
  simp [physicalCoeffScan, polyPush]

/-- At the packed row `phrase (d * v) r`, the scan returns the `v`
coefficient words `phrase d ((r / (2^d)^i) % (2^d))`, little endian. -/
theorem physicalCoeffScan_correct (d v : ℕ) (r : Fin ((2 ^ d) ^ v)) :
    physicalCoeffScan ((tally d, tally v), [phrase (d * v) r.val]) =
      [List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d)))] := by
  simp [physicalCoeffScan, polyPush, binaryRowChop_correct]

/-- Scanning all packed rows `phrase (d * v) r` in order returns, for each
`r`, its digitwise coefficient list. -/
theorem physicalCoeffScan_all_correct (d v : ℕ) :
    physicalCoeffScan ((tally d, tally v),
        List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)) =
      List.ofFn (fun r : Fin ((2 ^ d) ^ v) =>
        List.ofFn (fun i : Fin v => phrase d ((r.val / (2 ^ d) ^ i.val) % (2 ^ d)))) := by
  unfold physicalCoeffScan polyPush
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun r => binaryRowChop_correct d v r)

/-- Each scanned row has exactly `v` words, each of length `d`. -/
theorem physicalCoeffScan_row_shape (d v : ℕ) (r : Fin ((2 ^ d) ^ v)) :
    ∀ w ∈ physicalCoeffScan ((tally d, tally v), [phrase (d * v) r.val]),
      w.length = v ∧ ∀ u ∈ w, u.length = d := by
  rw [physicalCoeffScan_correct]
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  refine ⟨by simp [phrase_length], fun u hu => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact phrase_length d _

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.binaryRowChop_poly
#print axioms AdaptiveTape.NativeGood.binaryRowChop_bounded
#print axioms AdaptiveTape.NativeGood.binaryRowChop_correct
#print axioms AdaptiveTape.NativeGood.physicalCoeffScan_poly
#print axioms AdaptiveTape.NativeGood.physicalCoeffScan_bounded
#print axioms AdaptiveTape.NativeGood.physicalCoeffScan_correct
#print axioms AdaptiveTape.NativeGood.physicalCoeffScan_all_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
