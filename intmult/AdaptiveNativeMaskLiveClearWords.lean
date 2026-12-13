/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveClearBatch
import ChartUnits

/-!
# Prepared clear-coefficient words: one pivot read, halved numerators, chart words

The previous module (`AdaptiveNativeMaskLiveClearBatch`) emitted the ordered first-pivot clear
batches as *signs and unhalved numerator words* with a *shared halved denominator word*, and its
decoding lemma rebuilt the coefficient from the record rather than from the emitted list.  It also
fed the whole live record through the fold, so the mask scan was re-run at every emitted index.

This module fixes all three points.

* **One pivot read.**  `prepOf` performs the single scan (`batchPivotRow`, `batchPivotCol`,
  `batchPivot`) *once*, together with the shared two-adic key `keyTally (batchPivot q)`, and packs
  them into a `BatchPrep` record.  The fold below runs over `BatchPrep`, so its step function
  `prepRowElem : BatchPrep × Tally → Bool × Tally` is scan-free: the pivot is never re-read.
* **Normalized emission.**  Each emitted numerator word is the **halved** word
  `tally (num.length / 2 ^ v)` (`prepRowNum`), paired with the shared halved denominator word, so
  the emitted `(sign, numerator word, denominator word)` triple is exactly the clear-tape fraction
  of `AdaptiveNativeMaskLiveClearTape` — not an unhalved numerator over a halved denominator.
* **Readback from the emitted list.**  `decodeAt` decodes the **actual** output lists of
  `clearRowWords`/`clearColWords` at an ordinal, with the **actual** emitted denominator word; the
  main theorem says that decoded fraction is *literally* `clearRowFrac (fusedInput …)` and hence
  evaluates to the step's `cornerRatio`.
* **Chart words.**  `prepRowChart`/`prepColChart` emit the coefficient as a `ChartFraction` —
  sign bit, `born` of the halved numerator length, `born` of the halved denominator length (the
  existing bounded unary→binary conversion `Carry.easy_chart : Easy (fun s : Tally => born s.length)`)
  — and `chartFractionResidue_spec` gives the exactness of the residue modulo the slot width.  No
  arbitrary offset is used: the width is a parameter, the schedule is not claimed here.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveClearWords

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Bits (value)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveFused
open AdaptiveTape.InterchangeNativeMaskLiveFrac
open AdaptiveTape.InterchangeNativeMaskLiveOddFrac
open AdaptiveTape.InterchangeNativeMaskLiveClearTape
open AdaptiveTape.InterchangeNativeMaskLiveClearBatch
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (OddFraction RowAdd HasOddDenominator)

/-! ## 1. The prepared record: one scan, one key -/

/-- The prepared batch record, computed **once** from the live input: the mask word, the unary
label and time counts, the pivot row, the pivot column, the pivot value word, and the shared
two-adic halving key of the pivot word. -/
abbrev BatchPrep := List Bool × Tally × Tally × Tally × Tally × Tally × Tally

/-- The mask word. -/
def prepMask (p : BatchPrep) : List Bool := p.1
/-- The unary label count. -/
def prepLab (p : BatchPrep) : Tally := p.2.1
/-- The unary time count. -/
def prepTim (p : BatchPrep) : Tally := p.2.2.1
/-- The pivot row, as the mask scan reports it. -/
def prepRow (p : BatchPrep) : Tally := p.2.2.2.1
/-- The pivot column, as the mask scan reports it. -/
def prepCol (p : BatchPrep) : Tally := p.2.2.2.2.1
/-- The pivot value word (the shared clear denominator before halving). -/
def prepPiv (p : BatchPrep) : Tally := p.2.2.2.2.2.1
/-- The shared two-adic halving key of the pivot word. -/
def prepKey (p : BatchPrep) : Tally := p.2.2.2.2.2.2

/-- **The prepared record of a live input.**  This is the *only* place the mask scan is read:
everything downstream sees the packed record, so the pivot is computed once, not once per emitted
coefficient. -/
def prepOf (q : ClearBatchInput) : BatchPrep :=
  (q.2, (q.1.1, (q.1.2, (batchPivotRow q, (batchPivotCol q,
    (batchPivot q, keyTally (batchPivot q)))))))

/-- The shared halved clear denominator word, computed once from the prepared record. -/
def prepDen (p : BatchPrep) : Tally := (halveTimes ((prepPiv p, prepPiv p), prepKey p)).2

/-- The number of emitted coefficients `r = labelCount - 1`, from the prepared record. -/
def prepCnt (p : BatchPrep) : Tally := subTally (prepLab p, tally 1)

theorem prepDen_prepOf (q : ClearBatchInput) : prepDen (prepOf q) = batchDen q := rfl

theorem prepCnt_prepOf (q : ClearBatchInput) : prepCnt (prepOf q) = batchCount q := rfl

/-! ## 2. Scan-free element reads, with the numerator already halved -/

/-- The row read at index word `k`: the corner row if `k` is the pivot row. -/
def prepRowMid (p : BatchPrep) (k : Tally) : Tally :=
  bif sameTally (prepRow p) k then cornerTally (prepLab p) else k

/-- The column read at index word `k`. -/
def prepColMid (p : BatchPrep) (k : Tally) : Tally :=
  bif sameTally (prepCol p) k then cornerTally (prepLab p) else k

/-- **The unhalved pivot-column read at index `k`**, from the prepared record only. -/
def prepRowRaw (p : BatchPrep) (k : Tally) : Tally :=
  liveEntryTally (((prepLab p, prepTim p), (prepRowMid p k, prepCol p)), prepMask p)

/-- **The unhalved pivot-row read at column `k`**. -/
def prepColRaw (p : BatchPrep) (k : Tally) : Tally :=
  liveEntryTally (((prepLab p, prepTim p), (prepRow p, prepColMid p k)), prepMask p)

/-- **The halved numerator word emitted at index `k`**: halved once per mark of the *stored* key,
so no two-adic valuation is recomputed while the batch is emitted. -/
def prepRowNum (p : BatchPrep) (k : Tally) : Tally :=
  (halveTimes ((prepRowRaw p k, prepPiv p), prepKey p)).1

/-- The halved numerator word of the column clear at index `k`. -/
def prepColNum (p : BatchPrep) (k : Tally) : Tally :=
  (halveTimes ((prepColRaw p k, prepPiv p), prepKey p)).1

/-- The row-clear sign at index word `k` (the reach sign, negated). -/
def prepRowSign (p : BatchPrep) (k : Tally) : Bool := !sameTally (prepRow p) k

/-- The column-clear sign at index word `k`. -/
def prepColSign (p : BatchPrep) (k : Tally) : Bool := !sameTally (prepCol p) k

/-- The row-clear element at index word `k`: its sign and its **halved** numerator word. -/
def prepRowElem (p : BatchPrep) (k : Tally) : Bool × Tally := (prepRowSign p k, prepRowNum p k)

/-- The column-clear element at index word `k`. -/
def prepColElem (p : BatchPrep) (k : Tally) : Bool × Tally := (prepColSign p k, prepColNum p k)

/-! ### Polynomiality of the prepared reads -/

@[fun_prop]
theorem prepMask_poly : Poly prepMask := by unfold prepMask; fun_prop

@[fun_prop]
theorem prepLab_poly : Poly prepLab := by unfold prepLab; fun_prop

@[fun_prop]
theorem prepTim_poly : Poly prepTim := by unfold prepTim; fun_prop

@[fun_prop]
theorem prepRow_poly : Poly prepRow := by unfold prepRow; fun_prop

@[fun_prop]
theorem prepCol_poly : Poly prepCol := by unfold prepCol; fun_prop

@[fun_prop]
theorem prepPiv_poly : Poly prepPiv := by unfold prepPiv; fun_prop

@[fun_prop]
theorem prepKey_poly : Poly prepKey := by unfold prepKey; fun_prop

@[fun_prop]
theorem prepOf_poly : Poly prepOf := by unfold prepOf; fun_prop

@[fun_prop]
theorem prepDen_poly : Poly prepDen := by unfold prepDen; fun_prop

@[fun_prop]
theorem prepCnt_poly : Poly prepCnt := by unfold prepCnt; fun_prop

@[fun_prop]
theorem prepRowMid_poly : Poly (fun i : BatchPrep × Tally => prepRowMid i.1 i.2) := by
  unfold prepRowMid; fun_prop

@[fun_prop]
theorem prepColMid_poly : Poly (fun i : BatchPrep × Tally => prepColMid i.1 i.2) := by
  unfold prepColMid; fun_prop

@[fun_prop]
theorem prepRowRaw_poly : Poly (fun i : BatchPrep × Tally => prepRowRaw i.1 i.2) := by
  unfold prepRowRaw
  have h : Poly (fun i : BatchPrep × Tally =>
      (((prepLab i.1, prepTim i.1), (prepRowMid i.1 i.2, prepCol i.1)), prepMask i.1)) := by
    fun_prop
  exact h.compose liveEntryTally_poly

@[fun_prop]
theorem prepColRaw_poly : Poly (fun i : BatchPrep × Tally => prepColRaw i.1 i.2) := by
  unfold prepColRaw
  have h : Poly (fun i : BatchPrep × Tally =>
      (((prepLab i.1, prepTim i.1), (prepRow i.1, prepColMid i.1 i.2)), prepMask i.1)) := by
    fun_prop
  exact h.compose liveEntryTally_poly

@[fun_prop]
theorem prepRowNum_poly : Poly (fun i : BatchPrep × Tally => prepRowNum i.1 i.2) := by
  unfold prepRowNum; fun_prop

@[fun_prop]
theorem prepColNum_poly : Poly (fun i : BatchPrep × Tally => prepColNum i.1 i.2) := by
  unfold prepColNum; fun_prop

@[fun_prop]
theorem prepRowSign_poly : Poly (fun i : BatchPrep × Tally => prepRowSign i.1 i.2) := by
  unfold prepRowSign; fun_prop

@[fun_prop]
theorem prepColSign_poly : Poly (fun i : BatchPrep × Tally => prepColSign i.1 i.2) := by
  unfold prepColSign; fun_prop

@[fun_prop]
theorem prepRowElem_poly : Poly (fun i : BatchPrep × Tally => prepRowElem i.1 i.2) := by
  unfold prepRowElem; fun_prop

@[fun_prop]
theorem prepColElem_poly : Poly (fun i : BatchPrep × Tally => prepColElem i.1 i.2) := by
  unfold prepColElem; fun_prop

/-! ### The prepared reads agree with the live-record reads -/

theorem prepRowRaw_prepOf (q : ClearBatchInput) (k : Tally) :
    prepRowRaw (prepOf q) k = batchRowNum q k := rfl

theorem prepColRaw_prepOf (q : ClearBatchInput) (k : Tally) :
    prepColRaw (prepOf q) k = batchColNum q k := rfl

theorem prepRowSign_prepOf (q : ClearBatchInput) (k : Tally) :
    prepRowSign (prepOf q) k = batchRowSign q k := rfl

theorem prepColSign_prepOf (q : ClearBatchInput) (k : Tally) :
    prepColSign (prepOf q) k = batchColSign q k := rfl

/-- **The emitted numerator word is the halved word**: `prepRowNum` is definitionally the first
component of `clearWords`, i.e. the numerator stripped of the pivot word's two-adic key. -/
theorem prepRowNum_prepOf (q : ClearBatchInput) (k : Tally) :
    prepRowNum (prepOf q) k = (clearWords (batchRowNum q k) (batchPivot q)).1 := rfl

theorem prepColNum_prepOf (q : ClearBatchInput) (k : Tally) :
    prepColNum (prepOf q) k = (clearWords (batchColNum q k) (batchPivot q)).1 := rfl

/-! ## 3. The fold over the prepared record: order, cost, polynomiality -/

/-- Fold accumulator of the batch: the signs and the numerator words accumulated in reverse
(cons) order, and the on-tape index word, advanced by one appended unit per step. -/
abbrev PrepAcc := (List Bool × List Tally) × Tally

/-- **One step of the batch fold**: cons the element at the current on-tape index, advance the
index by one unit.  The record rides along in the state, so the step is a function of one input
and the batch is a plain `List.foldl`. -/
def prepStep (f : BatchPrep × Tally → Bool × Tally)
    (s : PrepAcc × BatchPrep) (_u : Unit := ()) : PrepAcc × BatchPrep :=
  let e := f (s.2, s.1.2)
  (((e.1 :: s.1.1.1, e.2 :: s.1.1.2), s.1.2 ++ [()]), s.2)

/-- The raw fold over the generated counter: no guard, no pivot check. -/
def prepFoldRaw (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep) :
    PrepAcc × BatchPrep :=
  (prepCnt q).foldl (fun s u => prepStep f s u) ((([], []), []), q)

/-- **The emitted lists in index order.** -/
def prepFold (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep) :
    List Bool × List Tally :=
  ((prepFoldRaw f q).1.1.1.reverse, (prepFoldRaw f q).1.1.2.reverse)

/-- **The decoded order of the fold** (signs).  Folding over a unary counter `l` from index word
`idx` conses the elements at the on-tape indices `idx, idx+1, …` in order — the indices are
*generated on tape*, never supplied. -/
theorem prepFoldAux_signs (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => prepStep f s u) (((accs, accn), idx), q)).1.1.1 =
      (List.ofFn (fun k : Fin l.length => (f (q, idx ++ tally k.1)).1)).reverse ++ accs := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : prepStep f (((accs, accn), idx), q) u =
        ((((f (q, idx)).1 :: accs, (f (q, idx)).2 :: accn), idx ++ [()]), q) := rfl
    rw [hstep, ih, List.ofFn_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 1
    · refine congrArg List.reverse ?_
      rw [List.ofFn_inj]
      funext k
      simp only [Fin.val_succ, tally_succ, List.append_assoc, List.singleton_append]
    · simp

/-- **The decoded order of the fold** (numerator words). -/
theorem prepFoldAux_nums (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => prepStep f s u) (((accs, accn), idx), q)).1.1.2 =
      (List.ofFn (fun k : Fin l.length => (f (q, idx ++ tally k.1)).2)).reverse ++ accn := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : prepStep f (((accs, accn), idx), q) u =
        ((((f (q, idx)).1 :: accs, (f (q, idx)).2 :: accn), idx ++ [()]), q) := rfl
    rw [hstep, ih, List.ofFn_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 1
    · refine congrArg List.reverse ?_
      rw [List.ofFn_inj]
      funext k
      simp only [Fin.val_succ, tally_succ, List.append_assoc, List.singleton_append]
    · simp

/-- **The on-tape index advances by exactly one unit per emitted element.** -/
theorem prepFoldAux_idx (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => prepStep f s u) (((accs, accn), idx), q)).1.2 =
      idx ++ tally l.length := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : prepStep f (((accs, accn), idx), q) u =
        ((((f (q, idx)).1 :: accs, (f (q, idx)).2 :: accn), idx ++ [()]), q) := rfl
    rw [hstep, ih, List.length_cons, tally_succ, List.append_assoc,
      List.singleton_append]

/-- **The signs come out in index order.** -/
theorem prepFold_fst (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep) :
    (prepFold f q).1 =
      List.ofFn (fun k : Fin (prepCnt q).length => (f (q, tally k.1)).1) := by
  unfold prepFold prepFoldRaw
  rw [prepFoldAux_signs f q (prepCnt q) [] [] []]
  simp

/-- **The numerator words come out in index order.** -/
theorem prepFold_snd (f : BatchPrep × Tally → Bool × Tally) (q : BatchPrep) :
    (prepFold f q).2 =
      List.ofFn (fun k : Fin (prepCnt q).length => (f (q, tally k.1)).2) := by
  unfold prepFold prepFoldRaw
  rw [prepFoldAux_nums f q (prepCnt q) [] [] []]
  simp

@[fun_prop]
theorem prepStep_poly {f : BatchPrep × Tally → Bool × Tally} (hf : Poly f) :
    Poly (fun i : (PrepAcc × BatchPrep) × Unit => prepStep f i.1 i.2) := by
  unfold prepStep
  fun_prop

/-! ## 3. Polynomial time and space for the ordered emission -/

/-- **One emission step** grows the accumulator by the emitted element plus the index advance. -/
theorem prepStep_size (f : BatchPrep × Tally → Bool × Tally)
    (s : PrepAcc × BatchPrep) :
    size (prepStep f s) ≤ size s + 2 * size (f (s.2, s.1.2)) + 2 := by
  have h1 : size (s.1.2 ++ [()]) = size s.1.2 + 2 := size_unit_append _
  have h2 : size (f (s.2, s.1.2))
      = size (f (s.2, s.1.2)).1 + size (f (s.2, s.1.2)).2 + 1 := size_prod _
  simp only [prepStep, size_prod, size_cons, h1]
  omega

/-- The per-step charge of the emission: one element at the current (generated) index value. -/
def prepCharge (D k : ℕ) (q : BatchPrep) (t : ℕ) : ℕ :=
  D * (size q + 2 * t + 8) ^ k + 2 * t + 20

/-- The charge is monotone in the generated index length. -/
theorem prepCharge_mono {D k : ℕ} {q : BatchPrep} {t t' : ℕ} (h : t ≤ t') :
    prepCharge D k q t ≤ prepCharge D k q t' := by
  unfold prepCharge
  have h1 : size q + 2 * t + 8 ≤ size q + 2 * t' + 8 := by omega
  have hp := Nat.pow_le_pow_left h1 k
  have := Nat.mul_le_mul_left D hp
  omega

/-- The charge of one step, in terms of the generated index length. -/
theorem prepStep_size_of {C k : ℕ} {f : BatchPrep × Tally → Bool × Tally}
    (hC : ∀ x : BatchPrep × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (q : BatchPrep) (s : PrepAcc × BatchPrep) (hm : s.2 = q) :
    size (prepStep f s) ≤ size s + prepCharge (2 * C + 2) k q (s.1.2.length + 1) := by
  have hr : size (f (s.2, s.1.2)) ≤ C * (size q + 2 * s.1.2.length + 3) ^ k := by
    have h := hC (s.2, s.1.2)
    have hsp : size (s.2, s.1.2) = size q + (2 * s.1.2.length + 1) + 1 := by
      rw [size_prod, hm, size_tally]
    rw [hsp] at h
    calc size (f (s.2, s.1.2)) ≤ C * (size q + (2 * s.1.2.length + 1) + 1 + 1) ^ k := h
      _ = C * (size q + 2 * s.1.2.length + 3) ^ k := by ring_nf
  have hb := prepStep_size f s
  unfold prepCharge
  have hmono : 2 * (C * (size q + 2 * s.1.2.length + 3) ^ k)
      ≤ (2 * C + 2) * (size q + 2 * (s.1.2.length + 1) + 8) ^ k := by
    have hbase : size q + 2 * s.1.2.length + 3
        ≤ size q + 2 * (s.1.2.length + 1) + 8 := by omega
    have hp := Nat.pow_le_pow_left hbase k
    calc 2 * (C * (size q + 2 * s.1.2.length + 3) ^ k)
        = 2 * C * (size q + 2 * s.1.2.length + 3) ^ k := by ring
      _ ≤ (2 * C + 2) * (size q + 2 * (s.1.2.length + 1) + 8) ^ k :=
          Nat.mul_le_mul (by omega) hp
  omega

/-- **Growth over a suffix of the counter is linear in the number of emitted elements**, the
per-step charge being one element at the current (generated) index value. -/
theorem prepFold_size {C k : ℕ} {f : BatchPrep × Tally → Bool × Tally}
    (hC : ∀ x : BatchPrep × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (q : BatchPrep) (lab : Tally) (s : PrepAcc × BatchPrep) (hm : s.2 = q) :
    size (lab.foldl (fun x _ => prepStep f x) s) ≤
      size s + lab.length * prepCharge (2 * C + 2) k q (s.1.2.length + lab.length) := by
  induction lab generalizing s with
  | nil => simp [prepCharge]
  | cons u lab ih =>
    rw [List.foldl_cons, List.length_cons]
    have hm' : (prepStep f s).2 = q := by
      show s.2 = q
      exact hm
    have hidx : (prepStep f s).1.2.length = s.1.2.length + 1 := by
      simp only [prepStep, List.length_append, List.length_singleton]
    have hIH := ih (prepStep f s) hm'
    rw [hidx] at hIH
    have harg : s.1.2.length + 1 + lab.length = s.1.2.length + (lab.length + 1) := by omega
    rw [harg] at hIH
    have hstep : size (prepStep f s) ≤ size s + prepCharge (2 * C + 2) k q
        (s.1.2.length + (lab.length + 1)) := by
      have h := prepStep_size_of hC q s hm
      have hmono := prepCharge_mono (D := 2 * C + 2) (k := k) (q := q)
        (t := s.1.2.length + 1) (t' := s.1.2.length + 1 + lab.length) (by omega)
      rw [harg] at hmono
      omega
    have e : (lab.length + 1) * prepCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1))
        = prepCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1))
          + lab.length * prepCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1)) := by
      ring
    rw [e]
    omega

/-- **The emission's growth is polynomial**: over any suffix of the counter the accumulated state
stays inside `(41 + 5ᵏ·(2C+2))·(size u + 1)^(k+2)`, the shape `Poly.fold_left` asks for. -/
theorem prepFold_bound {C k : ℕ} {f : BatchPrep × Tally → Bool × Tally}
    (hC : ∀ x : BatchPrep × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (u : List Unit × (PrepAcc × BatchPrep)) (lab : List Unit) (h : lab <+: u.1) :
    size (lab.foldl (fun x _ => prepStep f x) u.2)
      ≤ (41 + (2 * C + 2) * 5 ^ k) * (size u + 1) ^ (k + 2) := by
  obtain ⟨p, hp⟩ := h
  have hmain := prepFold_size hC u.2.2 lab u.2 rfl
  have hU : 1 ≤ size u := size_pos u
  have hsz : size u = size u.1 + size u.2 + 1 := size_prod u
  have hsz2 : size u.2 = size u.2.1 + size u.2.2 + 1 := size_prod u.2
  have hsz3 : size u.2.1 = size u.2.1.1 + size u.2.1.2 + 1 := size_prod u.2.1
  have hlen1 : u.1.length ≤ size u.1 := by
    have := costSum_le_length_size u.1
    omega
  have hlab1 : lab.length ≤ size u.1 := by
    have h1 : lab.length ≤ u.1.length := by rw [← hp]; simp
    omega
  have hidx1 : u.2.1.2.length ≤ size u.2.1.2 := length_le_size u.2.1.2
  have hbase : size u.2.2 + 2 * (u.2.1.2.length + lab.length) + 8 ≤ 5 * (size u + 1) := by
    simp only [hsz, hsz2, hsz3] at *
    omega
  have hpow : (size u.2.2 + 2 * (u.2.1.2.length + lab.length) + 8) ^ k
      ≤ 5 ^ k * (size u + 1) ^ k := by
    calc (size u.2.2 + 2 * (u.2.1.2.length + lab.length) + 8) ^ k
        ≤ (5 * (size u + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 5 ^ k * (size u + 1) ^ k := Nat.mul_pow 5 (size u + 1) k
  have hcharge : prepCharge (2 * C + 2) k u.2.2 (u.2.1.2.length + lab.length)
      ≤ (2 * C + 2) * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 20 := by
    unfold prepCharge
    have h1 : (2 * C + 2) * (size u.2.2 + 2 * (u.2.1.2.length + lab.length) + 8) ^ k
        ≤ (2 * C + 2) * (5 ^ k * (size u + 1) ^ k) := Nat.mul_le_mul_left _ hpow
    have h2 : 2 * (u.2.1.2.length + lab.length) ≤ 2 * size u := by
      simp only [hsz, hsz2, hsz3] at *
      omega
    omega
  have hlen : lab.length ≤ size u := by
    simp only [hsz] at *
    omega
  have hmul : lab.length * prepCharge (2 * C + 2) k u.2.2 (u.2.1.2.length + lab.length)
      ≤ size u * ((2 * C + 2) * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 20) :=
    Nat.mul_le_mul hlen hcharge
  have h1 : size u + 1 ≤ (size u + 1) ^ (k + 2) := by
    calc size u + 1 = (size u + 1) ^ 1 := (pow_one _).symm
      _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (size u + 1) * (size u + 1) ≤ (size u + 1) ^ (k + 2) := by
    calc (size u + 1) * (size u + 1) = (size u + 1) ^ 2 := (pow_two _).symm
      _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (2 * C + 2) * (5 ^ k * (size u * (size u + 1) ^ k))
      ≤ (2 * C + 2) * 5 ^ k * (size u + 1) ^ (k + 2) := by
    have h5 : size u * (size u + 1) ^ k ≤ (size u + 1) ^ (k + 2) := by
      calc size u * (size u + 1) ^ k ≤ (size u + 1) * (size u + 1) ^ k :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (size u + 1) ^ (k + 1) := (pow_succ' _ _).symm
        _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 * C + 2) * (5 ^ k * (size u * (size u + 1) ^ k))
        = (2 * C + 2) * 5 ^ k * (size u * (size u + 1) ^ k) := by ring
      _ ≤ (2 * C + 2) * 5 ^ k * (size u + 1) ^ (k + 2) := Nat.mul_le_mul_left _ h5
  have h6 : 2 * (size u * size u) ≤ 2 * (size u + 1) ^ (k + 2) := by
    have h7 : size u * size u ≤ (size u + 1) * (size u + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h8 : (size u + 1) * (size u + 1) ≤ (size u + 1) ^ (k + 2) := h2
    omega
  have hstep1 : size u.2 + lab.length * prepCharge (2 * C + 2) k u.2.2
        (u.2.1.2.length + lab.length)
      ≤ size u + size u * ((2 * C + 2) * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 20) := by
    have hs2 : size u.2 ≤ size u := by omega
    omega
  have hE : size u + size u * ((2 * C + 2) * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 20)
      = size u + (2 * C + 2) * (5 ^ k * (size u * (size u + 1) ^ k)) + 2 * (size u * size u)
        + 20 * size u := by ring
  rw [hE] at hstep1
  nlinarith [hmain, hstep1, h1, h4, h6, hU]

/-- **The whole ordered emission is polynomial-time**, by folding the bounded step over the
generated counter. -/
theorem prepFoldRaw_poly {f : BatchPrep × Tally → Bool × Tally} (hf : Poly f) :
    Poly (prepFoldRaw f) := by
  obtain ⟨k, C, hC⟩ := hf.length
  have hfold := Poly.fold_left
    (f := fun x : (PrepAcc × BatchPrep) × Unit => prepStep f x.1 x.2)
    (prepStep_poly hf) (41 + (2 * C + 2) * 5 ^ k) (k + 2) (prepFold_bound hC)
  have hin : Poly (fun q : BatchPrep =>
      ((prepCnt q), (((([], []), []), q) : PrepAcc × BatchPrep))) := by fun_prop
  exact hin.compose hfold

@[fun_prop]
theorem prepFold_poly {f : BatchPrep × Tally → Bool × Tally} (hf : Poly f) :
    Poly (prepFold f) := by
  have h := prepFoldRaw_poly hf
  have hs : Poly (fun q : BatchPrep =>
      (prepFoldRaw f q : PrepAcc × BatchPrep).1.1.1.reverse) :=
    h.fstCompose.fstCompose.fstCompose.rev
  have hn : Poly (fun q : BatchPrep =>
      (prepFoldRaw f q : PrepAcc × BatchPrep).1.1.2.reverse) :=
    h.fstCompose.fstCompose.sndCompose.rev
  exact hs.pair hn


/-! ## 4. The normalized clear-word batches -/

/-- **The row-clear words off the tape**: signs in index order, **halved** numerator words in index
order, and the shared halved denominator word.  Every piece is read from the prepared record, so the
mask scan runs once and the emitted triple is the *normalized* clear fraction (halved numerator over
halved denominator), not an unhalved numerator over a halved denominator. -/
def clearRowWords (q : ClearBatchInput) : ClearBatchOut :=
  bif zeroTally (prepPiv (prepOf q)) then emptyBatch
  else
    let s := prepFold (fun i : BatchPrep × Tally => prepRowElem i.1 i.2) (prepOf q)
    (s.1, (s.2, prepDen (prepOf q)))

/-- **The column-clear words off the tape**. -/
def clearColWords (q : ClearBatchInput) : ClearBatchOut :=
  bif zeroTally (prepPiv (prepOf q)) then emptyBatch
  else
    let s := prepFold (fun i : BatchPrep × Tally => prepColElem i.1 i.2) (prepOf q)
    (s.1, (s.2, prepDen (prepOf q)))

@[fun_prop]
theorem clearRowWords_poly : Poly clearRowWords := by
  unfold clearRowWords
  fun_prop

@[fun_prop]
theorem clearColWords_poly : Poly clearColWords := by
  unfold clearColWords
  fun_prop

/-- **The emitted pair of normalized clear-word batches.** -/
def clearWordPair (q : ClearBatchInput) : ClearBatchOut × ClearBatchOut :=
  (clearRowWords q, clearColWords q)

@[fun_prop]
theorem clearWordPair_poly : Poly clearWordPair := by
  unfold clearWordPair
  fun_prop

/-- **A genuine bounded tape task for the normalized clear-word batches**: the input is the live
record, the pivot is read once (`prepOf`), the indices are generated from the label tally, and the
numerator of every emitted coefficient is halved with the *stored* key. -/
theorem clearWordPair_bounded :
    ∃ C e : ℕ,
      let budget (q : ClearBatchInput) := C * (size q + 1) ^ e
      BoundedTask budget (fun q => size q + budget q) send
        (fun q => send (clearWordPair q)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := clearWordPair_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- **No pivot, no coefficients** (row side). -/
theorem clearRowWords_zero (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length = 0) :
    clearRowWords q = emptyBatch := by
  unfold clearRowWords
  rw [zeroTally_eq_true h]
  rfl

/-- **No pivot, no coefficients** (column side). -/
theorem clearColWords_zero (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length = 0) :
    clearColWords q = emptyBatch := by
  unfold clearColWords
  rw [zeroTally_eq_true h]
  rfl

/-- **The decoded order of the row batch** (signs). -/
theorem clearRowWords_signs (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearRowWords q).1 =
      List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepRowSign (prepOf q) (tally k.1)) := by
  unfold clearRowWords
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [prepFold_fst]
  simp only [prepRowElem]

/-- **The decoded order of the row batch** (halved numerator words). -/
theorem clearRowWords_nums (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearRowWords q).2.1 =
      List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepRowNum (prepOf q) (tally k.1)) := by
  unfold clearRowWords
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [prepFold_snd]
  simp only [prepRowElem]

/-- **The shared denominator word** is emitted once, not per coefficient. -/
theorem clearRowWords_den (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearRowWords q).2.2 = prepDen (prepOf q) := by
  unfold clearRowWords
  rw [zeroTally_eq_false h, Bool.cond_false]

/-- **The decoded order of the column batch** (signs). -/
theorem clearColWords_signs (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearColWords q).1 =
      List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepColSign (prepOf q) (tally k.1)) := by
  unfold clearColWords
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [prepFold_fst]
  simp only [prepColElem]

/-- **The decoded order of the column batch** (halved numerator words). -/
theorem clearColWords_nums (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearColWords q).2.1 =
      List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepColNum (prepOf q) (tally k.1)) := by
  unfold clearColWords
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [prepFold_snd]
  simp only [prepColElem]

/-- **The shared denominator word** (column side). -/
theorem clearColWords_den (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearColWords q).2.2 = prepDen (prepOf q) := by
  unfold clearColWords
  rw [zeroTally_eq_false h, Bool.cond_false]

theorem clearRowWords_signs_length (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearRowWords q).1.length = (prepCnt (prepOf q)).length := by
  rw [clearRowWords_signs q h, List.length_ofFn]

theorem clearRowWords_nums_length (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    (clearRowWords q).2.1.length = (prepCnt (prepOf q)).length := by
  rw [clearRowWords_nums q h, List.length_ofFn]

/-- **The whole emitted row batch, in closed form**: the three parts are the `List.ofFn` of the
per-ordinal sign and halved numerator, and the single shared denominator. -/
theorem clearRowWords_spec (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    clearRowWords q =
      (List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepRowSign (prepOf q) (tally k.1)),
        (List.ofFn (fun k : Fin (prepCnt (prepOf q)).length => prepRowNum (prepOf q) (tally k.1)),
          prepDen (prepOf q))) := by
  refine Prod.ext ?_ ?_
  · exact clearRowWords_signs q h
  · refine Prod.ext ?_ ?_
    · exact clearRowWords_nums q h
    · exact clearRowWords_den q h

/-- **The emitted numerator word at ordinal `k` is the halved word**: exactly the numerator word
stripped of the pivot word's two-adic key.  This is the normalization property the raw batch was
missing. -/
theorem clearRowWords_num?_eq_halved (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0)
    (k : Fin (prepCnt (prepOf q)).length) :
    ((clearRowWords q).2.1)[k.1]? =
      some (tally ((batchRowNum q (tally k.1)).length
        / 2 ^ padicValNat 2 (batchPivot q).length)) := by
  rw [clearRowWords_nums q h]
  rw [List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn, prepRowNum_prepOf]
  exact congrArg some (halveTimes_fst_eq _ _)

/-! ## 5. Readback from the emitted lists (not from the record) -/

/-- Ordinal lookup in a `List.ofFn` at a `Nat` ordinal that is known to be in range. -/
theorem ofFn_getD {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (k : ℕ) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk),
    List.getElem_ofFn]
  rfl

/-- **Decoding one emitted coefficient from the actual output lists**: the sign at the given ordinal
of the emitted sign list, the numerator word at that same ordinal, and the **actual** emitted
denominator word.  Nothing here inspects the input record. -/
def decodeAt (b : ClearBatchOut) (k : ℕ) : FracEnc :=
  ((b.1.getD k false, b.2.1.getD k ([] : Tally)), b.2.2)

/-- The denominator of a decoded coefficient is the actual emitted denominator word. -/
theorem decodeAt_den (b : ClearBatchOut) (k : ℕ) : (decodeAt b k).2 = b.2.2 := rfl

/-- **The decoded row coefficient at ordinal `k` is the prepared element at that ordinal.** -/
theorem clearRowWords_decodeAt (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0)
    (k : ℕ) (hk : k < (prepCnt (prepOf q)).length) :
    decodeAt (clearRowWords q) k =
      ((prepRowSign (prepOf q) (tally k), prepRowNum (prepOf q) (tally k)),
        prepDen (prepOf q)) := by
  unfold decodeAt
  rw [clearRowWords_signs q h, clearRowWords_nums q h, clearRowWords_den q h,
    ofFn_getD (fun k : Fin (prepCnt (prepOf q)).length => prepRowSign (prepOf q) (tally k.1)) false k hk,
    ofFn_getD (fun k : Fin (prepCnt (prepOf q)).length => prepRowNum (prepOf q) (tally k.1)) [] k hk]

/-- **The decoded column coefficient at ordinal `k` is the prepared element.** -/
theorem clearColWords_decodeAt (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0)
    (k : ℕ) (hk : k < (prepCnt (prepOf q)).length) :
    decodeAt (clearColWords q) k =
      ((prepColSign (prepOf q) (tally k), prepColNum (prepOf q) (tally k)),
        prepDen (prepOf q)) := by
  unfold decodeAt
  rw [clearColWords_signs q h, clearColWords_nums q h, clearColWords_den q h,
    ofFn_getD (fun k : Fin (prepCnt (prepOf q)).length => prepColSign (prepOf q) (tally k.1)) false k hk,
    ofFn_getD (fun k : Fin (prepCnt (prepOf q)).length => prepColNum (prepOf q) (tally k.1)) [] k hk]

/-- **The emitted batch and the raw reassembly agree.**  Decoding the *normalized* lists at ordinal
`k` gives exactly `batchRowFrac q (tally k)` — the reassembly from the record.  So the normalized
emission carries the same fraction, word for word, and the decoding below can never be fooled by
the numerator/denominator normalization mismatch. -/
theorem clearRowWords_decodeAt_eq_batchRowFrac (q : ClearBatchInput)
    (h : (prepPiv (prepOf q)).length ≠ 0) (k : ℕ) (hk : k < (prepCnt (prepOf q)).length) :
    decodeAt (clearRowWords q) k = batchRowFrac q (tally k) := by
  rw [clearRowWords_decodeAt q h k hk]
  unfold batchRowFrac
  rw [zeroTally_eq_false (show (batchPivot q).length ≠ 0 from h), Bool.cond_false]
  refine Prod.ext ?_ ?_
  · refine Prod.ext ?_ ?_
    · exact (prepRowSign_prepOf q (tally k)).symm
    · exact (prepRowNum_prepOf q (tally k)).symm
  · rw [prepDen_prepOf]
    rw [show batchDen q = (clearWords (batchPivot q) (batchPivot q)).2 from rfl, clearWords_snd,
      clearWords_snd]

/-- **The emitted column batch and the raw reassembly agree.** -/
theorem clearColWords_decodeAt_eq_batchColFrac (q : ClearBatchInput)
    (h : (prepPiv (prepOf q)).length ≠ 0) (k : ℕ) (hk : k < (prepCnt (prepOf q)).length) :
    decodeAt (clearColWords q) k = batchColFrac q (tally k) := by
  rw [clearColWords_decodeAt q h k hk]
  unfold batchColFrac
  rw [zeroTally_eq_false (show (batchPivot q).length ≠ 0 from h), Bool.cond_false]
  refine Prod.ext ?_ ?_
  · refine Prod.ext ?_ ?_
    · exact (prepColSign_prepOf q (tally k)).symm
    · exact (prepColNum_prepOf q (tally k)).symm
  · rw [prepDen_prepOf]
    rw [show batchDen q = (clearWords (batchPivot q) (batchPivot q)).2 from rfl, clearWords_snd,
      clearWords_snd]

/-! ### Back at the reached matrix -/

/-- The prepared pivot word of the live record is the fused pivot read. -/
theorem prepPiv_prepOf_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) :
    prepPiv (prepOf (batchLive p u r t)) = fusedW (fusedInput p u r t i j) := by
  rw [show prepPiv (prepOf (batchLive p u r t)) = batchPivot (batchLive p u r t) from rfl]
  exact batchPivot_batchLive p u t i j

/-- **The emitted row batch, decoded at its own ordinal, is literally the clear-tape fraction.** -/
theorem clearRowWords_decodeAt_eq_clearRowFrac {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    decodeAt (clearRowWords (batchLive p u r t)) i.1 = clearRowFrac (fusedInput p u r t i j) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hcnt : i.1 < (prepCnt (prepOf (batchLive p u r t))).length := by
    rw [prepCnt_prepOf, batchCount_batchLive]
    exact i.2
  rw [clearRowWords_decodeAt_eq_batchRowFrac (batchLive p u r t) hpiv i.1 hcnt]
  exact batchRowFrac_batchLive p u t i j

/-- **The emitted column batch, decoded at its own ordinal, is literally the clear-tape fraction.** -/
theorem clearColWords_decodeAt_eq_clearColFrac {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    decodeAt (clearColWords (batchLive p u r t)) j.1 = clearColFrac (fusedInput p u r t i j) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hcnt : j.1 < (prepCnt (prepOf (batchLive p u r t))).length := by
    rw [prepCnt_prepOf, batchCount_batchLive]
    exact j.2
  rw [clearColWords_decodeAt_eq_batchColFrac (batchLive p u r t) hpiv j.1 hcnt]
  exact batchColFrac_batchLive p u t i j

/-- **The decoded row coefficient evaluates to the step's `cornerRatio`.** -/
theorem clearRowWords_decodeAt_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (decodeAt (clearRowWords (batchLive p u r t)) i.1) =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  rw [clearRowWords_decodeAt_eq_clearRowFrac p u t i j hnz]
  exact clearRowFrac_value p u t i j hnz

/-- **The decoded column coefficient evaluates to the step's `cornerColRatio`.** -/
theorem clearColWords_decodeAt_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (decodeAt (clearColWords (batchLive p u r t)) j.1) =
      cornerColRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) j := by
  rw [clearColWords_decodeAt_eq_clearColFrac p u t i j hnz]
  exact clearColFrac_value p u t i j hnz

/-- **The no-pivot branch, on tape**: an empty pivot word makes both normalized batches empty. -/
theorem clearWordPair_eq_empty_of_piv_zero (q : ClearBatchInput)
    (h : (prepPiv (prepOf q)).length = 0) :
    clearRowWords q = emptyBatch ∧ clearColWords q = emptyBatch :=
  ⟨clearRowWords_zero q h, clearColWords_zero q h⟩

/-- **Exactly `r` coefficients are emitted.** -/
theorem clearRowWords_nums_length_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (clearRowWords (batchLive p u r t)).2.1.length = r := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  rw [clearRowWords_nums_length _ hpiv, prepCnt_prepOf, batchCount_batchLive]


/-! ## 6. Chart words: sign bit, binary numerator and binary odd denominator

The chart consumer (`ChartUnits.chartFractionResidue`) wants a `ChartFraction` — a sign bit, a
binary numerator magnitude and a binary odd denominator — not unary words.  The unary→binary step is
the existing bounded conversion `Carry.easy_chart : Easy (fun s : Tally => born s.length)`, so the
chart words below cost linear time in the emitted words; no new arithmetic and no new certificate is
introduced. -/

/-- **The emitted row coefficient as a `ChartFraction`**: sign bit, `born` of the halved numerator
word's length, and `born` of the halved denominator word's length. -/
def prepRowChart (p : BatchPrep) (k : Tally) : ChartFraction :=
  (prepRowSign p k, born (prepRowNum p k).length, born (prepDen p).length)

/-- **The emitted column coefficient as a `ChartFraction`**. -/
def prepColChart (p : BatchPrep) (k : Tally) : ChartFraction :=
  (prepColSign p k, born (prepColNum p k).length, born (prepDen p).length)

/-- The unary→binary conversion used by the chart words is linear-time on tape. -/
@[fun_prop]
theorem bornLength_poly : Poly (fun s : Tally => born s.length) := easy_chart.poly

/-- The shared halved denominator of a prepared live record is odd. -/
theorem prepDen_odd (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    Odd ((prepDen (prepOf q)).length) := by
  rw [prepDen_prepOf]
  exact clearWords_snd_odd (batchPivot q) (batchPivot q) h

@[fun_prop]
theorem prepRowChart_poly : Poly (fun i : BatchPrep × Tally => prepRowChart i.1 i.2) := by
  have hnm : Poly (fun i : BatchPrep × Tally => born (prepRowNum i.1 i.2).length) :=
    prepRowNum_poly.compose bornLength_poly
  have hdn : Poly (fun p : BatchPrep => born (prepDen p).length) :=
    prepDen_poly.compose bornLength_poly
  have hd : Poly (fun i : BatchPrep × Tally => born (prepDen i.1).length) :=
    Easy.fst.poly.compose hdn
  exact Poly.pair prepRowSign_poly (Poly.pair hnm hd)

@[fun_prop]
theorem prepColChart_poly : Poly (fun i : BatchPrep × Tally => prepColChart i.1 i.2) := by
  have hnm : Poly (fun i : BatchPrep × Tally => born (prepColNum i.1 i.2).length) :=
    prepColNum_poly.compose bornLength_poly
  have hdn : Poly (fun p : BatchPrep => born (prepDen p).length) :=
    prepDen_poly.compose bornLength_poly
  have hd : Poly (fun i : BatchPrep × Tally => born (prepDen i.1).length) :=
    Easy.fst.poly.compose hdn
  exact Poly.pair prepColSign_poly (Poly.pair hnm hd)

/-- The sign bit of the emitted chart word is the emitted sign. -/
theorem prepRowChart_sign (p : BatchPrep) (k : Tally) :
    (prepRowChart p k).1 = prepRowSign p k := rfl

/-- The binary numerator magnitude of the emitted chart word encodes the halved numerator. -/
theorem prepRowChart_num_value (p : BatchPrep) (k : Tally) :
    value (prepRowChart p k).2.1 = (prepRowNum p k).length := birthValue _

/-- The binary denominator of the emitted chart word encodes the shared halved denominator. -/
theorem prepRowChart_den_value (p : BatchPrep) (k : Tally) :
    value (prepRowChart p k).2.2 = (prepDen p).length := birthValue _

/-- The binary denominator magnitude is odd — the chart consumer's hypothesis. -/
theorem prepRowChart_den_odd (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) (k : Tally) :
    value (prepRowChart (prepOf q) k).2.2 % 2 = 1 := by
  rw [prepRowChart_den_value]
  exact Nat.odd_iff.1 (prepDen_odd q h)

theorem prepColChart_num_value (p : BatchPrep) (k : Tally) :
    value (prepColChart p k).2.1 = (prepColNum p k).length := birthValue _

theorem prepColChart_den_value (p : BatchPrep) (k : Tally) :
    value (prepColChart p k).2.2 = (prepDen p).length := birthValue _

theorem prepColChart_den_odd (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) (k : Tally) :
    value (prepColChart (prepOf q) k).2.2 % 2 = 1 := by
  rw [prepColChart_den_value]
  exact Nat.odd_iff.1 (prepDen_odd q h)

/-- **Exactness of the emitted chart residue (row side).**  For any slot width `w`, the residue
`c = chartFractionResidue (w, prepRowChart p k)` has width `w.length`, and the emitted numerator and
denominator magnitudes satisfy the chart identity modulo `2 ^ w.length`: for a positive sign the
denominator times the residue is the numerator modulo the slot, and for a negative sign the
denominator times the residue plus the numerator vanishes modulo the slot.  The magnitudes are the
**emitted word lengths** — the halved numerator and the shared halved denominator — not a
recomputation. -/
theorem prepRowChart_residue_spec (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0)
    (k w : Tally) :
    let c := chartFractionResidue (w, prepRowChart (prepOf q) k)
    let M := 2 ^ w.length
    c.length = w.length ∧
      (if prepRowSign (prepOf q) k then
          ((prepDen (prepOf q)).length * value c + (prepRowNum (prepOf q) k).length) % M = 0
        else (prepDen (prepOf q)).length * value c % M =
          (prepRowNum (prepOf q) k).length % M) := by
  have hodd := prepRowChart_den_odd q h k
  have h := chartFractionResidue_spec w (prepRowSign (prepOf q) k)
    (born (prepRowNum (prepOf q) k).length) (born (prepDen (prepOf q)).length) hodd
  simpa only [prepRowChart, birthValue] using h

/-- **Exactness of the emitted chart residue (column side).** -/
theorem prepColChart_residue_spec (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0)
    (k w : Tally) :
    let c := chartFractionResidue (w, prepColChart (prepOf q) k)
    let M := 2 ^ w.length
    c.length = w.length ∧
      (if prepColSign (prepOf q) k then
          ((prepDen (prepOf q)).length * value c + (prepColNum (prepOf q) k).length) % M = 0
        else (prepDen (prepOf q)).length * value c % M =
          (prepColNum (prepOf q) k).length % M) := by
  have hodd := prepColChart_den_odd q h k
  have h := chartFractionResidue_spec w (prepColSign (prepOf q) k)
    (born (prepColNum (prepOf q) k).length) (born (prepDen (prepOf q)).length) hodd
  simpa only [prepColChart, birthValue] using h

/-- **The live record's chart denominator is odd** — at the reached matrix, whenever a pivot exists. -/
theorem clearRowWords_chart_den_odd {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (k : Tally) :
    value (prepRowChart (prepOf (batchLive p u r t)) k).2.2 % 2 = 1 := by
  refine prepRowChart_den_odd _ ?_ k
  rw [batchPivot_batchLive p u t i j]
  exact fusedW_ne_zero p u t hnz i j


/-! ## 7. Chart words of the *emitted batch*: binary magnitudes and residue exactness

Section 6 produced chart words from the prepared record.  This section produces them from the
**emitted batch** instead: `chartOfBatch` maps the bounded unary→binary conversion
`born (·.length)` over the actually emitted halved numerator words and over the single shared
halved denominator word, keeping the emitted sign list untouched.  `chartRead` then decodes such a
chart batch at an ordinal, and `clearBatch_chart_residue_spec` states the chart exactness
(`ChartUnits.chartFractionResidue_spec`) for the fraction that `decodeAt` reads out of the emitted
batch — so the residue identity is about the emitted words, not a recomputation. -/

/-- A chart batch: sign list, binary magnitude list, and one shared binary odd denominator. -/
abbrev ChartBatch := List Bool × List (List Bool) × List Bool

/-- **Chart words of an emitted batch.**  The sign list is reused, each emitted halved numerator word
becomes its binary magnitude `born (·.length)`, and the shared emitted denominator becomes its binary
magnitude (odd, because the emitted denominator length is odd). -/
def chartOfBatch (b : ClearBatchOut) : ChartBatch :=
  (b.1, b.2.1.map (fun t => born t.length), born b.2.2.length)

/-- Mapping the bounded unary→binary conversion over a whole word list is a tape task. -/
theorem bornMap_poly : Poly (fun l : List Tally => l.map (fun t => born t.length)) :=
  (easy_chart.mapping).poly

theorem chartOfBatch_poly : Poly chartOfBatch := by
  have hsigns : Poly (fun b : ClearBatchOut => b.1) := Easy.fst.poly
  have hnums0 : Poly (fun b : ClearBatchOut => b.2.1) := Easy.snd.poly.fstCompose
  have hnums : Poly (fun b : ClearBatchOut => b.2.1.map (fun t => born t.length)) :=
    hnums0.compose bornMap_poly
  have hden0 : Poly (fun b : ClearBatchOut => b.2.2) := Easy.snd.poly.sndCompose
  have hden : Poly (fun b : ClearBatchOut => born b.2.2.length) := hden0.compose bornLength_poly
  unfold chartOfBatch
  exact Poly.pair hsigns (Poly.pair hnums hden)

theorem chartRowWords_poly : Poly (fun q : ClearBatchInput => chartOfBatch (clearRowWords q)) :=
  clearRowWords_poly.compose chartOfBatch_poly

theorem chartColWords_poly : Poly (fun q : ClearBatchInput => chartOfBatch (clearColWords q)) :=
  clearColWords_poly.compose chartOfBatch_poly

/-- The chart numerator at an ordinal is `born` of the **actually emitted** numerator word. -/
theorem chartOfBatch_num_getD (b : ClearBatchOut) (k : ℕ) :
    (chartOfBatch b).2.1.getD k ([] : List Bool) = born ((b.2.1.getD k ([] : Tally)).length) := by
  have h := List.getD_map (l := b.2.1) (f := fun t : Tally => born t.length)
    (d := ([] : Tally)) (n := k)
  simpa [chartOfBatch] using h

/-- The map form of `chartOfBatch_num_getD`, stated on the bare mapped list. -/
theorem mapBorn_getD (b : ClearBatchOut) (k : ℕ) :
    (b.2.1.map (fun t : Tally => born t.length)).getD k ([] : List Bool) =
      born ((b.2.1.getD k ([] : Tally)).length) := by
  have h := List.getD_map (l := b.2.1) (f := fun t : Tally => born t.length)
    (d := ([] : Tally)) (n := k)
  simpa using h

/-- The binary magnitude of the emitted numerator word is that word's length. -/
theorem chartOfBatch_num_value (b : ClearBatchOut) (k : ℕ) :
    value ((chartOfBatch b).2.1.getD k ([] : List Bool)) = (b.2.1.getD k ([] : Tally)).length := by
  rw [chartOfBatch_num_getD, birthValue]

/-- The binary magnitude of the shared emitted denominator is that word's length. -/
theorem chartOfBatch_den_value (b : ClearBatchOut) :
    value (chartOfBatch b).2.2 = b.2.2.length := birthValue _

/-- **Chart words are emitted off the batch**: at ordinal `k` the emitted batch and its chart words
agree on the numerator magnitude, by construction of `chartOfBatch`. -/
theorem chartOfBatch_chartRead (b : ClearBatchOut) (k : ℕ) :
    value ((chartOfBatch b).2.1.getD k ([] : List Bool)) = (decodeAt b k).1.2.length :=
  chartOfBatch_num_value b k

/-- **One chart coefficient read from the emitted chart batch.** -/
def chartRead (c : ChartBatch) (k : ℕ) : ChartFraction :=
  (c.1.getD k false, c.2.1.getD k ([] : List Bool), c.2.2)

theorem chartRead_fst (c : ChartBatch) (k : ℕ) : (chartRead c k).1 = c.1.getD k false := rfl

theorem chartRead_den (c : ChartBatch) (k : ℕ) : (chartRead c k).2.2 = c.2.2 := rfl

/-- The chart denominator read at any ordinal is odd — the hypothesis `chartFractionResidue_spec`
needs, discharged from the emitted denominator word. -/
theorem chartRead_den_odd (b : ClearBatchOut) (hodd : Odd b.2.2.length) (k : ℕ) :
    value (chartRead (chartOfBatch b) k).2.2 % 2 = 1 := by
  rw [chartRead_den, chartOfBatch_den_value]
  exact Nat.odd_iff.1 hodd

/-- **Chart residue exactness of an emitted batch, at an emitted ordinal.**  Let
`c = chartFractionResidue (w, chartRead (chartOfBatch b) k)`.  Then `c` has width `w.length`, and the
sign, numerator magnitude and denominator magnitude read out of the **emitted** batch satisfy the
chart identity modulo `2 ^ w.length`. -/
theorem clearBatch_chart_residue_spec (b : ClearBatchOut) (hodd : Odd b.2.2.length) (k : ℕ)
    (w : Tally) :
    let c := chartFractionResidue (w, chartRead (chartOfBatch b) k)
    let M := 2 ^ w.length
    c.length = w.length ∧
      (if (decodeAt b k).1.1 then
          ((decodeAt b k).2.length * value c + (decodeAt b k).1.2.length) % M = 0
        else (decodeAt b k).2.length * value c % M = (decodeAt b k).1.2.length % M) := by
  have hodd' : value (born b.2.2.length) % 2 = 1 := by
    rw [birthValue]; exact Nat.odd_iff.1 hodd
  have h := chartFractionResidue_spec w (b.1.getD k false)
    (born ((b.2.1.getD k ([] : Tally)).length)) (born b.2.2.length) hodd'
  have hchart : chartRead (chartOfBatch b) k =
      (b.1.getD k false, born ((b.2.1.getD k ([] : Tally)).length), born b.2.2.length) := by
    simp only [chartRead, chartOfBatch, mapBorn_getD]
  rw [hchart]
  simp only [birthValue] at h
  exact h

/-- The emitted row batch's shared denominator word is odd, whenever the pivot word is nonempty. -/
theorem clearRowWords_den_odd (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    Odd ((clearRowWords q).2.2).length := by
  rw [clearRowWords_den q h]
  exact prepDen_odd q (by simpa [prepPiv, prepOf] using h)

/-- The emitted column batch's shared denominator word is odd. -/
theorem clearColWords_den_odd (q : ClearBatchInput) (h : (prepPiv (prepOf q)).length ≠ 0) :
    Odd ((clearColWords q).2.2).length := by
  rw [clearColWords_den q h]
  exact prepDen_odd q (by simpa [prepPiv, prepOf] using h)

/-- **Chart words of the emitted row batch, tied to the emitted numerator at the same ordinal.** -/
theorem clearRowWords_chartRead_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (k : ℕ) :
    value ((chartOfBatch (clearRowWords (batchLive p u r t))).2.1.getD k ([] : List Bool)) =
      (decodeAt (clearRowWords (batchLive p u r t)) k).1.2.length :=
  chartOfBatch_num_value _ k

/-- **Chart residue exactness for the emitted row clear batch**, at a reached-matrix pivot. -/
theorem clearRowWords_chart_residue_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (k : ℕ) (w : Tally) :
    Odd ((clearRowWords (batchLive p u r t)).2.2).length ∧
      (let b := clearRowWords (batchLive p u r t)
       let c := chartFractionResidue (w, chartRead (chartOfBatch b) k)
       let M := 2 ^ w.length
       c.length = w.length ∧
         (if (decodeAt b k).1.1 then
             ((decodeAt b k).2.length * value c + (decodeAt b k).1.2.length) % M = 0
           else (decodeAt b k).2.length * value c % M = (decodeAt b k).1.2.length % M)) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hodd := clearRowWords_den_odd (batchLive p u r t) hpiv
  exact ⟨hodd, clearBatch_chart_residue_spec _ hodd k w⟩

/-- **Chart residue exactness for the emitted column clear batch.** -/
theorem clearColWords_chart_residue_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (k : ℕ) (w : Tally) :
    Odd ((clearColWords (batchLive p u r t)).2.2).length ∧
      (let b := clearColWords (batchLive p u r t)
       let c := chartFractionResidue (w, chartRead (chartOfBatch b) k)
       let M := 2 ^ w.length
       c.length = w.length ∧
         (if (decodeAt b k).1.1 then
             ((decodeAt b k).2.length * value c + (decodeAt b k).1.2.length) % M = 0
           else (decodeAt b k).2.length * value c % M = (decodeAt b k).1.2.length % M)) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hodd := clearColWords_den_odd (batchLive p u r t) hpiv
  exact ⟨hodd, clearBatch_chart_residue_spec _ hodd k w⟩


/-! ## 8. Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepDen_prepOf
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepCnt_prepOf
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepOf_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepDen_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowNum_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepColNum_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFoldAux_signs
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFoldAux_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFoldAux_idx
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFold_fst
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFold_snd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFold_bound
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFoldRaw_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepFold_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearWordPair_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearWordPair_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_signs
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_den
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_den
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_num?_eq_halved
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.ofFn_getD
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.decodeAt_den
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_decodeAt
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_decodeAt
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_decodeAt_eq_batchRowFrac
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_decodeAt_eq_batchColFrac
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_decodeAt_eq_clearRowFrac
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_decodeAt_eq_clearColFrac
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_decodeAt_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_decodeAt_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearWordPair_eq_empty_of_piv_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_nums_length_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.bornLength_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepDen_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowChart_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepColChart_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowChart_num_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowChart_den_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowChart_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepColChart_den_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepColChart_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepRowChart_residue_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.prepColChart_residue_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_chart_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.bornMap_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartOfBatch_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartRowWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartColWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartOfBatch_num_getD
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.mapBorn_getD
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartOfBatch_num_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartOfBatch_den_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartOfBatch_chartRead
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.chartRead_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearBatch_chart_residue_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_den_odd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_chartRead_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearRowWords_chart_residue_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearWords.clearColWords_chart_residue_spec

end InterchangeNativeMaskLiveClearWords
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
