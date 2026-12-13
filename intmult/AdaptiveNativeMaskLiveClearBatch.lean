/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveClearTape

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveClearBatch

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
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
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry OddFraction RowAdd HasOddDenominator)

/-! ## 1. The batch record, the single pivot read, and the per-index element

The previous module emitted **one** clear coefficient, addressed at a supplied `Fin r × Fin r`
position.  Here the address is not supplied at all: the record is the scan-visible part of the
live input (label count, time count, mask word), the pivot is read **once** from the mask scan,
and the `r = labelCount - 1` indices are *generated on tape* from the label tally by a fold that
appends one unit per step (so its index word is `tally k` at step `k`).

Nothing below mentions a supplied index, a supplied pivot, or the reference reader
`liveColumns`/`liveSelect`; the pivot comes from `globalScan` (the tape scan of
`AdaptiveNativeMaskLiveGlobal`), and every element read is a `liveEntryTally` at coordinates that
are words on tape. -/

/-- The batch record: the part of the live input the scan and the entry reads actually see. -/
abbrev ClearBatchInput := GlobalInput

/-- The tape scan of a batch record (the same `globalScan` the fused read uses). -/
def batchScan (q : ClearBatchInput) : GInc := globalScan q

/-- **The pivot row**, read once from the mask scan. -/
def batchPivotRow (q : ClearBatchInput) : Tally := (batchScan q).2.1

/-- **The pivot column**, read once from the mask scan. -/
def batchPivotCol (q : ClearBatchInput) : Tally := (batchScan q).2.2.1

/-- The record with an (ignored) addressed position: every batch entry read goes through
`fusedEntry`, which only sees the label/time counts and the mask word. -/
def batchRec (q : ClearBatchInput) : LiveEntryInput := ((q.1, (tally 0, tally 0)), q.2)

/-- **The pivot value word** (the shared clear denominator before halving), read once. -/
def batchPivot (q : ClearBatchInput) : Tally :=
  fusedEntry (batchRec q) (batchPivotRow q) (batchPivotCol q)

/-- The row the signed swap reads at index word `k`: the corner row if `k` is the pivot row. -/
def batchRowT (q : ClearBatchInput) (k : Tally) : Tally :=
  bif sameTally (batchPivotRow q) k then cornerTally q.1.1 else k

/-- The column the signed swap reads at index word `k`. -/
def batchColT (q : ClearBatchInput) (k : Tally) : Tally :=
  bif sameTally (batchPivotCol q) k then cornerTally q.1.1 else k

/-- The row-clear numerator at index word `k`: the pivot-column read at row `k`. -/
def batchRowNum (q : ClearBatchInput) (k : Tally) : Tally :=
  fusedEntry (batchRec q) (batchRowT q k) (batchPivotCol q)

/-- The column-clear numerator at index word `k`: the pivot-row read at column `k`. -/
def batchColNum (q : ClearBatchInput) (k : Tally) : Tally :=
  fusedEntry (batchRec q) (batchPivotRow q) (batchColT q k)

/-- The row-clear sign at index word `k` (the reach sign, negated). -/
def batchRowSign (q : ClearBatchInput) (k : Tally) : Bool := !sameTally (batchPivotRow q) k

/-- The column-clear sign at index word `k`. -/
def batchColSign (q : ClearBatchInput) (k : Tally) : Bool := !sameTally (batchPivotCol q) k

/-- The shared halved clear denominator word, computed once. -/
def batchDen (q : ClearBatchInput) : Tally := (clearWords (batchPivot q) (batchPivot q)).2

/-- **The number of emitted coefficients, generated from the label tally**: one unit fewer than
the label count, i.e. the block size `r`. -/
def batchCount (q : ClearBatchInput) : Tally := subTally (q.1.1, tally 1)

/-- The row-clear element at index word `k`: its sign and its (unhalved) numerator word. -/
def batchRowElem (q : ClearBatchInput) (k : Tally) : Bool × Tally := (batchRowSign q k, batchRowNum q k)

/-- The column-clear element at index word `k`. -/
def batchColElem (q : ClearBatchInput) (k : Tally) : Bool × Tally := (batchColSign q k, batchColNum q k)

theorem batchCount_length (q : ClearBatchInput) : (batchCount q).length = q.1.1.length - 1 :=
  subTally_length _ _

@[fun_prop]
theorem batchScan_poly : Poly batchScan := globalScan_poly

@[fun_prop]
theorem batchPivotRow_poly : Poly batchPivotRow := by
  unfold batchPivotRow
  fun_prop

@[fun_prop]
theorem batchPivotCol_poly : Poly batchPivotCol := by
  unfold batchPivotCol
  fun_prop

@[fun_prop]
theorem batchRec_poly : Poly batchRec := by
  unfold batchRec
  fun_prop

@[fun_prop]
theorem batchPivot_poly : Poly batchPivot := by
  unfold batchPivot
  have h : Poly (fun q : ClearBatchInput =>
      (batchRec q, (batchPivotRow q, batchPivotCol q))) := by fun_prop
  exact h.compose fusedEntry_poly

@[fun_prop]
theorem batchRowT_poly : Poly (fun i : ClearBatchInput × Tally => batchRowT i.1 i.2) := by
  unfold batchRowT
  fun_prop

@[fun_prop]
theorem batchColT_poly : Poly (fun i : ClearBatchInput × Tally => batchColT i.1 i.2) := by
  unfold batchColT
  fun_prop

@[fun_prop]
theorem batchRowNum_poly : Poly (fun i : ClearBatchInput × Tally => batchRowNum i.1 i.2) := by
  unfold batchRowNum
  have h : Poly (fun i : ClearBatchInput × Tally =>
      (batchRec i.1, (batchRowT i.1 i.2, batchPivotCol i.1))) := by fun_prop
  exact h.compose fusedEntry_poly

@[fun_prop]
theorem batchColNum_poly : Poly (fun i : ClearBatchInput × Tally => batchColNum i.1 i.2) := by
  unfold batchColNum
  have h : Poly (fun i : ClearBatchInput × Tally =>
      (batchRec i.1, (batchPivotRow i.1, batchColT i.1 i.2))) := by fun_prop
  exact h.compose fusedEntry_poly

@[fun_prop]
theorem batchRowSign_poly : Poly (fun i : ClearBatchInput × Tally => batchRowSign i.1 i.2) := by
  unfold batchRowSign
  fun_prop

@[fun_prop]
theorem batchColSign_poly : Poly (fun i : ClearBatchInput × Tally => batchColSign i.1 i.2) := by
  unfold batchColSign
  fun_prop

@[fun_prop]
theorem batchRowElem_poly : Poly (fun i : ClearBatchInput × Tally => batchRowElem i.1 i.2) := by
  unfold batchRowElem
  fun_prop

@[fun_prop]
theorem batchColElem_poly : Poly (fun i : ClearBatchInput × Tally => batchColElem i.1 i.2) := by
  unfold batchColElem
  fun_prop

@[fun_prop]
theorem batchDen_poly : Poly batchDen := by
  unfold batchDen
  fun_prop

@[fun_prop]
theorem batchCount_poly : Poly batchCount := by
  unfold batchCount
  fun_prop

/-! ## 2. The generated-index fold, and its decoded order -/

/-- Fold accumulator of the batch: the signs and the numerator words accumulated in reverse
(cons) order, and the on-tape index word, advanced by one appended unit per step. -/
abbrev BatchAcc := (List Bool × List Tally) × Tally

/-- **One step of the batch fold**: cons the element at the current on-tape index, advance the
index by one unit.  The record rides along in the state, so the step is a function of one input
and the batch is a plain `List.foldl`. -/
def batchStep (f : ClearBatchInput × Tally → Bool × Tally)
    (s : BatchAcc × ClearBatchInput) (_u : Unit := ()) : BatchAcc × ClearBatchInput :=
  let e := f (s.2, s.1.2)
  (((e.1 :: s.1.1.1, e.2 :: s.1.1.2), s.1.2 ++ [()]), s.2)

/-- The raw fold over the generated counter: no guard, no pivot check. -/
def batchFoldRaw (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput) :
    BatchAcc × ClearBatchInput :=
  (batchCount q).foldl (fun s u => batchStep f s u) ((([], []), []), q)

/-- **The emitted lists in index order.** -/
def batchFold (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput) :
    List Bool × List Tally :=
  ((batchFoldRaw f q).1.1.1.reverse, (batchFoldRaw f q).1.1.2.reverse)

/-- **The decoded order of the fold.**  Folding over a unary counter `l` from index word `idx`
produces, in cons order, the elements at the on-tape indices `idx, idx+1, …`, and leaves the index
word at `idx` advanced by `l.length` units — the indices are *generated on tape*, never supplied. -/
@[simp] theorem tally_zero : tally 0 = [] := rfl

/-- **The decoded order of the fold** (signs).  Folding over a unary counter `l` from index word
`idx` conses the elements at the on-tape indices `idx, idx+1, …` in order — the indices are
*generated on tape*, never supplied. -/
theorem batchFoldAux_signs (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => batchStep f s u) (((accs, accn), idx), q)).1.1.1 =
      (List.ofFn (fun k : Fin l.length => (f (q, idx ++ tally k.1)).1)).reverse ++ accs := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : batchStep f (((accs, accn), idx), q) u =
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
theorem batchFoldAux_nums (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => batchStep f s u) (((accs, accn), idx), q)).1.1.2 =
      (List.ofFn (fun k : Fin l.length => (f (q, idx ++ tally k.1)).2)).reverse ++ accn := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : batchStep f (((accs, accn), idx), q) u =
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
theorem batchFoldAux_idx (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput)
    (l : Tally) (accs : List Bool) (accn : List Tally) (idx : Tally) :
    (l.foldl (fun s u => batchStep f s u) (((accs, accn), idx), q)).1.2 =
      idx ++ tally l.length := by
  induction l generalizing accs accn idx with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons]
    have hstep : batchStep f (((accs, accn), idx), q) u =
        ((((f (q, idx)).1 :: accs, (f (q, idx)).2 :: accn), idx ++ [()]), q) := rfl
    rw [hstep, ih, List.length_cons, tally_succ, List.append_assoc,
      List.singleton_append]

/-- **The signs come out in index order.** -/
theorem batchFold_fst (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput) :
    (batchFold f q).1 =
      List.ofFn (fun k : Fin (batchCount q).length => (f (q, tally k.1)).1) := by
  unfold batchFold batchFoldRaw
  rw [batchFoldAux_signs f q (batchCount q) [] [] []]
  simp

/-- **The numerator words come out in index order.** -/
theorem batchFold_snd (f : ClearBatchInput × Tally → Bool × Tally) (q : ClearBatchInput) :
    (batchFold f q).2 =
      List.ofFn (fun k : Fin (batchCount q).length => (f (q, tally k.1)).2) := by
  unfold batchFold batchFoldRaw
  rw [batchFoldAux_nums f q (batchCount q) [] [] []]
  simp

@[fun_prop]
theorem batchStep_poly {f : ClearBatchInput × Tally → Bool × Tally} (hf : Poly f) :
    Poly (fun i : (BatchAcc × ClearBatchInput) × Unit => batchStep f i.1 i.2) := by
  unfold batchStep
  fun_prop

/-! ## 3. Polynomial time and space for the ordered emission -/

/-- Appending one unit to the index word costs exactly two size units. -/
theorem size_unit_append (l : Tally) : size (l ++ [()]) = size l + 2 := by
  have h := size_append_right l ([()] : Tally)
  have h2 : size ([()] : Tally) = 3 := by rw [size_tally]; rfl
  omega

/-- **One emission step** grows the accumulator by the emitted element plus the index advance. -/
theorem batchStep_size (f : ClearBatchInput × Tally → Bool × Tally)
    (s : BatchAcc × ClearBatchInput) :
    size (batchStep f s) ≤ size s + 2 * size (f (s.2, s.1.2)) + 2 := by
  have h1 : size (s.1.2 ++ [()]) = size s.1.2 + 2 := size_unit_append _
  have h2 : size (f (s.2, s.1.2))
      = size (f (s.2, s.1.2)).1 + size (f (s.2, s.1.2)).2 + 1 := size_prod _
  simp only [batchStep, size_prod, size_cons, h1]
  omega

/-- The per-step charge of the emission: one element at the current (generated) index value. -/
def batchCharge (D k : ℕ) (q : ClearBatchInput) (t : ℕ) : ℕ :=
  D * (size q + 2 * t + 8) ^ k + 2 * t + 20

/-- The charge is monotone in the generated index length. -/
theorem batchCharge_mono {D k : ℕ} {q : ClearBatchInput} {t t' : ℕ} (h : t ≤ t') :
    batchCharge D k q t ≤ batchCharge D k q t' := by
  unfold batchCharge
  have h1 : size q + 2 * t + 8 ≤ size q + 2 * t' + 8 := by omega
  have hp := Nat.pow_le_pow_left h1 k
  have := Nat.mul_le_mul_left D hp
  omega

/-- The charge of one step, in terms of the generated index length. -/
theorem batchStep_size_of {C k : ℕ} {f : ClearBatchInput × Tally → Bool × Tally}
    (hC : ∀ x : ClearBatchInput × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (q : ClearBatchInput) (s : BatchAcc × ClearBatchInput) (hm : s.2 = q) :
    size (batchStep f s) ≤ size s + batchCharge (2 * C + 2) k q (s.1.2.length + 1) := by
  have hr : size (f (s.2, s.1.2)) ≤ C * (size q + 2 * s.1.2.length + 3) ^ k := by
    have h := hC (s.2, s.1.2)
    have hsp : size (s.2, s.1.2) = size q + (2 * s.1.2.length + 1) + 1 := by
      rw [size_prod, hm, size_tally]
    rw [hsp] at h
    calc size (f (s.2, s.1.2)) ≤ C * (size q + (2 * s.1.2.length + 1) + 1 + 1) ^ k := h
      _ = C * (size q + 2 * s.1.2.length + 3) ^ k := by ring_nf
  have hb := batchStep_size f s
  unfold batchCharge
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
theorem batchFold_size {C k : ℕ} {f : ClearBatchInput × Tally → Bool × Tally}
    (hC : ∀ x : ClearBatchInput × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (q : ClearBatchInput) (lab : Tally) (s : BatchAcc × ClearBatchInput) (hm : s.2 = q) :
    size (lab.foldl (fun x _ => batchStep f x) s) ≤
      size s + lab.length * batchCharge (2 * C + 2) k q (s.1.2.length + lab.length) := by
  induction lab generalizing s with
  | nil => simp [batchCharge]
  | cons u lab ih =>
    rw [List.foldl_cons, List.length_cons]
    have hm' : (batchStep f s).2 = q := by
      show s.2 = q
      exact hm
    have hidx : (batchStep f s).1.2.length = s.1.2.length + 1 := by
      simp only [batchStep, List.length_append, List.length_singleton]
    have hIH := ih (batchStep f s) hm'
    rw [hidx] at hIH
    have harg : s.1.2.length + 1 + lab.length = s.1.2.length + (lab.length + 1) := by omega
    rw [harg] at hIH
    have hstep : size (batchStep f s) ≤ size s + batchCharge (2 * C + 2) k q
        (s.1.2.length + (lab.length + 1)) := by
      have h := batchStep_size_of hC q s hm
      have hmono := batchCharge_mono (D := 2 * C + 2) (k := k) (q := q)
        (t := s.1.2.length + 1) (t' := s.1.2.length + 1 + lab.length) (by omega)
      rw [harg] at hmono
      omega
    have e : (lab.length + 1) * batchCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1))
        = batchCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1))
          + lab.length * batchCharge (2 * C + 2) k q (s.1.2.length + (lab.length + 1)) := by
      ring
    rw [e]
    omega

/-- **The emission's growth is polynomial**: over any suffix of the counter the accumulated state
stays inside `(41 + 5ᵏ·(2C+2))·(size u + 1)^(k+2)`, the shape `Poly.fold_left` asks for. -/
theorem batchFold_bound {C k : ℕ} {f : ClearBatchInput × Tally → Bool × Tally}
    (hC : ∀ x : ClearBatchInput × Tally, size (f x) ≤ C * (size x + 1) ^ k)
    (u : List Unit × (BatchAcc × ClearBatchInput)) (lab : List Unit) (h : lab <+: u.1) :
    size (lab.foldl (fun x _ => batchStep f x) u.2)
      ≤ (41 + (2 * C + 2) * 5 ^ k) * (size u + 1) ^ (k + 2) := by
  obtain ⟨p, hp⟩ := h
  have hmain := batchFold_size hC u.2.2 lab u.2 rfl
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
  have hcharge : batchCharge (2 * C + 2) k u.2.2 (u.2.1.2.length + lab.length)
      ≤ (2 * C + 2) * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 20 := by
    unfold batchCharge
    have h1 : (2 * C + 2) * (size u.2.2 + 2 * (u.2.1.2.length + lab.length) + 8) ^ k
        ≤ (2 * C + 2) * (5 ^ k * (size u + 1) ^ k) := Nat.mul_le_mul_left _ hpow
    have h2 : 2 * (u.2.1.2.length + lab.length) ≤ 2 * size u := by
      simp only [hsz, hsz2, hsz3] at *
      omega
    omega
  have hlen : lab.length ≤ size u := by
    simp only [hsz] at *
    omega
  have hmul : lab.length * batchCharge (2 * C + 2) k u.2.2 (u.2.1.2.length + lab.length)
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
  have hstep1 : size u.2 + lab.length * batchCharge (2 * C + 2) k u.2.2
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
theorem batchFoldRaw_poly {f : ClearBatchInput × Tally → Bool × Tally} (hf : Poly f) :
    Poly (batchFoldRaw f) := by
  obtain ⟨k, C, hC⟩ := hf.length
  have hfold := Poly.fold_left
    (f := fun x : (BatchAcc × ClearBatchInput) × Unit => batchStep f x.1 x.2)
    (batchStep_poly hf) (41 + (2 * C + 2) * 5 ^ k) (k + 2) (batchFold_bound hC)
  have hin : Poly (fun q : ClearBatchInput =>
      ((batchCount q), (((([], []), []), q) : BatchAcc × ClearBatchInput))) := by fun_prop
  exact hin.compose hfold

@[fun_prop]
theorem batchFold_poly {f : ClearBatchInput × Tally → Bool × Tally} (hf : Poly f) :
    Poly (batchFold f) := by
  have h := batchFoldRaw_poly hf
  have hs : Poly (fun q : ClearBatchInput =>
      (batchFoldRaw f q : BatchAcc × ClearBatchInput).1.1.1.reverse) :=
    h.fstCompose.fstCompose.fstCompose.rev
  have hn : Poly (fun q : ClearBatchInput =>
      (batchFoldRaw f q : BatchAcc × ClearBatchInput).1.1.2.reverse) :=
    h.fstCompose.fstCompose.sndCompose.rev
  exact hs.pair hn

/-! ## 4. The two ordered clear batches, and their bounded task

The batch is the tape's own output: `r = labelCount - 1` coefficients, generated in index order
from the label tally, sharing one halved denominator word that is computed once.  With no pivot
the pivot word is empty and the batch is **empty** — no zero coefficient is emitted. -/

/-- The emitted batch of one side. -/
abbrev ClearBatchOut := List Bool × List Tally × Tally

/-- The empty batch (no pivot). -/
def emptyBatch : ClearBatchOut :=
  (([] : List Bool), (([] : List Tally), ([] : Tally)))

theorem zeroTally_eq_false {v : Tally} (h : v.length ≠ 0) : zeroTally v = false := by
  unfold zeroTally
  simp [h]

theorem zeroTally_eq_true {v : Tally} (h : v.length = 0) : zeroTally v = true := by
  unfold zeroTally
  simp [h]

/-- **The row-clear batch off the tape**: signs in index order, unhalved numerator words in index
order, and the shared halved denominator word. -/
def clearRowBatch (q : ClearBatchInput) : ClearBatchOut :=
  bif zeroTally (batchPivot q) then emptyBatch
  else
    let s := batchFold (fun i => batchRowElem i.1 i.2) q
    (s.1, (s.2, batchDen q))

/-- **The column-clear batch off the tape**. -/
def clearColBatch (q : ClearBatchInput) : ClearBatchOut :=
  bif zeroTally (batchPivot q) then emptyBatch
  else
    let s := batchFold (fun i => batchColElem i.1 i.2) q
    (s.1, (s.2, batchDen q))

@[fun_prop]
theorem clearRowBatch_poly : Poly clearRowBatch := by
  unfold clearRowBatch
  fun_prop

@[fun_prop]
theorem clearColBatch_poly : Poly clearColBatch := by
  unfold clearColBatch
  fun_prop

/-- **The emitted pair of ordered clear batches.** -/
def clearBatchPair (q : ClearBatchInput) : ClearBatchOut × ClearBatchOut :=
  (clearRowBatch q, clearColBatch q)

@[fun_prop]
theorem clearBatchPair_poly : Poly clearBatchPair := by
  unfold clearBatchPair
  fun_prop

/-- **A genuine bounded tape task for the ordered clear batches**, with explicit time
`C * (size q + 1) ^ e` and space `size q + time q`.  The input is the live record — the mask word
and the unary label/time counts — with no pivot and no index supplied: the pivot is read once from
the mask scan and the `r` indices are generated from the label tally. -/
theorem clearBatchPair_bounded :
    ∃ C e : ℕ,
      let budget (q : ClearBatchInput) := C * (size q + 1) ^ e
      BoundedTask budget (fun q => size q + budget q) send
        (fun q => send (clearBatchPair q)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := clearBatchPair_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- **No pivot, no coefficients**: an empty pivot word makes the row batch empty. -/
theorem clearRowBatch_zero (q : ClearBatchInput) (h : (batchPivot q).length = 0) :
    clearRowBatch q = emptyBatch := by
  unfold clearRowBatch
  rw [zeroTally_eq_true h]
  rfl

/-- **No pivot, no coefficients**: an empty pivot word makes the column batch empty. -/
theorem clearColBatch_zero (q : ClearBatchInput) (h : (batchPivot q).length = 0) :
    clearColBatch q = emptyBatch := by
  unfold clearColBatch
  rw [zeroTally_eq_true h]
  rfl

/-- **The decoded order of the row batch** (signs). -/
theorem clearRowBatch_signs (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearRowBatch q).1 =
      List.ofFn (fun k : Fin (batchCount q).length => batchRowSign q (tally k.1)) := by
  unfold clearRowBatch
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [batchFold_fst]
  simp only [batchRowElem]

/-- **The decoded order of the row batch** (unhalved numerator words). -/
theorem clearRowBatch_nums (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearRowBatch q).2.1 =
      List.ofFn (fun k : Fin (batchCount q).length => batchRowNum q (tally k.1)) := by
  unfold clearRowBatch
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [batchFold_snd]
  simp only [batchRowElem]

/-- **The shared denominator word** is emitted once, not per coefficient. -/
theorem clearRowBatch_den (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearRowBatch q).2.2 = batchDen q := by
  unfold clearRowBatch
  rw [zeroTally_eq_false h, Bool.cond_false]

/-- **The decoded order of the column batch** (signs). -/
theorem clearColBatch_signs (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearColBatch q).1 =
      List.ofFn (fun k : Fin (batchCount q).length => batchColSign q (tally k.1)) := by
  unfold clearColBatch
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [batchFold_fst]
  simp only [batchColElem]

/-- **The decoded order of the column batch** (unhalved numerator words). -/
theorem clearColBatch_nums (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearColBatch q).2.1 =
      List.ofFn (fun k : Fin (batchCount q).length => batchColNum q (tally k.1)) := by
  unfold clearColBatch
  rw [zeroTally_eq_false h, Bool.cond_false]
  dsimp only
  rw [batchFold_snd]
  simp only [batchColElem]

/-- **The shared denominator word** (column side). -/
theorem clearColBatch_den (q : ClearBatchInput) (h : (batchPivot q).length ≠ 0) :
    (clearColBatch q).2.2 = batchDen q := by
  unfold clearColBatch
  rw [zeroTally_eq_false h, Bool.cond_false]

/-- **The coefficient emitted at index word `k`**, reassembled from the batch's own words: the
sign, the numerator halved once per mark of the denominator's two-adic key, and that same halved
denominator.  This is the `k`-th entry of the emitted row batch, as a tape fraction. -/
def batchRowFrac (q : ClearBatchInput) (k : Tally) : FracEnc :=
  bif zeroTally (batchPivot q) then ((false, ([] : Tally)), tally 1)
  else ((batchRowSign q k, (clearWords (batchRowNum q k) (batchPivot q)).1),
    (clearWords (batchRowNum q k) (batchPivot q)).2)

/-- The coefficient emitted at index word `k` (column side). -/
def batchColFrac (q : ClearBatchInput) (k : Tally) : FracEnc :=
  bif zeroTally (batchPivot q) then ((false, ([] : Tally)), tally 1)
  else ((batchColSign q k, (clearWords (batchColNum q k) (batchPivot q)).1),
    (clearWords (batchColNum q k) (batchPivot q)).2)

/-! ## 5. The live record, and the elementwise correlation with the step's batches -/

/-- The live record of the batch: exactly the scan-visible part of the fused read, with the
addressed position dropped — the batch generates its own indices. -/
def batchLive (p : Packet) (u : PacketAddress p) (r t : ℕ) : ClearBatchInput :=
  ((tally (r + 1), tally t), liveMask p u)

theorem batchScan_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r) :
    batchScan (batchLive p u r t) = fusedScan (fusedInput p u r t i j) := by
  simp only [batchScan, fusedScan, fusedGlobalInput, batchLive, fusedInput]

/-- **The pivot read of the batch is the fused pivot read**: the batch reads the pivot word once,
from the same mask scan. -/
theorem batchPivot_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r) :
    batchPivot (batchLive p u r t) = fusedW (fusedInput p u r t i j) := by
  simp only [batchPivot, fusedW, fusedEntry, batchPivotRow, batchPivotCol, pivotRowT, pivotColT,
    batchScan, fusedScan, fusedGlobalInput, batchRec, batchLive, fusedInput]

/-- **The `k`-th emitted row coefficient is exactly the clear-tape row fraction** at the record the
fused read uses: same sign, same halved numerator, same halved denominator. -/
theorem batchRowFrac_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) :
    batchRowFrac (batchLive p u r t) (tally i.1) = clearRowFrac (fusedInput p u r t i j) := by
  simp only [batchRowFrac, clearRowFrac, batchPivot, batchRowNum, batchRowSign, clearWords,
    clearRowSign, fusedRowNeg, fusedY, fusedW, fusedEntry, batchRowT, fusedRowT, batchPivotRow,
    batchPivotCol, pivotRowT, pivotColT, batchScan, fusedScan, fusedGlobalInput, batchRec,
    batchLive, fusedInput, liveRow, liveLabelCount]

/-- **The `k`-th emitted column coefficient is exactly the clear-tape column fraction.** -/
theorem batchColFrac_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) :
    batchColFrac (batchLive p u r t) (tally j.1) = clearColFrac (fusedInput p u r t i j) := by
  simp only [batchColFrac, clearColFrac, batchPivot, batchColNum, batchColSign, clearWords,
    clearColSign, fusedColNeg, fusedZ, fusedW, fusedEntry, batchColT, fusedColT, batchPivotRow,
    batchPivotCol, pivotRowT, pivotColT, batchScan, fusedScan, fusedGlobalInput, batchRec,
    batchLive, fusedInput, liveCol, liveLabelCount]

/-- **Elementwise correlation**: the step's actual row-clear batch is the batch of coefficients
emitted on tape, in index order. -/
theorem clearRowStructs_eq_batch {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    clearRowStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) =
      List.ofFn (fun i : Fin r => ⟨Sum.inl i, Sum.inr (), by simp,
        fracValue (batchRowFrac (batchLive p u r t) (tally i.1))⟩) := by
  rw [clearRowStructs_eq_ofFn p u t j hnz]
  congr 1 with i

/-- **Elementwise correlation**: the step's actual column-clear batch is the batch of coefficients
emitted on tape, in index order. -/
theorem clearColStructs_eq_batch {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    clearColStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) =
      List.ofFn (fun j : Fin r => ⟨Sum.inr (), Sum.inl j, by simp,
        fracValue (batchColFrac (batchLive p u r t) (tally j.1))⟩) := by
  rw [clearColStructs_eq_ofFn p u t i hnz]
  congr 1 with j

/-- **The no-pivot branch, on tape**: on the all-zero stage matrix the pivot word is empty and both
batches come off the tape **empty** — no zero coefficient is emitted. -/
theorem clearBatchPair_eq_empty_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    clearRowBatch (batchLive p u r t) = emptyBatch ∧
      clearColBatch (batchLive p u r t) = emptyBatch := by
  have hw := fusedW_length_zero_of_all_zero p u t i j h0
  have hp : (batchPivot (batchLive p u r t)).length = 0 := by
    rw [batchPivot_batchLive p u t i j]
    exact hw
  exact ⟨clearRowBatch_zero _ hp, clearColBatch_zero _ hp⟩

/-- **Exactly `r` coefficients are emitted**: the count is generated from the label tally, one
unit fewer than the label count. -/
theorem batchCount_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) :
    (batchCount (batchLive p u r t)).length = r := by
  rw [batchCount_length]
  simp [batchLive]

/-- **The emitted row coefficient's value is the step's `cornerRatio`** — the exact quantity a
catalog slot carries, obtained without any supplied pivot or index. -/
theorem batchRowFrac_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (batchRowFrac (batchLive p u r t) (tally i.1)) =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  rw [batchRowFrac_batchLive]
  exact clearRowFrac_value p u t i j hnz

/-- **The emitted column coefficient's value is the step's `cornerColRatio`.** -/
theorem batchColFrac_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (batchColFrac (batchLive p u r t) (tally j.1)) =
      cornerColRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) j := by
  rw [batchColFrac_batchLive]
  exact clearColFrac_value p u t i j hnz

/-- **The production odd fraction of the `k`-th emitted row coefficient**: the halved words are the
numerator and the shared denominator, and the denominator is odd.  This is the form a catalog slot
carries (`numerator`, `denominator`, `denominator_odd`, `denominator_ne` are exactly the four
fields of `PivotOddFraction`), so the remaining conversion is field transport only. -/
def batchRowOddFraction (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) : OddFraction :=
  clearRowOddFraction p hw

/-- **The production odd fraction of the `k`-th emitted column coefficient.** -/
def batchColOddFraction (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) : OddFraction :=
  clearColOddFraction p hw

/-- **The emitted row coefficient's odd fraction has the step's `cornerRatio` as its value.** -/
theorem batchRowOddFraction_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (batchRowOddFraction (fusedInput p u r t i j)
      (fusedW_ne_zero p u t hnz i j)).value =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  unfold batchRowOddFraction
  exact clearRowOddFraction_eq_cornerRatio p u t i j hnz



/-- **Locality of the emitted row batch**: every emitted coefficient is in `Z_(2)`, certified by the
step's own odd-denominator certificate (which is derived from the selector's least valuation read
off the tape). -/
theorem batchRowFrac_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator
      (fracValue (batchRowFrac (batchLive p u r t) (tally i.1))) := by
  rw [batchRowFrac_value p u t i j hnz]
  exact clearRowHasOddDenominator p u t i j hnz

/-- **Locality of the emitted column batch**. -/
theorem batchColFrac_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator
      (fracValue (batchColFrac (batchLive p u r t) (tally j.1))) := by
  rw [batchColFrac_value p u t i j hnz]
  exact clearColHasOddDenominator p u t i j hnz

/-- **The next concrete conversion, identified**: a `PivotCatalogSlot` is a `PivotOddFraction`
tagged with a bit offset, and `PivotOddFraction` has *exactly* the four fields of the production
`OddFraction` this batch emits (`numerator`, `denominator`, `denominator_odd`,
`denominator_ne`).  The catalog conversion for the batch is therefore field transport followed by
`oddFractionToChartFraction` — no new arithmetic and no new certificate is needed. -/
theorem batchOddFraction_fields {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (batchRowOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).denominator % 2
        = 1 ∧
      (batchRowOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).denominator
        ≠ 0 :=
  ⟨(batchRowOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).denominator_odd,
    (batchRowOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).denominator_ne⟩


/-! ## 6. Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchCount_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchScan_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchPivotRow_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchPivotCol_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRec_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchPivot_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowT_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColT_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowNum_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColNum_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowSign_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColSign_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowElem_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColElem_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchDen_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchCount_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFoldAux_signs
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFoldAux_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFoldAux_idx
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFold_fst
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFold_snd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchStep_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.size_unit_append
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchStep_size
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchCharge_mono
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchStep_size_of
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFold_size
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFold_bound
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFoldRaw_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchFold_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.zeroTally_eq_false
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.zeroTally_eq_true
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowBatch_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColBatch_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearBatchPair_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearBatchPair_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowBatch_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColBatch_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowBatch_signs
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowBatch_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowBatch_den
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColBatch_signs
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColBatch_nums
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColBatch_den
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchScan_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchPivot_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowFrac_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColFrac_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearRowStructs_eq_batch
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearColStructs_eq_batch
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.clearBatchPair_eq_empty_of_all_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchCount_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowFrac_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColFrac_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowOddFraction_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchRowFrac_hasOddDenominator
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchColFrac_hasOddDenominator
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearBatch.batchOddFraction_fields

end InterchangeNativeMaskLiveClearBatch
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
