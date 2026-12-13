/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords

/-! # Thin recovery rows (chapters 03–04)

For a `ThinRun.Case` `v`, the recovery input rows are
`(AstraSolve.signs (v.batch.swaps.sign d),
  after v.H v.i false (indices v.H v.i false) r d)`
over all `(r, d)`, enumerated by `finProdFinEquiv.symm`.
Applying `AstraSolve.recover` to each row is exactly `Batch.decode`
applied to the entered sheet `after … false (indices … false)`,
which by `after_enter` is `inCheck … (formed …)`.  Hence the output
stream is `records v.batch (decoded v.H v.i)`.

The uniform per-cell task is `Batch.recover_uniform` with
`q = fun v => ⟨v.batch.m, v.batch.arity⟩` and `pp = fun v => v.p`,
lifted over the stream by `Batch.fast_stream_of_perCell` with the
shared header `(tally v.batch.m, tally v.p)`.  The regrouping from
`((tally m, tally p), row)` to `(tally m, tally m, tally p, row)` is
`Easy`, charged by `BoundedTask.of_time` composed before the uniform
task.  Row sizes use `Batch.fitsGate_after`.  All parameters `m, p`
vary with `v`; nothing is hardcoded.  No downstream or `WalshVisit`
imports. -/

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint
open NativeGood
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

/-- One recovery input row, at the `(r, d)` given by `finProdFinEquiv.symm u`. -/
def cellRow (v : Case) (u : Fin v.count) : Word × AstraSolve.Checks :=
  let h := finProdFinEquiv.symm u
  (AstraSolve.signs (v.batch.swaps.sign h.2),
    after v.H v.i false (indices v.H v.i false) h.1 h.2)

/-- Recovery input rows for a case: one `(signs, checks)` pair per
`(r, d)`, in `finProdFinEquiv.symm` order. -/
def recoveryInputs (v : Case) : List (Word × AstraSolve.Checks) :=
  List.ofFn fun u : Fin v.count =>
    let h := finProdFinEquiv.symm u
    (AstraSolve.signs (v.batch.swaps.sign h.2),
      after v.H v.i false (indices v.H v.i false) h.1 h.2)

theorem recoveryInputs_eq (v : Case) :
    recoveryInputs v = List.ofFn (cellRow v) := rfl

/-- Regrouping `(header, row) ↦ (tally m, tally m, tally p, row)`:
an `Easy` projection/duplication, charged before the uniform task. -/
def regroup (w : (Tally × Tally) × (Word × AstraSolve.Checks)) :
    Tally × Tally × Tally × (Word × AstraSolve.Checks) :=
  (w.1.1, w.1.1, w.1.2, w.2)

theorem regroup_easy : Easy regroup := by
  unfold regroup
  fun_prop

/-- `v.p ≤ v.batch.m + 2 = (q v).val + 2` for the uniform task. -/
theorem p_le (v : Case) : v.p ≤ v.batch.m + 2 :=
  physical_prime v.H v.i

/-- Size of the sign word: `size (signs σ) ≤ 2m + 1` for `σ : Fin m → ZMod 2`. -/
theorem signs_size_le (v : Case) (d : Fin v.batch.S) :
    size (AstraSolve.signs (v.batch.swaps.sign d)) ≤ 2 * v.batch.m + 1 := by
  have h := AstraSolve.size_list_le (AstraSolve.signs (v.batch.swaps.sign d)) 1
    (fun i hi => by simp [AstraSolve.signs])
  have h2 : size (AstraSolve.signs (v.batch.swaps.sign d)) ≤
      v.batch.m * (1 + 1) + 1 := by simpa [AstraSolve.signs] using h
  omega

/-- Size of one recovery row: the signs word has length `m`, and the
checks entry fits the gate bound by `Batch.fitsGate_after`. -/
theorem cellRow_size_le (v : Case) (u : Fin v.count) :
    size (cellRow v u) ≤ 50 * (rows v.batch.m + 1) ^ 2 := by
  have hcheck : size (after v.H v.i false (indices v.H v.i false)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) ≤
      40 * (rows v.batch.m + 1) ^ 2 :=
    Batch.fitsGate_after v.H v.i false (indices v.H v.i false)
      (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have hsign := signs_size_le v (finProdFinEquiv.symm u).2
  have hm : v.batch.m ≤ rows v.batch.m := AstraSolve.arity_rows v.batch.arity
  have hm1 : v.batch.m + 1 ≤ (rows v.batch.m + 1) ^ 2 := by
    calc v.batch.m + 1 ≤ rows v.batch.m + 1 := by omega
      _ = (rows v.batch.m + 1) ^ 1 := (pow_one _).symm
      _ ≤ (rows v.batch.m + 1) ^ 2 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
  have hX : 1 ≤ (rows v.batch.m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h2hm1 : 2 * v.batch.m + 1 + 1 ≤ 4 * (rows v.batch.m + 1) ^ 2 := by
    nlinarith [hm1, hX]
  have eR : size (after v.H v.i false (indices v.H v.i false)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) =
      size (after v.H v.i false (indices v.H v.i false)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2).1 +
      size (after v.H v.i false (indices v.H v.i false)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2).2 + 1 := rfl
  have e1 : size (cellRow v u) =
      size (AstraSolve.signs (v.batch.swaps.sign (finProdFinEquiv.symm u).2)) +
      size (after v.H v.i false (indices v.H v.i false)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) + 1 := rfl
  omega

/-- Size of one per-cell input `((tally m, tally p), row)`. -/
theorem cellInput_size_le (v : Case) (u : Fin v.count) :
    size ((tally v.batch.m, tally v.p), cellRow v u) ≤
      64 * (rows v.batch.m + 1) ^ 2 := by
  have hrow := cellRow_size_le v u
  have hm : v.batch.m ≤ rows v.batch.m := AstraSolve.arity_rows v.batch.arity
  have hp := p_le v
  have hX1 : 1 ≤ (rows v.batch.m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm1 : v.batch.m + 1 ≤ (rows v.batch.m + 1) ^ 2 := by
    calc v.batch.m + 1 ≤ rows v.batch.m + 1 := by omega
      _ = (rows v.batch.m + 1) ^ 1 := (pow_one _).symm
      _ ≤ (rows v.batch.m + 1) ^ 2 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : size ((tally v.batch.m, tally v.p), cellRow v u) =
      size (tally v.batch.m, tally v.p) + size (cellRow v u) + 1 := rfl
  have e2 : size (tally v.batch.m, tally v.p) =
      (2 * v.batch.m + 1) + (2 * v.p + 1) + 1 := by
    simp [size_tally, tally_length]
  omega

/-- The shared header `(tally m, tally p)` is `Dom` in `rows m`. -/
theorem header_dom :
    Dom (fun v : Case => rows v.batch.m)
      (fun v => size (tally v.batch.m, tally v.p)) := by
  refine ⟨1, 11, fun v => ?_⟩
  have hm : v.batch.m ≤ rows v.batch.m := AstraSolve.arity_rows v.batch.arity
  have hp := p_le v
  simp only [size_prod, size_tally, tally_length, pow_one]
  omega

/-- Per-cell uniform recovery task, composed with the `Easy` regroup:
from `send ((tally m, tally p), row)` to
`send (recover ((context p m, row.1), row.2))`, with all of `m, p`
varying over the `Across` index `j`. -/
theorem perCell :
    ∃ C e : ℕ,
      BoundedTask (fun j : Across Case.count => C * (rows j.1.batch.m + 1) ^ e)
        (fun j : Across Case.count => C * (rows j.1.batch.m + 1) ^ e)
        (fun j : Across Case.count =>
          send ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2))
        (fun j : Across Case.count =>
          send (AstraSolve.recover
            ((AstraSolve.Setup.context j.1.p j.1.batch.m,
              (cellRow j.1 j.2).1), (cellRow j.1 j.2).2))) := by
  have hdom : Dom (fun j : Across Case.count => rows j.1.batch.m)
      (fun j => size (cellRow j.1 j.2)) :=
    ⟨2, 50, fun j => cellRow_size_le j.1 j.2⟩
  obtain ⟨C, e, htask⟩ := Batch.recover_uniform
    (fun j : Across Case.count =>
      (⟨j.1.batch.m, j.1.batch.arity⟩ : NativeGood.Query))
    (fun j : Across Case.count => j.1.p)
    (fun j : Across Case.count => cellRow j.1 j.2)
    (fun j => p_le j.1) hdom
  have hreg : BoundedTask
      (fun j : Across Case.count =>
        size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2))
      (fun j : Across Case.count =>
        size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2) +
          size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2))
      (fun j : Across Case.count =>
        send ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2))
      (fun j : Across Case.count =>
        send (tally j.1.batch.m, tally j.1.batch.m, tally j.1.p,
          cellRow j.1 j.2)) :=
    BoundedTask.of_time (regroup_easy.on
      (fun j : Across Case.count =>
        ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2)))
  refine ⟨C + 300, e + 2, ?_⟩
  have hcomp := hreg.compose htask
  refine hcomp.bound 1 1 ?_ ?_
  · intro j
    have hIn := cellInput_size_le j.1 j.2
    have hX2 : (rows j.1.batch.m + 1) ^ 2 ≤ (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hXe : C * (rows j.1.batch.m + 1) ^ e ≤
        C * (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by omega))
    have hX1 : (1 : ℕ) ≤ (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.one_le_pow _ _ (by omega)
    show size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2) +
        C * (rows j.1.batch.m + 1) ^ e + 1 ≤
      1 * ((C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) + 1)
    nlinarith [hIn, hX2, hXe, hX1, Nat.mul_le_mul_left 64 hX2]
  · intro j
    have hIn := cellInput_size_le j.1 j.2
    have hX2 : (rows j.1.batch.m + 1) ^ 2 ≤ (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hXe : C * (rows j.1.batch.m + 1) ^ e ≤
        C * (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by omega))
    have hX1 : (1 : ℕ) ≤ (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.one_le_pow _ _ (by omega)
    show max (size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2) +
        size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2))
        (C * (rows j.1.batch.m + 1) ^ e) + 1 ≤
      1 * ((C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) + 1)
    have h64 : 64 * (rows j.1.batch.m + 1) ^ 2 ≤
        64 * (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.mul_le_mul_left 64 hX2
    have h128 : 128 * (rows j.1.batch.m + 1) ^ 2 ≤
        128 * (rows j.1.batch.m + 1) ^ (e + 2) :=
      Nat.mul_le_mul_left 128 hX2
    have h300 : 128 * (rows j.1.batch.m + 1) ^ (e + 2) ≤
        (C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) := by
      have hC : 128 ≤ C + 300 := by omega
      exact Nat.mul_le_mul_right _ hC
    have h300' : C * (rows j.1.batch.m + 1) ^ e ≤
        (C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) :=
      hXe.trans (Nat.mul_le_mul_right _ (by omega))
    rw [one_mul]
    have hA : size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2) +
        size ((tally j.1.batch.m, tally j.1.p), cellRow j.1 j.2) ≤
      (C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) := by omega
    have hB : C * (rows j.1.batch.m + 1) ^ e ≤
        (C + 300) * (rows j.1.batch.m + 1) ^ (e + 2) := h300'
    have hmax := max_le hA hB
    omega

/-- The streamed output is the flattened decoded records:
`recover` on each row is `decode` on the entered sheet, and
`after_enter` identifies the entered sheet with `inCheck … formed`. -/
theorem stream_eq_records (v : Case) :
    stream (fun j : Across Case.count =>
      AstraSolve.recover
        ((AstraSolve.Setup.context j.1.p j.1.batch.m,
          (cellRow j.1 j.2).1), (cellRow j.1 j.2).2)) v =
    records v.batch (decoded v.H v.i) := by
  simp only [stream, records, decoded, Batch.decode, cellRow, after_enter]

/-- **Recovery rows.** Applying `AstraSolve.recover` to every entry of
the entered sheet (`after … false (indices … false)`, with its sign
word) computes the decoded records, at `Fast Case.R Case.count` cost,
with all parameters varying. -/
theorem recover_rows : Fast Case.R Case.count
    (fun v => ((tally v.batch.m, tally v.p), recoveryInputs v))
    (fun v => records v.batch (decoded v.H v.i)) := by
  have h := Batch.fast_stream_of_perCell header_dom perCell
  refine h.eq (fun v => ?_)
  exact stream_eq_records v

#print axioms recover_rows
#print axioms perCell

end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
