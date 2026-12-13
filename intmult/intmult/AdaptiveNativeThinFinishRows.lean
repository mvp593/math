/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords

/-! # Thin finish rows (chapters 03–04)

For a `ThinRun.Case` `v`, the finish (deposit) input rows are the entries
of the sheet `after v.H v.i true (indices v.H v.i true)`, enumerated by
`finProdFinEquiv.symm`.  Applying `AstraSolve.finish` to each row is
exactly `Batch.deposit` applied to that sheet.  The per-cell task is
`Batch.finish_uniform` with `q = fun v => ⟨v.batch.m, v.batch.arity⟩`
and `pp = fun v => v.p`, lifted over the stream by
`Batch.fast_stream_of_perCell` with the shared header
`(tally v.batch.m, tally v.p)`.  The regrouping from
`((tally m, tally p), checks)` to `(tally m, tally m, tally p, checks)`
is `Easy` and is charged before the uniform task by
`BoundedTask.of_time`.  All parameters `m, p` vary with `v`; nothing is
hardcoded.  The input sheet fits the gate bound by `Batch.fitsGate_after`.
No downstream or `WalshVisit` imports. -/

namespace AdaptiveTape.NativeFourier.ThinRun.FinishRows
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Staff
open NativeGood
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

/-- The prime attached to a case is prime (`modulus_spec`). -/
local instance instCasePrime (v : Case) : Fact v.p.Prime :=
  ⟨(modulus_spec v.parameter v.i).1⟩

/-- Finish input rows for a case: one checks entry per `(r, d)`, in
`finProdFinEquiv.symm` order, from the sheet after the true-direction
loop over all indices. -/
def finishInputs (v : Case) : List AstraSolve.Checks :=
  List.ofFn fun u : Fin v.count =>
    let h := finProdFinEquiv.symm u
    after v.H v.i true (indices v.H v.i true) h.1 h.2

/-- The `u`-th finish input row. -/
def finishEntry (v : Case) (u : Fin v.count) : AstraSolve.Checks :=
  (finishInputs v)[u.val]'(by
    simp only [finishInputs, List.length_ofFn]; exact u.isLt)

/-- Regrouping `(header, checks) ↦ (tally m, tally m, tally p, checks)`. -/
def regroup (w : (Tally × Tally) × AstraSolve.Checks) :
    Tally × Tally × Tally × AstraSolve.Checks :=
  (w.1.1, w.1.1, w.1.2, w.2)

theorem regroup_easy : Easy regroup := by
  unfold regroup
  fun_prop

/-- `v.p ≤ v.batch.m + 2` for every case, from `physical_prime`. -/
theorem case_prime_le (v : Case) : v.p ≤ v.batch.m + 2 :=
  physical_prime v.H v.i

/-- Each finish entry fits the gate bound, by `Batch.fitsGate_after`. -/
theorem finishEntry_size (v : Case) (u : Fin v.count) :
    size (finishEntry v u) ≤ 40 * (rows v.batch.m + 1) ^ 2 := by
  have hentry : finishEntry v u =
      after v.H v.i true (indices v.H v.i true)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
    simp [finishEntry, finishInputs]
  rw [hentry]
  exact Batch.fitsGate_after v.H v.i true (indices v.H v.i true)
    (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

/-- The per-cell finish inputs are `Dom` in `rows m` over all cells. -/
theorem finishEntry_dom :
    Dom (fun j : Across Case.count => rows j.1.batch.m)
      (fun j : Across Case.count => size (finishEntry j.1 j.2)) :=
  ⟨2, 40, fun j => finishEntry_size j.1 j.2⟩

/-- The shared header `(tally m, tally p)` is `Dom` in `rows m`. -/
theorem header_dom :
    Dom Case.R (fun v : Case => size (tally v.batch.m, tally v.p)) := by
  refine ⟨1, 10, fun v => ?_⟩
  have hmp : v.p ≤ v.batch.m + 2 := case_prime_le v
  have hm : v.batch.m ≤ rows v.batch.m := AstraSolve.arity_rows v.batch.arity
  have hR : v.R = rows v.batch.m := rfl
  simp only [size_prod, size_tally, tally_length, pow_one]
  omega

/-- The full per-cell input `((tally m, tally p), entry)` is `Dom` in
`rows m` over all cells. -/
theorem cellInput_dom :
    Dom (fun j : Across Case.count => rows j.1.batch.m)
      (fun j : Across Case.count =>
        size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2)) := by
  refine ⟨2, 50, fun j => ?_⟩
  have hfit : size (finishEntry j.1 j.2) ≤ 40 * (rows j.1.batch.m + 1) ^ 2 :=
    finishEntry_size j.1 j.2
  have hm : j.1.batch.m ≤ rows j.1.batch.m :=
    AstraSolve.arity_rows j.1.batch.arity
  have hmp : j.1.p ≤ j.1.batch.m + 2 := case_prime_le j.1
  have hP : rows j.1.batch.m + 1 ≤ (rows j.1.batch.m + 1) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  have hP1 : (1 : ℕ) ≤ (rows j.1.batch.m + 1) ^ 2 :=
    Nat.one_le_pow 2 _ (by omega)
  have h1 : size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) =
      size (tally j.1.batch.m, tally j.1.p) + size (finishEntry j.1 j.2) + 1 :=
    size_prod _
  have h2 : size (tally j.1.batch.m, tally j.1.p) =
      (2 * j.1.batch.m + 1) + (2 * j.1.p + 1) + 1 := by
    simp [size_prod, size_tally, tally_length]
  show size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) ≤
    50 * (rows j.1.batch.m + 1) ^ 2
  rw [h1, h2]
  omega

/-- Per-cell uniform finish task, composed with the `Easy` regroup:
from `send ((tally m, tally p), entry)` to
`send (finish ((context p m, tally m), entry))`, with cost
`C' * (Case.R + 1)^E` for all cells. -/
theorem perCell_aux :
    ∃ C e : ℕ,
      BoundedTask (fun j : Across Case.count => C * (Case.R j.1 + 1) ^ e)
        (fun j : Across Case.count => C * (Case.R j.1 + 1) ^ e)
        (fun j : Across Case.count =>
          send ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
        (fun j : Across Case.count =>
          send (AstraSolve.finish
            ((AstraSolve.Setup.context j.1.p j.1.batch.m,
              tally j.1.batch.m), finishEntry j.1 j.2))) := by
  -- The regroup as a bounded task via `BoundedTask.of_time`.
  have hregroup : BoundedTask
      (fun j : Across Case.count =>
        size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
      (fun j : Across Case.count =>
        size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) +
          size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
      (fun j : Across Case.count =>
        send ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
      (fun j : Across Case.count =>
        send (tally j.1.batch.m, tally j.1.batch.m, tally j.1.p,
          finishEntry j.1 j.2)) :=
    BoundedTask.of_time (regroup_easy.on
      (fun j : Across Case.count =>
        ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2)))
  -- The uniform finish task on cells.
  obtain ⟨C, e, hu⟩ := Batch.finish_uniform
    (fun j : Across Case.count =>
      (⟨j.1.batch.m, j.1.batch.arity⟩ : NativeGood.Query))
    (fun j : Across Case.count => j.1.p)
    (fun j : Across Case.count => finishEntry j.1 j.2)
    (fun j => case_prime_le j.1)
    finishEntry_dom
  -- Compose regroup with the uniform task.
  have hcomp := hregroup.compose hu
  obtain ⟨k, D, hD⟩ := cellInput_dom
  refine ⟨2 * D + C + 1, max e k, ?_⟩
  refine hcomp.bound 1 1 (fun j => ?_) (fun j => ?_)
  · have h1 : (1 : ℕ) ≤ (Case.R j.1 + 1) ^ (max e k) :=
      Nat.one_le_pow _ _ (by omega)
    have h2 : C * (rows j.1.batch.m + 1) ^ e ≤
        C * (Case.R j.1 + 1) ^ (max e k) := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left e k)
    have h3 : size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) ≤
        D * (Case.R j.1 + 1) ^ (max e k) := by
      refine (hD j).trans (Nat.mul_le_mul_left D ?_)
      exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right e k)
    have hg : (2 * D + C + 1) * (Case.R j.1 + 1) ^ (max e k) =
        2 * (D * (Case.R j.1 + 1) ^ (max e k)) +
          C * (Case.R j.1 + 1) ^ (max e k) + (Case.R j.1 + 1) ^ (max e k) := by ring
    rw [hg]
    show size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) +
        C * (rows j.1.batch.m + 1) ^ e + 1 ≤ _
    omega
  · have h1 : (1 : ℕ) ≤ (Case.R j.1 + 1) ^ (max e k) :=
      Nat.one_le_pow _ _ (by omega)
    have h2 : C * (rows j.1.batch.m + 1) ^ e ≤
        C * (Case.R j.1 + 1) ^ (max e k) := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left e k)
    have h3 : size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) ≤
        D * (Case.R j.1 + 1) ^ (max e k) := by
      refine (hD j).trans (Nat.mul_le_mul_left D ?_)
      exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right e k)
    have hg : (2 * D + C + 1) * (Case.R j.1 + 1) ^ (max e k) =
        2 * (D * (Case.R j.1 + 1) ^ (max e k)) +
          C * (Case.R j.1 + 1) ^ (max e k) + (Case.R j.1 + 1) ^ (max e k) := by ring
    rw [hg]
    show max (size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) +
        size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
        (C * (rows j.1.batch.m + 1) ^ e) + 1 ≤ _
    have hmax : max (size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2) +
          size ((tally j.1.batch.m, tally j.1.p), finishEntry j.1 j.2))
          (C * (rows j.1.batch.m + 1) ^ e) ≤
        2 * (D * (Case.R j.1 + 1) ^ (max e k)) +
          C * (Case.R j.1 + 1) ^ (max e k) := by
      apply Nat.max_le.mpr
      constructor
      · omega
      · omega
    omega

/-- The stream of finish outputs is the deposit records. -/
theorem stream_finish (v : Case) :
    stream (fun j : Across Case.count =>
        AstraSolve.finish
          ((AstraSolve.Setup.context j.1.p j.1.batch.m,
            tally j.1.batch.m), finishEntry j.1 j.2)) v =
      records v.batch
        (v.batch.deposit v.p (after v.H v.i true (indices v.H v.i true))) := by
  simp [stream, records, Batch.deposit, finishEntry, finishInputs]

/-- The stream of finish inputs is the after-sheet records. -/
theorem stream_finishEntry (v : Case) :
    stream (fun j : Across Case.count => finishEntry j.1 j.2) v =
      records v.batch (after v.H v.i true (indices v.H v.i true)) := by
  simp [stream, records, finishEntry, finishInputs]

/-- **Finish rows.**  For every case `v`, the deposit of the sheet
`after v.H v.i true (indices v.H v.i true)` is computed from the shared
header `(tally v.batch.m, tally v.p)` together with its flattened
records, at cost polynomial in `Case.R` per row. -/
theorem finishRows :
    Fast Case.R Case.count
      (fun v : Case => ((tally v.batch.m, tally v.p),
        records v.batch (after v.H v.i true (indices v.H v.i true))))
      (fun v : Case => records v.batch
        (v.batch.deposit v.p (after v.H v.i true (indices v.H v.i true)))) := by
  have hper := perCell_aux
  obtain ⟨C, e, hcell⟩ := hper
  have hfast : Fast Case.R Case.count
      (fun v : Case => ((tally v.batch.m, tally v.p),
        stream (fun j : Across Case.count => finishEntry j.1 j.2) v))
      (stream (fun j : Across Case.count =>
        AstraSolve.finish
          ((AstraSolve.Setup.context j.1.p j.1.batch.m,
            tally j.1.batch.m), finishEntry j.1 j.2))) :=
    Batch.fast_stream_of_perCell header_dom ⟨C, e, hcell⟩
  have hin : (fun v : Case => ((tally v.batch.m, tally v.p),
        stream (fun j : Across Case.count => finishEntry j.1 j.2) v)) =
      (fun v : Case => ((tally v.batch.m, tally v.p),
        records v.batch (after v.H v.i true (indices v.H v.i true)))) :=
    funext fun v => by rw [stream_finishEntry v]
  rw [hin] at hfast
  exact hfast.eq stream_finish

#print axioms finishEntry_size
#print axioms perCell_aux
#print axioms finishRows

end
end AdaptiveTape.NativeFourier.ThinRun.FinishRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
