/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords

/-!
# Thin gate rows (chapters 03–04)

One `gateStep` on a physical sheet, run over all `(r, d)` rows of every
case `v i` in parallel.  The shared header `(tally m, tally p, tally thin)`
is carried once per case and replicated per cell by
`Batch.fast_stream_of_perCell`; each cell is one `AstraSolve.gate` call
from `Batch.gate_uniform`, with the header regrouped per cell by an
`Easy` projection (charged through `BoundedTask.of_time`).  All of
`m = (v i).batch.m`, `p = (v i).p` and `thin = (v i).batch.thin` vary
with `i`; nothing is specialised.

Per cell the input is
`(b, decide (d < Q d), decide (Q d < d), a r d, a r (Q d))` where
`a = after (v i).H (v i).i b (prev i)` and `Q = (v i).batch.swaps.Q (k i)`.
The output stream is identified with `records` of
`after (v i).H (v i).i b (prev i ++ [k i])` via `after_append`,
`Wire.Skinny.gateStep_eq`, `Batch.fitsGate_after` and
`Batch.rectangular_after`.
-/

namespace AdaptiveTape.NativeFourier.ThinRun.GateRows
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {I : Type}

/-- The sheet before the gate step at case `i`. -/
def gateSheet (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i)) (i : I) :=
  after (v i).H (v i).i b (prev i)

/-- The physical swap permutation for the step at case `i`. -/
def gateSwapsQ (v : I → Case)
    (k : (i : I) → Slot (v i).H (v i).i) (i : I) :=
  (v i).batch.swaps.Q (k i)

/-- One cell's five-tuple gate input at row `(r, d)`. -/
def gateInputOf (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (i : I)
    (r : Fin (v i).batch.span) (d : Fin (v i).batch.S) :
    Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks :=
  (b, decide (d < gateSwapsQ v k i d), decide (gateSwapsQ v k i d < d),
    gateSheet v b prev i r d, gateSheet v b prev i r (gateSwapsQ v k i d))

/-- Per-case list of gate inputs, one per `(r, d)` row in
`finProdFinEquiv` order. -/
def gateInputs (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (i : I) :
    List (Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks) :=
  List.ofFn fun u : Fin (v i).count =>
    gateInputOf v b prev k i
      ((finProdFinEquiv (m := (v i).batch.span) (n := (v i).batch.S)).symm u).1
      ((finProdFinEquiv (m := (v i).batch.span) (n := (v i).batch.S)).symm u).2

/-- Cell input at a flat row index. -/
def cellInput (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (j : Across (Case.count ∘ v)) :
    Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks :=
  gateInputOf v b prev k j.1
    ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
    ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).2

/-- Cell output: the single `AstraSolve.gate` call of `gate_uniform`. -/
def cellOutput (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (j : Across (Case.count ∘ v)) :
    AstraSolve.Checks :=
  AstraSolve.gate
    ((((AstraSolve.Setup.context (v j.1).p (v j.1).batch.m).1.1,
        (cellInput v b prev k j).1, (cellInput v b prev k j).2.1,
        (cellInput v b prev k j).2.2.1),
      tally (v j.1).batch.thin),
      (cellInput v b prev k j).2.2.2.1, (cellInput v b prev k j).2.2.2.2)

/-- The regrouped per-cell input `((tally m, tally p, tally thin), ce)`. -/
def cellPair (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (j : Across (Case.count ∘ v)) :
    (Tally × Tally × Tally) ×
      (Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks) :=
  ((tally (v j.1).batch.m, tally (v j.1).p, tally (v j.1).batch.thin),
    cellInput v b prev k j)

section Sizes

private theorem size_bool (x : Bool) : size x = 1 := by cases x <;> rfl

private theorem header_size_le (v : I → Case) (i : I) :
    size (tally (v i).batch.m, tally (v i).p, tally (v i).batch.thin) ≤
      20 * ((v i).R + 1) ^ 2 := by
  have hmR : (v i).batch.m ≤ (v i).R :=
    AstraSolve.arity_rows (v i).batch.arity
  have hp2 : (v i).p ≤ (v i).batch.m + 2 :=
    physical_prime (v i).H (v i).i
  have hthin : (v i).batch.thin ≤ (v i).R := Nat.div_le_self _ _
  have hZ1 : 1 ≤ ((v i).R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hRle : (v i).R ≤ ((v i).R + 1) ^ 2 := by
    have h1 : (v i).R + 1 ≤ ((v i).R + 1) ^ 2 :=
      Nat.le_self_pow (by norm_num) _
    omega
  simp only [size_prod, size_tally, tally_length]
  omega

theorem header_dom (v : I → Case) :
    Dom (Case.R ∘ v)
      (fun i => size (tally (v i).batch.m, tally (v i).p, tally (v i).batch.thin)) :=
  ⟨2, 20, fun i => header_size_le v i⟩

private theorem cell_size_le (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (j : Across (Case.count ∘ v)) :
    size (cellInput v b prev k j) ≤ 100 * ((v j.1).R + 1) ^ 2 := by
  have hfit := Batch.fitsGate_after (v j.1).H (v j.1).i b (prev j.1)
  have h1 := hfit ((finProdFinEquiv (m := (v j.1).batch.span)
    (n := (v j.1).batch.S)).symm j.2).1
    ((finProdFinEquiv (m := (v j.1).batch.span)
      (n := (v j.1).batch.S)).symm j.2).2
  have h2 := hfit ((finProdFinEquiv (m := (v j.1).batch.span)
    (n := (v j.1).batch.S)).symm j.2).1
    (gateSwapsQ v k j.1 ((finProdFinEquiv (m := (v j.1).batch.span)
      (n := (v j.1).batch.S)).symm j.2).2)
  have hZ : 1 ≤ ((v j.1).R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hsp : size (cellInput v b prev k j) =
      size (cellInput v b prev k j).1 + size (cellInput v b prev k j).2.1 +
        size (cellInput v b prev k j).2.2.1 +
        size (cellInput v b prev k j).2.2.2.1 +
        size (cellInput v b prev k j).2.2.2.2 + 4 := by
    simp only [size_prod, cellInput, gateInputOf]
    omega
  rw [hsp]
  have e1 : (cellInput v b prev k j).1 = b := rfl
  have e2 : (cellInput v b prev k j).2.2.2.1 = gateSheet v b prev j.1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).2 := rfl
  have e3 : (cellInput v b prev k j).2.2.2.2 = gateSheet v b prev j.1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      (gateSwapsQ v k j.1 ((finProdFinEquiv (m := (v j.1).batch.span)
        (n := (v j.1).batch.S)).symm j.2).2) := rfl
  have eb1 : size (cellInput v b prev k j).1 = 1 := by rw [e1]; exact size_bool b
  have eb2 : size (cellInput v b prev k j).2.1 = 1 := size_bool _
  have eb3 : size (cellInput v b prev k j).2.2.1 = 1 := size_bool _
  rw [e2, e3, eb1, eb2, eb3]
  have hrows : NativeGood.rows (B (v j.1).H (v j.1).i).m = (v j.1).R := rfl
  rw [hrows] at h1 h2
  have hg1 : size (gateSheet v b prev j.1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).2) =
      size (after (v j.1).H (v j.1).i b (prev j.1)
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).2) := rfl
  have hg2 : size (gateSheet v b prev j.1
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      (gateSwapsQ v k j.1 ((finProdFinEquiv (m := (v j.1).batch.span)
        (n := (v j.1).batch.S)).symm j.2).2)) =
      size (after (v j.1).H (v j.1).i b (prev j.1)
      ((finProdFinEquiv (m := (v j.1).batch.span) (n := (v j.1).batch.S)).symm j.2).1
      (gateSwapsQ v k j.1 ((finProdFinEquiv (m := (v j.1).batch.span)
        (n := (v j.1).batch.S)).symm j.2).2)) := rfl
  omega

end Sizes

section PerCell

/-- Regrouping `((tally m, tally p, tally thin), ce)` to
`(tally m, tally m, tally p, tally thin, ce)` is `Easy`. -/
theorem regroup_easy :
    Easy (fun w : (Tally × Tally × Tally) ×
        (Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks) =>
      (w.1.1, w.1.1, w.1.2.1, w.1.2.2, w.2)) := by fun_prop

/-- The arity query of case `c`, for `gate_uniform`. -/
def queryOf (c : Case) : NativeGood.Query := ⟨c.batch.m, c.batch.arity⟩

/-- Per-cell bounded task: from `((tally m, tally p, tally thin), ce)` to
the single gate output, with cost `C * (R + 1)^e` uniform over all cells. -/
theorem cell_task (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) :
    ∃ C e : ℕ, BoundedTask (fun j : Across (Case.count ∘ v) => C * ((v j.1).R + 1) ^ e)
      (fun j => C * ((v j.1).R + 1) ^ e)
      (fun j => send (cellPair v b prev k j))
      (fun j => send (cellOutput v b prev k j)) := by
  have hpair : ∀ j : Across (Case.count ∘ v),
      size (cellPair v b prev k j) ≤ 500 * ((v j.1).R + 1) ^ 2 := by
    intro j
    have hh := header_size_le v j.1
    have hc := cell_size_le v b prev k j
    have hZ : 1 ≤ ((v j.1).R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hsp : size (cellPair v b prev k j) =
        size (cellPair v b prev k j).1 + size (cellPair v b prev k j).2 + 1 :=
      size_prod _
    rw [hsp]
    simp only [cellPair]
    omega
  obtain ⟨C, e, hU⟩ := Batch.gate_uniform
    (I := Across (Case.count ∘ v))
    (fun j => queryOf (v j.1))
    (fun j => (v j.1).p)
    (fun j => cellInput v b prev k j)
    (fun j => physical_prime (v j.1).H (v j.1).i)
    ⟨2, 100, fun j => cell_size_le v b prev k j⟩
  set E := e + 2 with hEdef
  set Cf := 1000 * (C + 1) with hCfdef
  have hCfC : C ≤ Cf := by rw [hCfdef]; omega
  have hCf500 : 500 ≤ Cf := by rw [hCfdef]; have : 0 ≤ C := Nat.zero_le C; omega
  have hrows (j : Across (Case.count ∘ v)) :
      NativeGood.rows (v j.1).batch.m = (v j.1).R := rfl
  -- Bump the gate task to exponent `E` and constant `Cf`, in cell form.
  have hU' : BoundedTask (fun j : Across (Case.count ∘ v) =>
        Cf * ((v j.1).R + 1) ^ E)
      (fun j => Cf * ((v j.1).R + 1) ^ E)
      (fun j => send (tally (v j.1).batch.m, tally (v j.1).batch.m,
        tally (v j.1).p, tally (v j.1).batch.thin, cellInput v b prev k j))
      (fun j => send (cellOutput v b prev k j)) := by
    have hq (j : Across (Case.count ∘ v)) :
        NativeGood.rows ↑(queryOf (v j.1)) = (v j.1).R := rfl
    refine hU.bound 1 1 (fun j => ?_) (fun j => ?_)
    · rw [hq j]
      have hmono : ((v j.1).R + 1) ^ e ≤ ((v j.1).R + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle := Nat.mul_le_mul hCfC hmono
      omega
    · rw [hq j]
      have hmono : ((v j.1).R + 1) ^ e ≤ ((v j.1).R + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle := Nat.mul_le_mul hCfC hmono
      omega
  -- Regroup the header per cell by an `Easy` projection, via `of_time`.
  have hR' : BoundedTask (fun j : Across (Case.count ∘ v) =>
        Cf * ((v j.1).R + 1) ^ E)
      (fun j => Cf * ((v j.1).R + 1) ^ E)
      (fun j => send (cellPair v b prev k j))
      (fun j => send (tally (v j.1).batch.m, tally (v j.1).batch.m,
        tally (v j.1).p, tally (v j.1).batch.thin, cellInput v b prev k j)) := by
    have h := BoundedTask.of_time (regroup_easy.on (cellPair v b prev k))
    refine h.bound 1 2 (fun j => ?_) (fun j => ?_)
    · have hmono : ((v j.1).R + 1) ^ 2 ≤ ((v j.1).R + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle := Nat.mul_le_mul hCf500 hmono
      have hs := hpair j
      omega
    · have hmono : ((v j.1).R + 1) ^ 2 ≤ ((v j.1).R + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle := Nat.mul_le_mul hCf500 hmono
      have hs := hpair j
      have hcnt : (send (cellPair v b prev k j)).count =
          size (cellPair v b prev k j) := rfl
      omega
  -- Compose: time adds, space is the max; charge both to `2 * Cf`.
  refine ⟨2 * Cf, E, ?_⟩
  have hcomp := hR'.compose hU'
  refine hcomp.mono (fun j => by
      rw [show (2 * Cf) * (((v j.1).R + 1) ^ E) =
        Cf * (((v j.1).R + 1) ^ E) + Cf * (((v j.1).R + 1) ^ E) by ring])
    (fun j => by simp only [Nat.max_self]; exact Nat.mul_le_mul_right _ (by omega))

end PerCell

/-- The output stream of one gate step is the `records` list of the sheet
after appending the step index `k i`. -/
theorem stream_cellOutput_eq (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (i : I) :
    stream (cellOutput v b prev k) i =
      records (v i).batch (after (v i).H (v i).i b (prev i ++ [k i])) := by
  have hrect := Batch.rectangular_after (v i).H (v i).i b (prev i)
  have heq := Wire.Skinny.gateStep_eq (job (v i).H (v i).i)
    (physicalArity (v i).H (v i).i) (physicalStride (v i).H (v i).i) (k i)
    (gateSheet v b prev i) hrect
  show List.ofFn (fun u : Fin (v i).count => cellOutput v b prev k ⟨i, u⟩) = _
  rw [records, after_append (v i).H (v i).i b (prev i) (k i)]
  congr 1
  funext u
  have h2 := congrFun (heq
      ((finProdFinEquiv (m := (v i).batch.span) (n := (v i).batch.S)).symm u).1
      (prime (v i).parameter (v i).i) b)
    ((finProdFinEquiv (m := (v i).batch.span) (n := (v i).batch.S)).symm u).2
  have hcell : cellOutput v b prev k ⟨i, u⟩ =
      AstraSolve.route
        (AstraSolve.Setup.context (prime (v i).parameter (v i).i)
          (NativeAstraChart.Layout.m (job (v i).H (v i).i))).1.1
        (Wire.batch (job (v i).H (v i).i) (physicalArity (v i).H (v i).i)).thin
        b ((Wire.batch (job (v i).H (v i).i) (physicalArity (v i).H (v i).i)).swaps.Q (k i))
        (gateSheet v b prev i ((finProdFinEquiv (m := (v i).batch.span)
          (n := (v i).batch.S)).symm u).1)
        ((finProdFinEquiv (m := (v i).batch.span) (n := (v i).batch.S)).symm u).2 := rfl
  rw [hcell, ← h2]
  rfl

theorem stream_cellInput_eq (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) (i : I) :
    stream (cellInput v b prev k) i = gateInputs v b prev k i := rfl

/-- One gate step over all rows, for all cases simultaneously: from
`((tally m, tally p, tally thin), gateInputs i)` to the `records` of the
sheet after the step, as a `Fast` task in `Case.R` with volume
`Case.count`. -/
theorem gate_rows_fast (v : I → Case) (b : Bool)
    (prev : (i : I) → List (Slot (v i).H (v i).i))
    (k : (i : I) → Slot (v i).H (v i).i) :
    Fast (Case.R ∘ v) (Case.count ∘ v)
      (fun i => ((tally (v i).batch.m, tally (v i).p, tally (v i).batch.thin),
        gateInputs v b prev k i))
      (fun i => records (v i).batch
        (after (v i).H (v i).i b (prev i ++ [k i]))) := by
  have hfleet := Batch.fast_stream_of_perCell
    (I := I) (R := Case.R ∘ v) (len := Case.count ∘ v)
    (x := fun i => (tally (v i).batch.m, tally (v i).p, tally (v i).batch.thin))
    (y := cellInput v b prev k) (z := cellOutput v b prev k)
    (header_dom v)
    (cell_task v b prev k)
  exact hfleet.eq (fun i => stream_cellOutput_eq v b prev k i)

#print axioms gate_rows_fast
#print axioms cell_task
#print axioms stream_cellOutput_eq

end
end AdaptiveTape.NativeFourier.ThinRun.GateRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
