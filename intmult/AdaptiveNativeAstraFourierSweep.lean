/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierCalls
import AdaptiveNativeAstraFourierSync

/-! A query-major predictor sweep. The immutable current bank x is used
for every q; only a single accumulator is updated in the inner loop. -/
namespace AdaptiveTape.NativeFourier.Batch
noncomputable section
set_option maxHeartbeats 1000000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)

/-- The q-th synchronized program output assembled by the same ordinal
shuffle as the bank input. -/
def answer (x : Fin n → ZMod p) (s q : ℕ) := B.push hn (B.response hn s q x)

/-- Update a fresh zero accumulator in query order, keeping x fixed. -/
def tick (x : Fin n → ZMod p) (s : ℕ) :=
  (List.range (B.m+1)).foldl (fun y q => y + B.answer hn x s q) 0

/-- A prefix of the global run, used also to identify the actual call
input at stage s. -/
def progress (x : Fin n → ZMod p) (s : ℕ) :=
  (List.range s).foldl (B.tick hn) x

/-- Global prediction by iterating the actual program response. -/
def sweep (x : Fin n → ZMod p) := B.progress hn x B.stages

theorem pull_tick (x : Fin n → ZMod p) (s : ℕ) (i : Fin B.R) :
    B.pull hn (B.tick hn x s) i = Pencil.stage (B.pencil p i) B.swaps 0 s (B.pull hn x i) := by
  have aux (k : ℕ) :
      B.pull hn ((List.range k).foldl (fun y q => y + B.answer hn x s q) 0) i =
        ∑ q ∈ Finset.range k, B.response hn s q x i := by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Finset.sum_range_succ]
      exact congrArg₂ (· + ·) ih (B.pull_push hn (B.response hn s k x) i)
  exact (aux _).trans (B.responses_eq hn s x i)

theorem progress_succ (x : Fin n → ZMod p) (s : ℕ) :
    B.progress hn x (s+1) = B.tick hn (B.progress hn x s) s := by
  simp only [progress,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem pull_progress (x : Fin n → ZMod p) (s : ℕ) (i : Fin B.R) :
    B.pull hn (B.progress hn x s) i =
      ((List.range s).map (Pencil.stage (B.pencil p i) B.swaps 0)).reverse.prod (B.pull hn x i) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    erw [progress_succ,pull_tick,ih,List.range_succ,List.map_append,List.reverse_append,List.prod_append]
    erw [List.map_singleton,List.reverse_singleton,List.prod_singleton,Module.End.mul_apply]

theorem sweep_eq (x : Fin n → ZMod p) : B.sweep hn x = B.predict hn x := by
  apply B.ext_block hn
  intro i r
  unfold block sweep
  rw [pull_progress,pull_predict,B.stages_eq p i]
  rfl

theorem T_sweep_map {K : Type} [Field K] (two : (2 : ZMod p) ≠ 0) (ι : ZMod p →+* K)
    (x : Fin n → ZMod p) (j : B.Freq) (i : Fin B.R) :
    B.T hn j (ι ∘ B.sweep hn x) i = (eigen (B.swaps.sign j.2) i : K) * B.T hn j (ι ∘ x) i := by
  rw [sweep_eq,T_predict_map _ _ two]

#print axioms pull_tick
#print axioms sweep_eq
#print axioms T_sweep_map
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
