/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingAct

/-! Reverse Horner on *the actual marks*, including a prefix invariant
that certifies the reached carry for all integer inputs. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic
noncomputable section
set_option maxHeartbeats 500000

variable {k n : ℕ}

def state (m b : ℕ) (a : Record k) : Carry := (Dusk.mark a,compact m b)

theorem state_size (m b : ℕ) (a : Record k) : size (state m b a) = 384*k+2*m+31 := by
  rw [state,size_prod]; dsimp only
  rw [hermiteFraction_size,record_size]
  have := compact_width m b
  omega

theorem act_state (m b : ℕ) (a x : Record k) :
    act (Dusk.mark x) (state m b a) = state m b (walshGrainMulAdd (compact m b) a x) := by
  simp only [act,state,walshGrainMulAdd_mark]

private theorem certified (m b : ℕ) (a : Record k) (f : Fin n → Record k) (l : List (Fin n)) :
    let ds := l.map (fun i => Dusk.mark (f i))
    let g := (k,m)
    ValidStages (fits g) act ds (state m b a) ∧
      StageBudget (fun _ _ => arena g) (arena g) act ds (state m b a) ∧
      StageBudget (fun _ _ => clock g) (clock g) act ds (state m b a) := by
  have room (a : Record k) : size (state m b a) ≤ arena (k,m) := by
    rw [state_size]; unfold arena; dsimp; omega
  have time (a : Record k) : size (state m b a) ≤ clock (k,m) :=
    (room a).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  induction l generalizing a with
  | nil => exact ⟨trivial,room a,time a⟩
  | cons i l ih =>
    simp only [List.map_cons, ValidStages, StageBudget,act_state]
    obtain ⟨v,r,t⟩ := ih (walshGrainMulAdd (compact m b) a (f i))
    exact ⟨⟨⟨record_size _ _,record_size _ _,compact_width m b⟩,v⟩,
      ⟨room a,by omega,r⟩,⟨time a,by omega,t⟩⟩

theorem stream_output (m b : ℕ) (a : Record k) (f : Fin n → Record k) (l : List (Fin n)) :
    runStages act (l.map (fun i => Dusk.mark (f i))) (state m b a) =
      state m b (l.foldl (fun x i => walshGrainMulAdd (compact m b) x (f i)) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,runStages,act_state,List.foldl_cons,ih]

structure Row where
  k : ℕ
  n : ℕ
  m : ℕ
  b : ℕ
  f : Fin n → Record k

namespace Row
variable (r : Row)

def words := List.ofFn fun i => Dusk.mark (r.f i)
def register := state r.m r.b (0 : Record r.k)
def answer := go (compact r.m r.b) r.f (List.finRange r.n)
def dataSize := r.n*(384*r.k+24)+1

private theorem list_size (xs : List (Fin r.n)) : size (xs.map (fun i => Dusk.mark (r.f i))) = xs.length*(384*r.k+24)+1 := by
    induction xs with
    | nil => simp [size_nil]
    | cons i xs ih =>
      rw [List.map_cons,size_cons,record_size,ih,List.length_cons,Nat.succ_mul xs.length]; omega

theorem words_size : size r.words = r.dataSize := by
  rw [words,List.ofFn_eq_map,list_size,List.length_finRange]; rfl

theorem reverse_eq : r.words.reverse = (List.finRange r.n).reverse.map (fun i => Dusk.mark (r.f i)) := by
  rw [words,List.ofFn_eq_map,List.map_reverse]

theorem reverse_size : size r.words.reverse = r.dataSize := by
  rw [reverse_eq,list_size,List.length_reverse,List.length_finRange]; rfl

theorem fold_task :
    BoundedTask (fun r : Row => (clock (r.k,r.m)+1)*r.n + r.dataSize)
      (fun r => arena (r.k,r.m) + r.dataSize)
      (fun r => send (r.words.reverse,r.register)) (fun r => send (state r.m r.b r.answer)) := by
  let index (r : Row) : {p : G × ℕ × ℕ × List Dusk.Pair × Carry //
      ValidStages (fits p.1) act p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun _ _ => arena p.1) p.2.2.1 act p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun _ _ => clock p.1) p.2.1 act p.2.2.2.1 p.2.2.2.2} :=
    ⟨((r.k,r.m), clock (r.k,r.m),arena (r.k,r.m),r.words.reverse,r.register),by
      dsimp only; rw [reverse_eq]; exact certified r.m r.b 0 r.f _⟩
  have run := (runStages_bounded_separate fits act (fun g _ _ => clock g) (fun g _ _ => arena g) act_task).on index
  refine run.conform ?_ ?_ (fun _ => rfl) ?_
  · intro r; dsimp only [index]; rw [reverse_size,List.length_reverse,words,List.length_ofFn]
  · intro r; dsimp only [index]; rw [reverse_size]
  · intro r; dsimp only [index]; rw [reverse_eq]; exact congrArg send (stream_output r.m r.b 0 r.f _)

#print axioms fold_task
#print axioms stream_output
end Row
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
