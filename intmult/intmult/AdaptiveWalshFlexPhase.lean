/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBatch
import AdaptiveWalshFlatAddressSign
import AdaptiveWalshFreeMiddleSigned

/-! Enumerate one complete quadratic sign table, independent of spectators. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot KernelPass Space
open FreeMiddleRoute
open private columnNegative_sign from AdaptiveWalshFreeMiddleSigned
noncomputable section
set_option maxHeartbeats 440000

abbrev Form (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
abbrev FormKey := Tally × (Tally × Tally) × List Word

def formKey {n : ℕ} (h : ℕ) (q : Form n) : FormKey :=
  (tally (n*(2*h)),(tally n,tally (2*h)),walshQuadraticRows q)

def formAt {n h : ℕ} (q : Form n) (x : Addr n h) :=
  decide (freeBridgeSign (fun y => dotProduct y (q.mulVec y)) x ≠ 1)

theorem formAt_eq {n h : ℕ} (q : Form n) (x : Addr n h) :
    (walshTapeQuadraticScalar (walshSignColumns (List.ofFn x),walshQuadraticRows q)).1 = formAt q x := by
  unfold walshTapeQuadraticScalar formAt
  rw [← columnNegative_sign]
  dsimp only
  rw [quadraticAddress_columnNegative]
  cases columnNegative _ x <;> norm_num

private def prepare (z : FormKey × Word) := ((z.1.2.1,z.2.reverse),z.1.2.2)

structure Eval where
  a : ℕ
  h : ℕ
  q : Form (a+1)

def Eval.input (u : Eval) := formKey u.h u.q
def Eval.bits (u : Eval) := (u.a+1)*(2*u.h)
def Eval.sign (u : Eval) (j : ℕ) := formAt u.q (KernelScaleLayout.address u.a u.h j)
def Eval.table (u : Eval) := List.ofFn (fun j : Fin (2^u.bits) => u.sign j.val)
def Eval.fee (C d : ℕ) (u : Eval) := walshFlatSignClock C d (u.a+1) (2*u.h) + 4*(size u.input+1)

private theorem input_length (u : Eval) : u.input.1.length = u.bits := tally_length _

theorem phaseTable : ∃ C d : ℕ, Task (fun u : Eval => 2^u.bits * u.fee C d)
    (fun u => send u.input) (fun u => send u.table) := by
  obtain ⟨C,d,scan⟩ := walshFlatOrdinalSign_bounded.1
  refine ⟨C,d,?_⟩
  let I := (u : Eval) × Fin (2^u.input.1.length)
  let t (u : Eval) := walshFlatSignClock C d (u.a+1) (2*u.h) + 3*(size u.input+1)
  let v (u : Eval) (j : Fin (2^u.input.1.length)) := u.sign j.val
  let row (j : I) := (j.1.input,phrase j.1.input.1.length j.2.val)
  let ix (j : I) : (a h : ℕ) × Fin (2 ^ ((a+1)*(2*h))) × Form (a+1) :=
    ⟨j.1.a,j.1.h,⟨j.2.val,by change j.2.val < 2^j.1.bits; rw [← input_length]; exact j.2.isLt⟩,j.1.q⟩
  let scalar (j : I) := walshTapeQuadraticScalar
    (walshSignColumns (List.ofFn (KernelScaleLayout.address j.1.a j.1.h j.2.val)),walshQuadraticRows j.1.q)
  have read : Task (fun j : I => walshFlatSignClock C d (j.1.a+1) (2*j.1.h))
      (fun j => send (prepare (row j))) (fun j => send (scalar j)) := by
    refine (scan.forget.on ix).conform (fun _ => rfl) ?_ (fun _ => rfl)
    intro j; simp only [row,prepare,input_length]; rfl
  have start := (show Easy prepare by unfold prepare; fun_prop).on row
  have stop := Easy.fst.on scalar
  have body : Task (fun j : I => t j.1) (fun j => send (row j)) (fun j => send (v j.1 j.2)) := by
    have z := (start.compose read).compose stop
    simp only [scalar,formAt_eq] at z
    apply z.bound 5
    intro j
    have le : size j.1.input.1 ≤ size j.1.input := by rw [size_prod j.1.input]; omega
    have len : size (row j) ≤ 2*size j.1.input+1 := by
      unfold row; rw [size_prod]; dsimp only
      rw [size_word,phrase_length]; rw [size_tally] at le; omega
    have ss : size (scalar j) = 7 := by rfl
    change size (row j) + walshFlatSignClock C d (j.1.a+1) (2*j.1.h) + size (scalar j) + 1 ≤ 5*(t j.1+1)
    unfold t; omega
  have z := enumerate Eval.input t v body
  have eq u : List.ofFn (v u) = u.table := by
    apply List.ext_getElem <;> simp [v,Eval.table,input_length]
  simp only [eq,input_length] at z
  exact z.mono (fun u => Nat.mul_le_mul_left _ (by unfold t Eval.fee; omega))

#print axioms phaseTable
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
