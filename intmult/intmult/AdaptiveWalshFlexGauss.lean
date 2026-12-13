/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshQuadraticPhase
import AdaptiveWalshBoundedAddressRow
import OAI.Computability.IntegerMultiplication.Code.Iter
import OAI.Computability.IntegerMultiplication.Match

/-! Tape implementation of the row operations used by walshCompileXor.
The output width of every row is capped at its old width, even off domain. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Gauss
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot KernelPass KernelColumn
open private xorRows xorRows_apply xorBitColumn rowWord from AdaptiveWalshXorElimination
noncomputable section
set_option maxHeartbeats 460000

abbrev Rows := List Bits.Word
abbrev Op := Tally × Tally

def op {a : ℕ} (g : Fin a × Fin a) : Op := (tally g.1.val,tally g.2.val)
def eqb (z : Tally × Tally) := decide (z.1.length = z.2.length)
@[fun_prop] theorem eqb_poly : Poly eqb := Iter.linked.poly

def plus (z : Bool × Bool) := z.1 ^^ z.2

def add (p : Bits.Word × Bits.Word) := (lock plus false false p).take p.1.length
@[fun_prop] theorem add_poly : Poly add := by
  have e := easy_lock plus (Easy.finite _) false false
  have t := (easy_cut ((Easy.fst.compose (Easy.ruler Easy.identity)).pair e)).fstCompose
  unfold add
  simpa only [cutLists,ruler_length,id_eq] using t.poly

@[fun_prop] theorem pick_poly {X : Type} [Codec X] (x : X) : Poly (Iter.pick x) := (Iter.facile x).poly

def changeRow (p : (Rows × Op) × Tally) :=
  let r := Iter.pick [] (p.1.1,p.2)
  bif eqb p.1.2 then r else bif eqb (p.2,p.1.2.1) then add (r,Iter.pick [] (p.1.1,p.1.2.2)) else r

@[fun_prop] theorem changeRow_poly : Poly changeRow := by
  unfold changeRow; dsimp only; fun_prop

def numbers (x : Rows) := Iter.lineup (ruler x)
@[fun_prop] theorem numbers_poly : Poly numbers := (Easy.ruler Easy.identity).poly.compose Iter.poly_line

def update (p : Rows × Op) := polyPush changeRow (p,numbers p.1)
@[fun_prop] theorem update_poly : Poly update :=
  (Poly.identity.pair (Easy.fst.poly.compose numbers_poly)).compose (Poly.push default default changeRow_poly)

theorem nums {a : ℕ} (f : Fin a → Bits.Word) : numbers (List.ofFn f) = List.ofFn (fun i : Fin a => tally i.val) := by
  unfold numbers
  rw [← recover_tally (ruler _),ruler_length,List.length_ofFn,Iter.lined]

theorem update_size (m : Rows) (g : Op) : size (update (m,g)) ≤ size m := by
  rw [eq_ofFn_getD m]
  simp only [update,polyPush,nums,List.map_ofFn,size_ofFn_bank,Function.comp_apply]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  simp only [changeRow,Iter.entry]
  cases eqb g <;> cases eqb (tally i.val,g.1) <;> simp only [Bool.cond_true,Bool.cond_false] <;> try exact le_rfl
  simp only [add,size_word,List.length_take]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left ..)) _

private theorem plus_char (x y : ZMod 2) : plus (x == 1,y == 1) = (x+y == 1) := by decide +revert

private theorem add_row {a : ℕ} (x y : Fin a → ZMod 2) :
    add (List.ofFn (fun j => x j == 1),List.ofFn (fun j => y j == 1)) =
    List.ofFn (fun j => x j+y j == 1) := by
  simp only [add,lock,List.ofFn_eq_map,fair,List.map_map,Function.comp_def,plus_char,
    List.length_map,List.length_finRange]
  exact List.take_of_length_le (by simp)

theorem update_eq {a : ℕ} (M : BinaryMatrix a) (g : Fin a × Fin a) :
    update (walshQuadraticRows M,op g) = walshQuadraticRows (xorRows M g) := by
  simp only [update,polyPush,walshQuadraticRows,nums,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  simp only [changeRow,op,eqb,tally_length,Iter.entry,Fin.val_inj,xorRows_apply,xorBitColumn]
  by_cases he : g.1 = g.2
  · simp [he]
  by_cases hi : i = g.1
  · simp only [he,hi,decide_false,Bool.cond_false,decide_true,Bool.cond_true,ne_eq,not_false_eq_true,
      and_self,ite_true]
    exact add_row _ _
  · simp [he,hi]

#print axioms update_size
#print axioms update_poly
#print axioms update_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Gauss
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
