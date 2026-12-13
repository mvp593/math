/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeRectangles
import AdaptiveWalshChargedFlatRow
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! Runtime-radix digits, most significant first, for the exact Walsh
letter, label and cut-pattern order. Both width and radix vary on tape. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Digits
open OAI.Computability.IntegerMultiplication Code Bits Staff
open OAI.LinearAlgebra.FiniteFourier
open private walshCutIndex from AdaptiveWalshRectangleIncidence
set_option maxHeartbeats 600000

abbrev State := Tally × List Tally

def push (x : Tally × State) : State :=
  let z := Staff.quot (x.2.1,x.1)
  (z.1,z.2 :: x.2.2)

@[local fun_prop] theorem push_poly : Poly push := by unfold push; dsimp only; fun_prop

private theorem push_cost (q : Tally) (s : State) : size (push (q,s)) ≤ 2 * size q + size s := by
  obtain ⟨n,r⟩ := s
  rw [← recover_tally q,← recover_tally n]
  simp only [push,Staff.quot_r,size_prod,size_tally,tally_length,size_cons]
  have h : n.length % q.length ≤ q.length + n.length - n.length / q.length := by
    by_cases hz : q.length = 0
    · simp [hz]
    have := Nat.mod_lt n.length (Nat.pos_of_ne_zero hz)
    have := Nat.div_le_self n.length q.length
    omega
  have := Nat.div_le_self n.length q.length
  omega

def unpack (x : Tally × Tally × Tally) :=
  ((fun y => push (x.2.1,y))^[x.1.length] (x.2.2,[])).2

@[local fun_prop] theorem unpack_poly : Poly unpack :=
  ((show Poly (fun x : Tally × Tally × Tally => (x.1,x.2.1,x.2.2,([] : List Tally))) by fun_prop).compose
    (Poly.bounder push push_poly 2 push_cost)).sndCompose

private theorem unpack_aux (q n : ℕ) (u : Fin n → Fin q) (r : List Tally) :
    ((fun y => push (tally q,y))^[n] (tally (walshTupleIndex q n u).val,r)).2 =
      List.ofFn (fun i => tally (u i).val) ++ r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    let v i := u (Fin.castSucc i)
    have hl := (u (Fin.last n)).isLt
    have hq : 0 < q := by omega
    have h : push (tally q,(tally (walshTupleIndex q (n+1) u).val,r)) =
        (tally (walshTupleIndex q n v).val,tally (u (Fin.last n)).val :: r) := by
      simp only [push,Staff.quot_r,walshTupleIndex_succ_val,Nat.add_mul_div_left _ _ hq,
        Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,zero_add,v]
    rw [Function.iterate_succ_apply,h,ih,List.ofFn_succ_last (f := fun i => tally (u i).val),List.append_assoc]
    rfl

theorem unpack_eq (q n : ℕ) (u : Fin n → Fin q) :
    unpack (tally n,tally q,tally (walshTupleIndex q n u).val) = List.ofFn (fun i => tally (u i).val) := by
  simp only [unpack,tally_length,unpack_aux,List.append_nil]

def bit (t : Tally) := Iter.small (([] : Tally),t)
@[local fun_prop] theorem bit_poly : Poly bit := by exact (show Easy bit by unfold bit; fun_prop).poly

def letter (x : Tally × Tally) : Word := (unpack (x.1,tally 2,x.2)).map bit
@[local fun_prop] theorem letter_poly : Poly letter :=
  (show Poly (fun x : Tally × Tally => unpack (x.1,tally 2,x.2)) by fun_prop).compose (Poly.maps _ bit_poly)

theorem letter_eq {b : ℕ} (w : BitLetter b) :
    letter (tally b,tally (walshLetterIndex b w).val) = List.ofFn w := by
  change (unpack (tally b,tally 2,tally (walshTupleIndex 2 b (fun i => finTwoEquiv.symm (w i))).val)).map bit = _
  rw [unpack_eq,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change bit (tally (finTwoEquiv.symm (w i)).val) = w i
  cases w i <;> rfl

abbrev Label := List Word
abbrev Cuts := List Tally

def encode {L b : ℕ} (w : BitLabel L b) : Label := List.ofFn (fun i => List.ofFn (w i))
def cut {b : ℕ} (x : Option (Fin b)) := tally ((finSuccEquiv b).symm x).val
def pattern {L b : ℕ} (c : BitCuts L b) : Cuts := List.ofFn (fun i => cut (c i))

abbrev Chart := Tally × Tally × Tally

def decode (x : Chart × Tally) : Label :=
  polyPush letter (x.1.2.1,unpack (x.1.1,x.1.2.2,x.2))

@[local fun_prop] theorem decode_poly : Poly decode :=
  (show Poly (fun x : Chart × Tally => (x.1.2.1,unpack (x.1.1,x.1.2.2,x.2))) by fun_prop).compose
    (Poly.push [] [] letter_poly)

def chart (L b : ℕ) : Chart := (tally L,tally b,tally (2^b))

theorem decode_eq {L b : ℕ} (v : BitLabel L b) :
    decode (chart L b,tally (walshLabelIndex L b v).val) = encode v := by
  change polyPush letter (tally b,unpack (tally L,tally (2^b),
    tally (walshTupleIndex (2^b) L (fun i => walshLetterIndex b (v i))).val)) = _
  simp only [unpack_eq,polyPush,List.map_ofFn,Function.comp_def,letter_eq,encode]

def table (x : Tally × Chart) := polyPush decode (x.2,Iter.lineup x.1)
def alphabet (x : Tally × Tally) := polyPush letter (x.2,Iter.lineup x.1)
def patterns (x : Tally × Tally × Tally) :=
  polyPush (fun u : (Tally × Tally) × Tally => unpack (u.1.1,u.1.2,u.2)) (x.2,Iter.lineup x.1)

theorem table_poly : Poly table :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose (Poly.push default [] decode_poly)
theorem alphabet_poly : Poly alphabet :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose (Poly.push [] [] letter_poly)
theorem patterns_poly : Poly patterns :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push ([],[]) [] (show Poly (fun u : (Tally × Tally) × Tally => unpack (u.1.1,u.1.2,u.2)) by fun_prop))

theorem table_eq (L b : ℕ) : table (tally ((2^b)^L),chart L b) =
    (List.ofFn (walshLabelIndex L b).symm).map encode := by
  simp only [table,polyPush,Iter.lined,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using decode_eq ((walshLabelIndex L b).symm i)

theorem alphabet_eq (b : ℕ) : alphabet (tally (2^b),tally b) =
    (List.ofFn (walshLetterIndex b).symm).map (fun x => List.ofFn x) := by
  simp only [alphabet,polyPush,Iter.lined,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using letter_eq ((walshLetterIndex b).symm i)

theorem patterns_eq (L b : ℕ) : patterns (tally ((b+1)^L),tally L,tally (b+1)) =
    (List.ofFn (walshCutIndex L b)).map pattern := by
  simp only [patterns,polyPush,Iter.lined,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have h := unpack_eq (b+1) L ((walshTupleIndex (b+1) L).symm i)
  simpa only [Function.comp_def,Equiv.apply_symm_apply,pattern,cut,walshCutIndex,Equiv.trans_apply,
    Equiv.piCongrRight_apply,Pi.map_apply,Equiv.symm_apply_apply] using h

#print axioms unpack_poly
#print axioms table_eq
#print axioms alphabet_eq
#print axioms patterns_eq
end AdaptiveTape.SharedExecution.AstraPredict.Digits
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
