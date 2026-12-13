/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictRadix
import OAI.Computability.IntegerMultiplication.Carry.Square
import OAI.Computability.IntegerMultiplication.Packed.Mixture

/-! A single tape evaluation suffices for all d+1 signed coefficients.
All the large powers of two are binary words, never unary rulers. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Radix
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open private predictorTapeFund_value from AdaptiveWalshTapePredictor
open private shift_ from OAI.Computability.IntegerMultiplication.Grid.Signs
noncomputable section
set_option maxHeartbeats 600000

def offset (x : Tally × Tally) := (x.2.map fun _ => Carry.flash x.1).flatten
@[local fun_prop] theorem offset_poly : Poly offset :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Carry.easy_flash.poly)).compose
    ((Packed.chamber (X := Word)).compose Easy.flatten.poly)

theorem offset_value (h n : ℕ) :
    value (offset (tally h,tally n)) = pack (2^(h+1)) n (fun _ => 2^h) := by
  induction n with
  | zero => simp [offset,pack,tally]
  | succ n ih =>
    rw [pack_succ]
    rw [show tally (n+1) = () :: tally n by simp [tally,List.replicate_succ]]
    change value (Carry.flash (tally h) ++ offset (tally h,tally n)) = _
    rw [value_append,ih,Carry.flash_v,tally_length]
    simp [Carry.flash,fill]

abbrev Radices := Grid.S × Tally × Tally

def evalBiased (x : Radices) :=
  let z := Grid.plus ((false,Carry.flash (x.2.2 ++ [()])),Grid.neg x.1)
  let out := walshPredictorTape ((z,x.2.1),false)
  (Grid.plus (out.1,(false,offset (x.2.2,x.2.1 ++ [()])))).2

@[local fun_prop] theorem evalBiased_poly : Poly evalBiased := by
  have z : Easy (fun x : Radices => ((Grid.plus ((false,Carry.flash (x.2.2 ++ [()])),Grid.neg x.1),x.2.1),false)) := by fun_prop
  have a := (z.poly.compose walshPredictorTape_poly).compose Easy.fst.poly
  have b : Poly (fun x : Radices => (false,offset (x.2.2,x.2.1 ++ [()]))) := by fun_prop
  exact (a.pair b).compose (Grid.easy_plus.compose Easy.snd).poly

private theorem succ_tally (n : ℕ) : tally n ++ [()] = tally (n+1) := by simp [tally,List.replicate_add]
private theorem positive_grid (w : Word) : Grid.whole (false,w) = (value w : ℤ) := by
  simp [Grid.whole,Grid.tag]
private theorem tape_val (x : Grid.S) (d : ℕ) :
    Grid.whole (walshPredictorTape ((x,tally d),false)).1 =
      (walshPredictorNumeratorScan (Grid.whole x) d).2 :=
  congrArg Prod.snd (predictorTapeFund_value x d).2.2.2

theorem evalBiased_value (s : Grid.S) (h d : ℕ)
    (b : ∀ j, |(binaryPredictorNumerator (Grid.whole s) d).coeff j| < (2:ℤ)^h) :
    value (evalBiased (s,tally d,tally h)) =
      pack (2^(h+1)) (d+1) (biased (binaryPredictorNumerator (Grid.whole s) d) h) := by
  unfold evalBiased
  dsimp only
  rw [← Grid.normal,Grid.plus_v,tape_val,Grid.plus_v,Grid.neg_r,positive_grid,positive_grid,
    succ_tally,succ_tally,Carry.flash_v,tally_length,offset_value,← sub_eq_add_neg,eval_scan,
    (decode (binaryPredictorNumerator_degree ..) b).1]
  simp

abbrev Pin := (Word × Tally) × Tally

def takeDigit (x : Pin) : HermiteFraction :=
  (Grid.plus ((false,resize (x.1.2 ++ [()], (cutLists (x.2,x.1.1)).2)),(true,Carry.flash x.1.2)),[true])
@[local fun_prop] theorem takeDigit_poly : Poly takeDigit := by
  have c : Easy (fun x : Pin => (cutLists (x.2,x.1.1)).2) := (easy_cut (g := fun x : Pin => (x.2,x.1.1)) (by fun_prop)).compose Easy.snd
  have r := easy_resize ((show Easy (fun x : Pin => x.1.2 ++ [()]) from by fun_prop).pair c)
  exact ((((Easy.const false).pair r).pair (show Easy (fun x : Pin => (true,Carry.flash x.1.2)) by fun_prop)).compose Grid.easy_plus |>.pair (Easy.const [true])).poly

theorem takeDigit_value (w : Word) (h j : ℕ) :
    Grid.whole (takeDigit ((w,tally h),tally ((h+1)*j))).1 =
      ((value w / (2^(h+1))^j % 2^(h+1) : ℕ) : ℤ) - 2^h := by
  simp only [takeDigit,Grid.plus_v,positive_grid,succ_tally,cutLists,tally_length]
  rw [← sized,sized_low,shift_,pow_mul]
  simp [Grid.whole,Grid.tag,sub_eq_add_neg]

def span (x : Tally × Tally) := (x.2.map fun _ => x.1 ++ [()]).flatten
@[local fun_prop] theorem span_poly : Poly span :=
  (show Easy (fun x : Tally × Tally => (x.2,x.1 ++ [()])) from by fun_prop).poly.compose
    ((Packed.chamber (X := Tally)).compose Easy.flatten.poly)

theorem span_eq (h j : ℕ) : span (tally h,tally j) = tally ((h+1)*j) := by
  rw [← recover_tally (span _)]
  simp [span,List.map_const',List.length_flatten,Nat.mul_comm]

def pick (x : Pin) := takeDigit (x.1,span (x.1.2,x.2))
@[local fun_prop] theorem pick_poly : Poly pick := by unfold pick; fun_prop

theorem pick_value (s : Grid.S) {m : ℕ} (hs : |Grid.whole s| ≤ (m : ℤ))
    (d j : ℕ) (hj : j ≤ d) :
    let h := width m d
    let w := evalBiased (s,tally d,tally h)
    let out := pick ((w,tally h),tally j)
    hermiteFractionValid out ∧ hermiteFractionValue out =
      ((binaryPredictorNumerator (Grid.whole s) d).coeff j : ℚ) := by
  intro h w out
  have v : Grid.whole out.1 = (binaryPredictorNumerator (Grid.whole s) d).coeff j := by
    simp only [out,pick,span_eq,takeDigit_value,w,h,evalBiased_value _ _ _ (bound hs d)]
    exact (decode (binaryPredictorNumerator_degree ..) (bound hs d)).2 j hj
  have one : value out.2 = 1 := rfl
  simp [hermiteFractionValid,hermiteFractionValue,one,v]

#print axioms pick_poly
#print axioms evalBiased_poly
#print axioms pick_value
end
end AdaptiveTape.SharedExecution.AstraPredict.Radix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
