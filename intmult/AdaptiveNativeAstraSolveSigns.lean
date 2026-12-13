/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveMint
import AdaptiveWalshTapeQuerySign
import AdaptiveNativeGoodSign

/-! # Per-sign control arithmetic from the generated shift bank

The integer predictor is computed with integer division *before* reduction
in characteristic p. This works even when p divides the factorial used by
the rational recurrence. The unary window is generated from m alone. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLiveFieldStep
open private predictorWindowHeader predictorHalfWord_value from AdaptiveWalshTapePredictorSigns
open private querySign querySign_eq_prod from AdaptiveWalshHermite
set_option maxHeartbeats 1500000

def tryRoot (q : TT) : Tally :=
  let j := () :: q.2
  bif Iter.small (q.1,product (j,j)) then q.2 else j

def sqrtTape (t : Tally) : Tally := (fun a => tryRoot (t,a))^[t.length] []

@[fun_prop] theorem tryRoot_poly : Poly tryRoot := by
  have h := (show Poly (fun q : TT => (q.1,product (() :: q.2,() :: q.2))) by fun_prop).compose
    Iter.small_easy.poly
  exact Poly.choose h Easy.snd.poly (by fun_prop)

@[fun_prop] theorem sqrtTape_poly : Poly sqrtTape := by
  have h := Poly.bounder tryRoot tryRoot_poly 2 (by
    intro t x
    unfold tryRoot; dsimp only
    cases Iter.small (t,product (()::x,()::x)) <;>
      simp only [Bool.cond_true,Bool.cond_false,size_tally,List.length_cons] <;> omega)
  exact (show Poly (fun t : Tally => (t,t,([] : Tally))) by fun_prop).compose h

theorem sqrtTape_eq (n : ℕ) : sqrtTape (tally n) = tally (Nat.sqrt n) := by
  let g (a : Tally) := tryRoot (tally n,a)
  have h (i : ℕ) : g^[i] [] = tally (min i (Nat.sqrt n)) := by
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      by_cases hi : i < n.sqrt
      · have hle : ¬ n < (i+1)*(i+1) := Nat.not_lt.mpr (Nat.le_sqrt.mp hi)
        rw [min_eq_left hi.le,min_eq_left hi]; unfold g tryRoot
        simp only [← tally_succ,Iter.small,product_eq,tally_length,hle,decide_false,Bool.cond_false]
      · have hle : n.sqrt ≤ i := by omega
        rw [min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ _))]
        unfold g tryRoot
        simp only [← tally_succ,Iter.small,product_eq,tally_length,Nat.lt_succ_sqrt,
          decide_true,Bool.cond_true]
  simpa only [sqrtTape,tally_length,min_eq_right (Nat.sqrt_le_self n),g] using h n

def radius (m : ℕ) := Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1

def threshold (t : Tally) :=
  product (tally 4,() :: sqrtTape (product (t,product (tally 6,(dimensions (tally 2,t)).1))))

def checkCount (q : TT) := (Staff.quot (q.1,product (product (q.2,q.2),q.2))).1

@[fun_prop] theorem threshold_poly : Poly threshold := by unfold threshold; fun_prop
@[fun_prop] theorem checkCount_poly : Poly checkCount := by unfold checkCount; fun_prop

theorem threshold_eq (m : ℕ) : threshold (tally m) = tally (4 * radius m) := by
  simp only [threshold,dimensions_eq (by decide : 1 < 2),product_eq,sqrtTape_eq,← tally_succ,radius]

theorem checkCount_eq (r m : ℕ) : checkCount (tally r,tally m) = tally (r/m^3) := by
  rw [checkCount,product_eq,product_eq,← pow_two,← pow_succ,Staff.quot_r]

/-- Decode an integer-valued fraction. Only the exact magnitude quotient
is taken into the finite field. -/
def integralE (q : Header × HermiteFraction) : E :=
  let a := (Carry.nat_div (q.2.1.2,q.2.2)).1
  bif q.2.1.1 then minusE (q.1,[],[a]) else clean (q.1,[a])

@[fun_prop] theorem integralE_poly : Poly integralE := by
  have h := (show Poly (fun q : Header × HermiteFraction => (q.2.1.2,q.2.2)) by
    fun_prop).compose Carry.polyND.fstCompose
  have hs := h.pair (Easy.const ([] : E)).poly |>.compose Poly.cons
  have neg := (Easy.fst.poly.pair ((Easy.const ([] : E)).poly.pair hs)).compose minusE_poly
  have pos := (Easy.fst.poly.pair hs).compose clean_poly
  exact Poly.choose (by fun_prop) neg pos

private theorem frac_mag (q : HermiteFraction) (z : ℤ) (hv : hermiteFractionValid q)
    (he : hermiteFractionValue q = (z : ℚ)) :
    (bif q.1.1 then -((value q.1.2 / value q.2 : ℕ) : ℤ) else
      ((value q.1.2 / value q.2 : ℕ) : ℤ)) = z := by
  change 0 < value q.2 at hv
  have hd : (value q.2 : ℚ) ≠ 0 := by positivity
  have ha : Grid.whole q.1 = z * value q.2 := by
    exact_mod_cast (div_eq_iff hd).mp he
  have hh := congrArg Int.natAbs ha
  simp only [Grid.whole,Grid.tag] at ha hh
  cases ht : q.1.1 <;>
    simp only [ht,Bool.cond_true,Bool.cond_false,neg_one_mul,one_mul,Int.natAbs_neg,
      Int.natAbs_natCast,Int.natAbs_mul] at ha hh ⊢ <;>
    rw [hh,Nat.mul_div_cancel _ hv] <;>
    simp only [hh,Nat.cast_mul,← neg_mul] at ha <;>
    exact mul_right_cancel₀ (by positivity : (value q.2 : ℤ) ≠ 0) ha

def signs {m : ℕ} (σ : Fin m → ZMod 2) := List.ofFn (fun j => σ j == 1)

def predictorInt {m : ℕ} (σ β : Fin m → ZMod 2) : ℤ :=
  let start : ℤ := ((m/2 : ℕ) : ℤ) - 2 * (radius m : ℤ)
  binaryPredictorValue ((start : ZMod 2) - ∑ j, β j) (shiftedCount σ β) start (4*radius m)

def signE (q : Header × Word) : E := integralE (q.1,walshTapeQuerySign q.2)

def predictE (q : (Header × Tally × Word) × Word) : E :=
  integralE (q.1.1,walshPredictorFromWindow (q.1.2.1,q.1.2.2,q.2))

@[fun_prop] theorem signE_poly : Poly signE :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose walshTapeQuerySign_poly)).compose integralE_poly
@[fun_prop] theorem predictE_poly : Poly predictE :=
  ((show Poly (fun q : (Header × Tally × Word) × Word => q.1.1) by fun_prop).pair
    ((show Poly (fun q : (Header × Tally × Word) × Word => (q.1.2.1,q.1.2.2,q.2)) by
      fun_prop).compose walshPredictorFromWindow_poly)).compose integralE_poly

theorem predictorInt_eq {m : ℕ} (σ β : Fin m → ZMod 2) :
    let q := walshPredictorFromWindow (tally (4*radius m),signs σ,signs β)
    hermiteFractionValid q ∧ hermiteFractionValue q = (predictorInt σ β : ℚ) := by
  let start := (predictorWindowHeader (tally (4*radius m),signs σ)).1
  have hstart : Grid.whole start = ((m/2 : ℕ) : ℤ) - 2 * (radius m : ℤ) := by
    unfold start predictorWindowHeader; rw [Grid.plus_v]
    simp only [Grid.whole,Grid.tag,Bool.cond_true,Bool.cond_false,neg_one_mul,one_mul,
      predictorHalfWord_value,ruler_length,signs,List.length_ofFn,tally_length]
    rw [show 4 * radius m / 2 = 2 * radius m by omega]
    simp only [Nat.cast_mul,Nat.cast_ofNat,sub_eq_add_neg]
  have ht := walshPredictorFromSigns_correct start (4*radius m) σ β
  rw [hstart] at ht; exact ht

namespace Present
variable {K : Type} [Field K] {p m : ℕ} [CharP K p] {d : Header} {α : K}
variable (h : Present d p α)
include h

theorem read_integralE (q : HermiteFraction) (z : ℤ) (hv : hermiteFractionValid q)
    (he : hermiteFractionValue q = (z : ℚ)) : read d α (integralE (d,q)) = (z : K) := by
  have hq := (Carry.division_rules q.1.2 q.2).1
  have hz := frac_mag q z hv he
  unfold integralE; dsimp only
  cases ht : q.1.1 <;> simp only [ht,Bool.cond_true,Bool.cond_false,h.read_minus,read_zero,
    h.read_clean,h.read_const,hq,zero_sub] at hz ⊢ <;> rw [← hz] <;> simp only [Int.cast_neg,Int.cast_natCast]

theorem read_signE (hζ : IsPrimitiveRoot (-1 : K) 2) (σ : Fin m → ZMod 2) :
    read d α (signE (d,signs σ)) = countQueryProduct hζ σ := by
  obtain ⟨hv,he⟩ := walshTapeQuerySign_correct σ
  exact (h.read_integralE _ _ hv he).trans (querySign_eq_prod hζ σ)

theorem read_predictE (σ β : Fin m → ZMod 2) :
    read d α (predictE ((d,tally (4*radius m),signs σ),signs β)) = (predictorInt σ β : K) := by
  obtain ⟨hv,he⟩ := predictorInt_eq σ β
  exact h.read_integralE _ _ hv he
end Present

#print axioms threshold_eq
#print axioms predictE_poly
#print axioms Present.read_signE
#print axioms Present.read_predictE
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
