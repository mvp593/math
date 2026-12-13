/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedRational
import AdaptiveWalshGeneratedNodeIdentity

/-! Rounding and wrap are extensional in the *rational* coefficient.
Includes the signed zero case and requires no accuracy/headroom hypothesis. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Mac
open OAI.Computability.IntegerMultiplication Code Bits
open private quotient_floor roundArgs combinedNumerator combinedNumerator_whole from AdaptiveWalshRationalRecord
open private packedComponents realArgs imagArgs from AdaptiveWalshPackedRational
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 600000

def quant (n : ℤ) (d w : ℕ) := n.sign * ((n.natAbs / d % 2^w : ℕ) : ℤ)

private theorem grid_quant (x : Grid.S) (d w : ℕ) :
    Grid.whole (x.1, short w (value x.2 / d)) = quant (Grid.whole x) d w := by
  unfold quant
  rw [Grid.normal]
  by_cases z : value x.2 = 0
  · simp [Grid.whole,value_short,z]
  have h : (0:ℤ) < value x.2 := by omega
  have e : (Grid.whole x).sign = Grid.tag x.1 := by
    rw [Grid.whole,Int.sign_mul,Int.sign_eq_one_of_pos h,mul_one]
    cases x.1 <;> rfl
  rw [e,Grid.whole,value_short]

private theorem component (r : Tally) {q : HermiteFraction} (v : hermiteFractionValid q) (x a : Grid.S) :
    Grid.whole (walshRationalMulAdd (r,q,x,a)) =
      quant (Grid.whole x * Grid.whole q.1 + Grid.whole a * value q.2) (value q.2) r.length := by
  rw [walshRationalMulAdd,quotient_floor (roundArgs (r,q,x,a)) v]
  change Grid.whole ((combinedNumerator (r,q,x,a)).1,short r.length (value (combinedNumerator (r,q,x,a)).2 / value q.2)) = _
  rw [grid_quant,combinedNumerator_whole]

private theorem quant_congr (n m : ℤ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) (w : ℕ)
    (h : n * (e:ℤ) = m * (d:ℤ)) : quant n d w = quant m e w := by
  have s := congrArg Int.sign h
  rw [Int.sign_mul,Int.sign_mul,Int.sign_eq_one_of_pos (by omega : (0:ℤ)<e),
    Int.sign_eq_one_of_pos (by omega : (0:ℤ)<d),mul_one,mul_one] at s
  have eq := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at eq
  have y : n.natAbs / d = m.natAbs / e := by
    rw [← Nat.mul_div_mul_right _ _ he,eq,Nat.mul_comm d e,Nat.mul_div_mul_right _ _ hd]
  rw [quant,quant,s,y]

theorem component_congr {q t : HermiteFraction} (hq : hermiteFractionValid q) (ht : hermiteFractionValid t)
    (h : hermiteFractionValue q = hermiteFractionValue t) (r : Tally) (x a : Grid.S) :
    Grid.whole (walshRationalMulAdd (r,q,x,a)) = Grid.whole (walshRationalMulAdd (r,t,x,a)) := by
  unfold hermiteFractionValue at h
  unfold hermiteFractionValid at hq ht
  have eq : Grid.whole q.1 * (value t.2:ℤ) = Grid.whole t.1 * (value q.2:ℤ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  rw [component _ hq,component _ ht]
  apply quant_congr _ _ hq ht
  rw [add_mul,add_mul,mul_assoc,eq]
  ring

theorem congruence {q t : HermiteFraction} (hq : hermiteFractionValid q) (ht : hermiteFractionValid t)
    (h : hermiteFractionValue q = hermiteFractionValue t) {w : ℕ} (x a : Dusk.Grain w) :
    walshGrainMulAdd q x a = walshGrainMulAdd t x a := by
  apply congrArg (Grid.wrapMap w)
  simp only [Grid.content,packedComponents,realArgs,imagArgs,component_congr hq ht h]

theorem substitute {q : HermiteFraction} {t : ℚ} (hq : hermiteFractionValid q)
    (h : hermiteFractionValue q = t) {w : ℕ} (x a : Dusk.Grain w) :
    walshGrainMulAdd q x a = walshGrainMulAdd (exactFraction t) x a :=
  congruence hq (exactFraction_spec t).2 (h.trans (exactFraction_spec t).1.symm) x a

#print axioms component_congr
#print axioms congruence
#print axioms substitute
end
end AdaptiveTape.SharedExecution.AstraPredict.Mac
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
