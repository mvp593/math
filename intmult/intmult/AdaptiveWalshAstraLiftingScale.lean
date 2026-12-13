/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedShort

/-! Linear restore of the integer compensation. Shift the *pulled signed
magnitude*, resize once and spell. This preserves even overflow semantics. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open AstraPredict.Mac
open private value_fill_false from LongShortMul
open private packedComponents realArgs imagArgs from AdaptiveWalshPackedRational
open private grid_quant component from AdaptiveWalshAstraPredictCongruence
noncomputable section
set_option maxHeartbeats 450000

private def shift (p : Tally × Grid.S) : Grid.S :=
  (p.2.1, fill false p.1 ++ p.2.2)

private theorem shift_easy : Easy shift := by unfold shift; fun_prop

private theorem shift_whole (m : ℕ) (x : Grid.S) :
    Grid.whole (shift (tally m,x)) = Grid.whole x * (2:ℤ)^m := by
  simp [shift,Grid.whole,value_append,value_fill_false]; simp [fill]; ring

private theorem low (x : Grid.S) (w : ℕ) :
    Grid.whole (Grid.truncate0 (tally w,x)) = quant (Grid.whole x) 1 w := by
  rw [← grid_quant]
  change Grid.tag x.1 * (Bits.value (sized w x.2) : ℤ) = _
  rw [sized_low, Grid.whole,value_short,Nat.div_one]

private theorem finish (m w : ℕ) (x a : Grid.S) (ha : Grid.whole a = 0) :
    Grid.whole (Grid.truncate0 (tally w,shift (tally m,x))) =
    Grid.whole (walshRationalMulAdd (tally w,compact (m+1) (2^m),x,a)) := by
  rw [low,shift_whole,component _ (compact_valid ..),ha,zero_mul,add_zero]
  have h : 2^m < (2:ℕ)^(m+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have he : Grid.whole (compact (m+1) (2^m)).1 = (2:ℤ)^m := by
    simp [compact, Grid.whole,Grid.tag,value_phrase h]
  rw [he,tally_length]; rfl

def scale (p : Tally × Dusk.Pair) := Grid.spell (Grid.fit (ruler p.2.1,
  shift (p.1,(Grid.disp p.2).1),shift (p.1,(Grid.disp p.2).2)))

theorem scale_easy : Easy scale := by
  have hh := shift_easy
  unfold scale; fun_prop

theorem scale_mark {w : ℕ} (m : ℕ) (x : Dusk.Grain w) :
    scale (tally m,Dusk.mark x) =
      Dusk.mark (walshGrainMulAdd (compact (m+1) (2^m)) x 0) := by
  have rz : Grid.content (Grid.disp (Dusk.mark (0:Dusk.Grain w))) = 0 := by
    rw [Grid.pullG]
    have h : Grid.focus w 0 := by simp [Grid.focus, Grid.tiny]
    simpa using Grid.recovers 0 h
  have h : ruler (Dusk.mark x).1 = tally (w+1) := by simp [Dusk.mark,ruler,tally]
  simp only [scale,h,Grid.spellG _ (Grid.fit_r _ _),walshGrainMulAdd,packedComponents,realArgs,imagArgs]
  apply congrArg Dusk.mark
  apply congrArg (Grid.wrapMap w)
  exact QuadraticAlgebra.ext (finish _ _ _ _ (congrArg (fun z => z.re) rz))
    (finish _ _ _ _ (congrArg (fun z => z.im) rz))

#print axioms scale_easy
#print axioms scale_mark
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
