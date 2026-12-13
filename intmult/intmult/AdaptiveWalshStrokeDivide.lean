/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRound

namespace AdaptiveTape.SharedExecution.AstraPredict.Mac
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 510000
abbrev DivideIn := Tally × Tally × Word × Grid.S

def divideArgs (p : DivideIn) : CoefficientDivisionInput :=
  (p.1,p.2.2.1,(cutLists (p.2.1,p.2.2.2.2)).2)

theorem shiftDivide_task : BoundedTask
    (fun p : DivideIn => 40*((size p+1)*(p.2.2.1.length+1)))
    (fun p => 40*(size p+1)) send (fun p => send (shiftDivide p)) := by
  have cut : Easy (fun p : DivideIn => cutLists (p.2.1,p.2.2.2.2)) := easy_cut (by fun_prop)
  have args : Easy (fun p : DivideIn => (p.2.2.2.1,divideArgs p)) :=
    Easy.snd.sndCompose.sndCompose.fstCompose.pair
      (Easy.fst.pair (Easy.snd.sndCompose.fstCompose.pair cut.sndCompose))
  have div := (streamingCoefficientQuotient_bounded.on divideArgs).right (fun p => send p.2.2.2.1)
  refine ((BoundedTask.of_time args).compose div).mono ?_ ?_ <;> intro p
  all_goals
    have le : size (divideArgs p) ≤ size p := by
      simp only [divideArgs,cutLists,size_prod,size_word,List.length_drop]; omega
    have sign : size p.2.2.2.1 ≤ size p := by simp only [size_prod]; omega
  · change size p + (size p.2.2.2.1 + 32*((size (divideArgs p)+1)*(p.2.2.1.length+1))) ≤ _
    have a : (size (divideArgs p)+1)*(p.2.2.1.length+1) ≤ (size p+1)*(p.2.2.1.length+1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
    have b : size p+1 ≤ (size p+1)*(p.2.2.1.length+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · change max (size p+size p) (32*(size (divideArgs p)+1)+size p.2.2.2.1) ≤ _
    omega

#print axioms shiftDivide_task
end
end AdaptiveTape.SharedExecution.AstraPredict.Mac
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
