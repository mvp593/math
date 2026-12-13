/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFrame
import AdaptiveWalshFlexExecute
import AdaptiveWalshVisitZero

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode PhysicalWalshGrid
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film
open private clearList_easy from AdaptiveWalshVisitZero
noncomputable section
set_option maxHeartbeats 390000

/-- Keep the exposed source, building an accumulator with the same record layout. -/
theorem seed {I : Type} (v : I → Frame) (d : Budget) (x : (i : I) → (v i).p.Bank) :
    BoundedTask (fun i => d.scan (v i).p) (fun i => d.scratch (v i).p)
      (fun i => .fork (send (packet v i)) (bank (x i)))
      (fun i => .fork (send (packet v i)) (send (bank (x i),bank (p:=(v i).p) (fun _ => 0)))) := by
  obtain ⟨M,hM⟩ := ready_bound
  let arg i := (send (packet v i),(v i).p.words (x i))
  have sz i : size (arg i) ≤ (M+2)*(d.scratch (v i).p+1) := by
    have h : size (send (packet v i)) ≤ M*(v i).p.volume := hM _ (v i).good _ (v i).legal
    have u := (v i).p.words_le (x i)
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (d.scratch_le _)))
    simp only [arg,size_prod,Nat.add_mul,Nat.mul_succ]; omega
  have e : Easy (fun z : Tree × List Dusk.Pair => (z.1,z.2,z.2.map clearPair)) :=
    Easy.fst.pair (Easy.snd.pair (Easy.snd.compose clearList_easy))
  have start := easyWithin (fun i => d.scratch (v i).p) e arg _ sz
  simp only [arg,clearWords_eq] at start
  exact start.mono (fun _ => min_le_left ..) (fun _ => le_rfl)

#print axioms seed
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
