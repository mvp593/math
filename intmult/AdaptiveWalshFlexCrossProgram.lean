/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIncidence
import AdaptiveWalshChargedPrecision

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tests
open private p queries_eq from AdaptiveWalshSharedPencil
open private query_count shift_count from AdaptiveWalshChargedPrecision
noncomputable section
set_option maxHeartbeats 410000
variable {k : ℕ} {X : Type} {P : X → Parent} {r : Regime X} {f : (i : X) → Rect (P i).k}

theorem labels_le (k : ℕ) : labelWidth k ≤ W k :=
  Nat.le_mul_of_pos_left _ (show 0 < walshShiftCount k by unfold walshShiftCount; positivity)

theorem queries_le (k : ℕ) : p k + 1 ≤ W k := by
  rw [queries_eq]; exact (query_count k).trans (shift_count k)

theorem length_le (u : Rect k) : (program u).length ≤ W k ^ 4 := by
  have v : (Gather.labels k).length ≤ W k := by
    rw [Gather.labels,List.length_map,List.length_finRange]; exact labels_le k
  have len {Y Z : Type} (l : List Y) (m : List Z) : (l.product m).length = l.length*m.length :=
    List.length_product l m
  simp only [program,len,List.length_finRange]
  rw [show W k^4 = W k*(W k*(W k*W k)) by ring]
  exact Nat.mul_le_mul (queries_le k) (Nat.mul_le_mul ((List.length_filter_le ..).trans v)
    (Nat.mul_le_mul ((List.length_filter_le ..).trans v) (shift_count k)))

theorem code_le (z : Cross k) : size (code z) ≤ 4*size (tally (W k))+3 := by
  have a := z.1.isLt.trans_le (queries_le k)
  have b := (label k z.src).isLt.trans_le (labels_le k)
  have c := (label k z.dst).isLt.trans_le (labels_le k)
  have d := z.shift.isLt.trans_le (shift_count k)
  simp only [code,Gather.key,size_prod,size_tally,tally_length]
  omega

def schedule (b : Environment r P) (frame : r.Has (fun i => fixedFrame (f i))) :
    Program r (A:=fun i => Cross (P i).k) (fun i => program (f i)) Code4 where
  tag _ := code
  build := program_has (f:=f) b frame
  small := by
    have w : r.Has (fun i => tally (W (P i).k)) := b.atWidth Mint.batch
    exact ((((Dom.const _ 4).mul w.extent).add (Dom.const _ 3)).map Sigma.fst).mono fun z => code_le z.2

#print axioms length_le
#print axioms schedule
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
