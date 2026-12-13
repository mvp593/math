/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRibbon
import AdaptiveNativeAstraChartMap

namespace AdaptiveTape.NativeSite.AstraMint.Ribbon
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeAstraChart InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 400000
variable {I J X Y : Type} [Codec X] [Codec Y]
  {E : I → ℕ} {F D : J → ℕ} {x : I → X} {y : I → Y} {t : I → List Packet}

private theorem sumCap {f : I → ℕ} {c : ℕ} {l : List I} (h : ∀ i ∈ l, f i ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (h i List.mem_cons_self)

/-- Execute all branches of one `StageScript.route` in its actual list
order. Local bounds are repeated but child tariffs occur only once. -/
theorem stream (h : Ribbon E x y t) (l : J → List I)
    (hd : ∀ j i, i ∈ l j → E i ≤ D j)
    (hl : NativeAstraChart.Fits F (fun j => (l j).length*(D j+1))) :
    Ribbon F (fun j => (l j).map x) (fun j => (l j).map y) (fun j => (l j).flatMap t) := by
  obtain ⟨s,hs,hc⟩ := h.term
  have b : NativeAstraChart.Fits E (Stream.bill s) :=
    (((h.start.add h.finish).add hc).succ).scale 100
  obtain ⟨K,hK⟩ := b
  have sums : NativeAstraChart.Fits F (fun j => ((l j).map (Stream.bill s)).sum) := by
    refine (hl.scale K).mono ?_
    intro j; rw [Nat.mul_left_comm]
    exact sumCap (fun i hi => (hK i).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hd j i hi))))
  have bound : NativeAstraChart.Fits F (fun j => Stream.budget s (l j)) :=
    (NativeAstraChart.Fits.const _ 10).add sums
  let a := Stream.mapStage s
  let r : FrameStage J (fun j => send ((l j).map x)) (fun j => send ((l j).map y)) :=
    ⟨a.cmd,a.calls ∘ l,a.work ∘ l,a.cells ∘ l,a.stack ∘ l,fun j => a.run (l j)⟩
  refine ⟨bound.mono ?_,bound.mono ?_,r,?_,((NativeAstraChart.Fits.const _ 11).add sums).mono ?_⟩
  · intro j; exact (Nat.le_add_right ..).trans (Stream.budget_bound s (l j))
  · intro j; exact (Nat.le_add_left ..).trans (Stream.budget_bound s (l j))
  · intro j; change (l j).flatMap s.calls = _; rw [funext hs]
  · intro j; exact (Stream.cost s (l j)).le

#print axioms stream
end
end AdaptiveTape.NativeSite.AstraMint.Ribbon
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
