/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRibbon

/-! Execute an actual variable-length fold. The trace is concatenation
in visit order. No multiplicity on recursive calls is hidden in a local
constant or in the arity-polynomial price. -/
namespace AdaptiveTape.NativeSite.AstraMint.Ribbon
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeAstraChart InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 500000
variable {I J X Y : Type} [Codec X] [Codec Y]
  {E : I → ℕ} {F D : J → ℕ} {k : I → X} {x y : I → Y} {t : I → List Packet}

private theorem total {f : I → ℕ} {c : ℕ} {l : List I} (h : ∀ i ∈ l, f i ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (h i List.mem_cons_self)

theorem roll (h : Ribbon E (fun i => (k i,x i)) y t)
    (p : J → OpenFold.Path x y) (hd : ∀ j i, i ∈ (p j).schedule → E i ≤ D j)
    (hl : NativeAstraChart.Fits F (fun j => (p j).schedule.length*(D j+1)))
    (hy : NativeAstraChart.Fits F (fun j => size (p j).finish)) :
    Ribbon F (fun j => ((p j).schedule.map k,(p j).start)) (fun j => (p j).finish)
      (fun j => (p j).schedule.flatMap t) := by
  obtain ⟨s,hs,hc⟩ := h.term
  have b : NativeAstraChart.Fits E (OpenFold.bill s) := by
    refine (((h.start.add hc).succ).scale 100).mono ?_
    intro i; unfold OpenFold.bill; rw [size_prod]; dsimp; omega
  obtain ⟨K,hK⟩ := b
  have sums : NativeAstraChart.Fits F (fun j => ((p j).schedule.map (OpenFold.bill s)).sum) := by
    refine (hl.scale K).mono ?_
    intro j; rw [Nat.mul_left_comm]
    exact total (fun i hi => (hK i).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hd j i hi))))
  have hb : NativeAstraChart.Fits F (fun j => OpenFold.budget s (p j).schedule (p j).finish) :=
    ((NativeAstraChart.Fits.const _ 10).add hy).add sums
  let a := OpenFold.foldStage s
  let r : FrameStage J (fun j => send ((p j).schedule.map k,(p j).start)) (fun j => send (p j).finish) :=
    ⟨a.cmd,a.calls ∘ p,a.work ∘ p,a.cells ∘ p,a.stack ∘ p,fun j => a.run (p j)⟩
  refine ⟨hb.succ.mono ?_,hy,r,?_,(hb.scale 50).mono (fun j => (OpenFold.cost s (p j)).le)⟩
  · intro j; rw [size_prod]; exact Nat.succ_le_succ (OpenFold.size_bound s (p j).valid)
  · intro j; change (p j).schedule.flatMap s.calls = _; rw [funext hs]

#print axioms roll
end
end AdaptiveTape.NativeSite.AstraMint.Ribbon
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
