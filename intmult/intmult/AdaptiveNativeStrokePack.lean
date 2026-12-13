/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPass

namespace AdaptiveTape.NativeAstraChart.Pass
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
variable {I A C X Y Z : Type} [Codec A] [Codec C] [Codec X] [Codec Y] [Codec Z]
  {E : I → ℕ} {a : I → A} {c : I → C} {x : I → X} {y : I → Y} {z : I → Z}

/-- Apply a local scan without touching the directory or paid slot.
The sizes of both are recovered from the subsequent exchange. -/
theorem packSlot (run : Pass E (fun i => (x i,y i)) z)
    (slot : Fits E (fun i => size (c i,[(a i,z i)]))) :
    Pass E (fun i => (((c i,a i),x i),y i)) (fun i => (c i,[(a i,z i)])) := by
  have held : Fits E (fun i => size (c i,a i)) := by
    refine slot.mono ?_
    intro i
    simp only [size_prod,size_cons,size_nil]; omega
  have start : Fits E (fun i => size (((c i,a i),x i),y i)) := by
    refine (held.add run.counts.1).succ.mono ?_
    intro i; simp only [size_prod]; omega
  have input := easy start (fun u : ((C × A) × X) × Y => (u.1.1,u.1.2,u.2))
    (Easy.fst.fstCompose.pair (Easy.fst.sndCompose.pair Easy.snd))
  have perform : Pass E (fun i => ((c i,a i),x i,y i)) (fun i => ((c i,a i),z i)) :=
    ofTask (BoundedTask.right run (fun i => send (c i,a i)))
      (held.add (Fits.budget E)) ((Fits.budget E).add held)
  have one : Easy (fun v : A × Z => [v]) :=
    (Easy.identity.pair (Easy.const [])).compose Easy.cons
  exact (input.trans perform).post (fun u => (u.1.1,[(u.1.2,u.2)]))
    (Easy.fst.fstCompose.pair ((Easy.fst.sndCompose.pair Easy.snd).compose one))

#print axioms packSlot
end
end AdaptiveTape.NativeAstraChart.Pass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
