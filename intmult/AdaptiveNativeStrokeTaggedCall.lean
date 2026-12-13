/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSharedRows

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 460000
variable {I J C H X Y T : Type} [Codec C] [Codec H] [Codec X] [Codec Y] [Codec T]
  {R N : I → ℕ} {c : I → C} {h : I → H} {x : I → X} {y : I → Y} {tag : I → T}

theorem Fits.pull (a : Fits R N x) (u : J → I) : Fits (R ∘ u) (N ∘ u) (x ∘ u) := by
  obtain ⟨K,e,k⟩ := a
  exact ⟨K,e,fun j => k (u j)⟩

/-- Preserve a branch rank while expanding that branch's code list. -/
theorem Fast.keepTag (run : Fast R N (fun i => (h i,x i)) y) (ht : Fits R N tag) :
    Fast R N (fun i => (h i,tag i,x i)) (fun i => (tag i,y i)) := by
  have a := run.right ht
  let switch := fun q : T × H × X => (q.2.1,q.1,q.2.2)
  have fit : Fits R N (fun i => (h i,tag i,x i)) := a.start.easy (show Easy switch by unfold switch; fun_prop)
  exact (Fast.easy fit (show Easy (fun q : H × T × X => (q.2.1,q.1,q.2.2)) by fun_prop)).thenDo a

/-- Put the original packet context beside the paid slots, with the
expanded scan keys on the other side of the record. -/
theorem Fast.issueTag (run : Fast R N (fun i => (h i,x i)) y) (hc : Fits R N c) (ht : Fits R N tag) :
    Fast R N (fun i => ((c i,h i),tag i,x i)) (fun i => ((c i,tag i),y i)) := by
  have a := run.right (hc.pair ht)
  let switch := fun q : (C × T) × H × X => ((q.1.1,q.2.1),q.1.2,q.2.2)
  have fit : Fits R N (fun i => ((c i,h i),tag i,x i)) := a.start.easy (show Easy switch by unfold switch; fun_prop)
  exact (Fast.easy fit (show Easy (fun q : (C × H) × T × X => ((q.1.1,q.2.1),q.1.2,q.2.2)) by fun_prop)).thenDo a

#print axioms Fast.keepTag
#print axioms Fast.issueTag
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
