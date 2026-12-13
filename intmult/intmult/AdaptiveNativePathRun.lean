/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathTick
import AdaptiveNativePathSem
import AdaptiveNativePathScope
import AdaptiveNativeFieldShape

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section

def sweep (cs : List Control) (x : Buffer) := runStages (fun c y => tick (c,y)) cs x

theorem sweep_full (l : Limits) (cs : List Control) (x : Buffer)
    (hc : ∀ c ∈ cs, Legal l c) (hx : Full l x) : Full l (sweep cs x) := by
  induction cs generalizing x with
  | nil => exact hx
  | cons c cs ih =>
    exact ih (tick (c,x)) (fun a ha => hc _ (List.mem_cons_of_mem _ ha)) (preserve _ c x (hc c List.mem_cons_self) hx)

theorem sweep_typed {l : Limits} (cs : List {c // Legal l c}) (x : Buffer) :
    sweep (cs.map Subtype.val) x = runTicks cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (tick (c.1,x))

theorem sweep_task : ∃ d : ℕ, 2 ≤ d ∧ ∃ A : ℕ, BoundedTask
    (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
    (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
    (fun p => send p.val.2) (fun p => send (sweep p.val.2.1 p.val.2.2)) := by
  obtain ⟨d,hd,h⟩ := tick_bounded
  exact pathScope_bounded ⟨d,hd,h,fun _ he l _ hx => buffer_size_le he l hx,
    fun _ he l c hc => control_size_le he ⟨(l,c,fakeBuffer l),hc,fakeBuffer_full l⟩⟩

open NativeLabelWire NativeStrideGather NativeLiveFragment
variable {cutoff parameter : ℕ}

set_option maxHeartbeats 1500000 in
theorem label_task {I : Type} (j : I → StrideStage cutoff parameter)
    (p : I → Word) (w b steps : I → ℕ) (hp : ∀ i, (p i).length ≤ w i) (hw : ∀ i, 1 ≤ w i)
    (cs : ∀ i, List {c // Legal (limits (j i) (p i) (w i) (b i) (steps i) (hp i)) c}) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ A : ℕ, BoundedTask
    (fun i => A * ((cs i).length + 1)^2 * price d (limits (j i) (p i) (w i) (b i) (steps i) (hp i)))
    (fun i => A * ((cs i).length + 1)^2 * price d (limits (j i) (p i) (w i) (b i) (steps i) (hp i)))
    (fun i => send ((cs i).map Subtype.val,(wire (strideLabels (j i))).2))
    (fun i => send (runTicks (cs i) (wire (strideLabels (j i))).2)) := by
  let f : I → PathIn := fun i =>
    ⟨(limits (j i) (p i) (w i) (b i) (steps i) (hp i),(cs i).map Subtype.val,(wire (strideLabels (j i))).2),
      fun _ ha => by obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha; exact c.2,
      full_input _ _ _ _ _ (hp i) (hw i)⟩
  obtain ⟨d,hd,A,hA⟩ := sweep_task
  refine ⟨d,hd,A,(hA.on f).conform ?_ ?_ (fun _ => rfl) ?_⟩
  · intro i; simp only [f,List.length_map]
  · intro i; simp only [f,List.length_map]
  · intro i; simp only [f,sweep_typed]

#print axioms sweep_task
#print axioms sweep_full
#print axioms label_task
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
