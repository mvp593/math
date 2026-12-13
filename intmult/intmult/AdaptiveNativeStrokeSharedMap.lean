/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment

namespace AdaptiveTape.NativeSite.AstraMint.Fast
open OAI.Computability.IntegerMultiplication Code Staff
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {I X Y H Z : Type} [Codec X] [Codec Y] [Codec H] [Codec Z]
  {R N n : I → ℕ} {z : I → Z} {h : I → H}

/-- Run a polynomial number of full-volume calls, copying a shared long
header. The number of copies is obtained from the arriving records. -/
theorem sharedStream {x : Across n → X} {y : Across n → Y}
    (len : Dom R n) (header : Fast R N z h) (rows : Fast R N z (stream x))
    (step : Fast (fun j : Across n => R j.1) (fun j => N j.1) (fun j => (h j.1,x j)) y) :
    Fast R N z (stream y) := by
  obtain ⟨e,run⟩ := step
  have len' := len.add (Dom.const R 1)
  have fee : Cost R N (fleet n (bill R N e)) := by
    apply (((Cost.clock R N e).add (Cost.const _ _ 1)).factor len').mono
    intro i; exact (Nat.mul_comm _ _).le
  have call := Fast.bounded (x := fun i => (stream (n := n) (fun j => h j.1) i,stream x i))
    (y := stream y) fee fee (parallel (n := n) (t := bill R N e)
      (x := fun j => h j.1) (y := x) (z := y) run)
  have count : Fast R N z (fun i => tally (n i)) := by
    refine (rows.thenDo (Fast.easy rows.finish Easy.identity.ruler)).eq ?_
    intro i; simp only [ruler,List.map_const',stream,id_eq,List.length_ofFn,tally]
  have rep := Fast.replicate count header (by
    apply (Cost.factor header.finish len').mono
    intro i; exact (Nat.mul_comm _ _).le)
  have copies : Fast R N z (stream (n := n) (fun j => h j.1)) := by
    refine rep.eq ?_; intro i; apply List.ext_getElem (by simp [stream]); intros; simp [stream]
  exact (copies.pair rows).thenDo call

theorem sharedMap {D : I → Type} (l : ∀ i, List (D i)) (x : ∀ i, D i → X) (y : ∀ i, D i → Y)
    (len : Dom R (fun i => (l i).length)) (header : Fast R N z h)
    (rows : Fast R N z (fun i => (l i).map (x i)))
    (step : Fast (fun j : Sigma D => R j.1) (fun j => N j.1)
      (fun j => (h j.1,x j.1 j.2)) (fun j => y j.1 j.2)) :
    Fast R N z (fun i => (l i).map (y i)) := by
  let t := fun i => (l i).length
  let get := fun j : Across t => (⟨j.1,(l j.1).get j.2⟩ : Sigma D)
  have rep {A : Type} (g : ∀ i, D i → A) (i : I) :
      stream (n := t) (fun j => g j.1 (get j).2) i = (l i).map (g i) := by
    rw [stream,← List.ofFn_get (l i),List.map_ofFn]
    rfl
  exact (sharedStream (n := t) (x := fun j => x j.1 (get j).2) (y := fun j => y j.1 (get j).2)
    len header (rows.eq (fun i => (rep x i).symm)) (step.on get)).eq (rep y)

#print axioms sharedStream
#print axioms sharedMap
end
end AdaptiveTape.NativeSite.AstraMint.Fast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
