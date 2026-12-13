/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTriangle
import AdaptiveNativeAstraMintFlip

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000
variable {I X A : Type} [Codec X] [Codec A] {m R N P : I → ℕ} {x : I → X}

theorem many (f : (i : I) → Fin (m i) → A)
    (h : Fast (fun j : Across m => R j.1) (fun j => N j.1)
      (fun j => (tally j.2.val,x j.1)) (fun j => f j.1 j.2))
    (hm : Fast R N x (fun i => tally (m i))) (d : Dom R m) :
    Fast R N x (fun i => List.ofFn (f i)) := by
  obtain ⟨e,q⟩ := h
  let t := bill R N e
  have cost : Cost R N (fleet m t) := by
    have c := ((Cost.clock R N e).add (Cost.const _ _ 1)).factor (d.add (Dom.const _ 1))
    exact c.mono (fun _ => (Nat.mul_comm _ _).le)
  let l (j : Across m) := tally j.2.val
  let r (j : Across m) := x j.1
  let z (j : Across m) := f j.1 j.2
  have a : Fast R N x (stream l) := by
    have c := Cost.small N ((d.add (Dom.const _ 1)).pow 2)
    have k : Cost R N (fun i => ((tally (m i)).length+1)^2) := by simpa only [tally_length] using c
    refine (hm.thenDo (Fast.task hm.finish k (SpectralRuns.enumerate_ranks.on _))).eq ?_
    intro i; simp only [Iter.lineup,tally_length,stream,l,Fin.val_cast]
  have b : Fast R N x (stream r) := by
    have c := Cost.factor hm.start (d.add (Dom.const _ 1))
    refine (Fast.replicate hm (Fast.easy hm.start Easy.identity)
      (c.mono (fun _ => (Nat.mul_comm _ _).le))).eq ?_
    intro i; simp only [stream,r,List.ofFn_const,id_eq]
  exact (a.pair b).thenDo (Fast.bounded cost cost (parallel (x := l) (y := r) (z := z) (t := t) q))

omit [Codec A] in
theorem turn (f : (i : I) → Fin (m i) → Fin (P i) → Bool)
    (hm : Fast R N x (fun i => tally (m i))) (hp : Fast R N x (fun i => tally (P i)))
    (d : Dom R m) (h : Fast R N x (Narrow.inner f)) : Fast R N x (Narrow.outer f) := by
  have p : Cost R N P := Cost.mono hp.finish (fun i => by simp only [size_tally,tally_length]; omega)
  have a := (Cost.const R N 1).add ((p.factor ((Dom.const _ 2).add (d.mul (Dom.const _ 2)))))
  have b := (Cost.const R N 1).add (((p.times 2).add (Cost.const _ _ 2)).factor d)
  have c : Cost R N (Narrow.budget P m (fun _ => 1)) := by
    apply ((((a.add b).add (Cost.const _ _ 1)).add (Cost.const _ _ 1)).factor (d.add (Dom.const _ 1))).mono
    intro i; unfold Narrow.budget Narrow.overhead; exact le_of_eq (by ring)
  have run := (Narrow.transpose f (B := fun _ => 1) (fun _ _ _ => le_rfl)).2
  have args := hm.pair (hp.pair (h.thenDo (Fast.easy h.finish Easy.reverse)))
  have a' := args.thenDo (Fast.easy args.finish (show Easy (fun y : Tally × Tally × List (List Bool) =>
    (y.1,Code.fill ([] : List Bool) y.2.1,y.2.2)) by fun_prop))
  have u : Fast R N x (fun i => (Narrow.outer f i,([] : List (List Bool)))) :=
    a'.thenDo (Fast.bounded c c run)
  exact u.thenDo (Fast.easy u.finish Easy.fst)

#print axioms turn
#print axioms many
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
