/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment

/-! A pointwise short-record call, with one shared parameter copied on
its tape. The physical list itself determines the number of invocations. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000

variable {I X Y H : Type} [Codec X] [Codec Y] [Codec H]
  {R N : I → ℕ} {h : I → H} {x : Across N → X} {y : Across N → Y}

theorem record_price (hx : Dom (fun j : Across N => R j.1) (fun j => size (x j))) :
    Fits R N (stream x) := by
  obtain ⟨e,C,H⟩ := hx
  have c := (Dom.const R C).mul (((Dom.base R).add (Dom.const _ 1)).pow e)
  exact ((Cost.const _ _ 1).add ((Cost.vol R N).factor (c.add (Dom.const _ 1)))).mono
    (fun i => sizeTab _ (fun j => H ⟨i,j⟩))

def localRegime (hh : Dom R (fun i => size (h i)))
    (hx : Dom (fun j : Across N => R j.1) (fun j => size (x j))) : Regime (Across N) where
  scale j := R j.1
  header j := send (h j.1,x j)
  gauge := domPair (hh.map Sigma.fst) hx

theorem mapWith (hh : Dom R (fun i => size (h i)))
    (hx : Dom (fun j : Across N => R j.1) (fun j => size (x j)))
    (call : (localRegime hh hx).Has y) : Fast R N (fun i => (h i,stream x i)) (stream y) := by
  let r := localRegime hh hx
  obtain ⟨a,ha,H⟩ := call
  obtain ⟨d,C,hC⟩ := r.gauge.add ha
  let t (i : I) := (R i+1)^d
  have cmd : BoundedTask (fun j : Across N => t j.1) (fun j => t j.1)
      (fun j => send (h j.1,x j)) (fun j => send (y j)) := by
    refine (BoundedTask.of_time H).bound (C+1) (C+1) ?_ ?_ <;> intro j <;>
      have bound : ((localRegime hh hx).header j).count + a j ≤ C*t j.1 := hC j <;>
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] <;> omega
  have hc : Cost R N (fleet N t) := ((Cost.vol _ _).add (Cost.const _ _ 1)).factor
    ((((Dom.base R).add (Dom.const _ 1)).pow d).add (Dom.const _ 1))
  have m := Fast.bounded (x := fun i => (stream (n := N) (fun j => h j.1) i,stream x i))
    (y := stream y) hc hc (parallel (n := N) (t := t) (x := fun j => h j.1) (y := x) (z := y) cmd)
  have ent := (show Fits R N h from Cost.small N hh).pair (record_price hx)
  have row := Fast.easy ent Easy.snd
  have count : Fast R N (fun i => (h i,stream x i)) (fun i => tally (N i)) := by
    refine (Fast.easy ent Easy.snd.ruler).eq ?_
    intro i; simp only [ruler,List.map_const',stream,List.length_ofFn,tally]
  have rep := Fast.replicate (y := h) count (Fast.easy ent Easy.fst)
    (((Cost.vol _ _).add (Cost.const _ _ 1)).factor hh)
  have ht : Fast R N (fun i => (h i,stream x i)) (stream (n := N) (fun j => h j.1)) := by
    refine rep.eq ?_; intro i; apply List.ext_getElem (by simp [stream]); intros; simp [stream]
  exact (ht.pair row).thenDo m

#print axioms mapWith
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
