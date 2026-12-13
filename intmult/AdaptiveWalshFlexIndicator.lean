/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFlags

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip Carry Staff
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open Controlled.PositionProgram.FlexStream (Known Index spanBits)
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 450000

private theorem oneHot {n : ℕ} (a : Fin n) (c : Bool) :
    (List.ofFn fun i : Fin n => decide (i = a) && c) =
    List.replicate a.val false ++ c :: List.replicate (n-(a.val+1)) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_cons,List.length_replicate]; omega
  intro j hj _
  rw [List.getElem_ofFn]
  by_cases lt : j < a.val
  · rw [List.getElem_append_left (by simpa using lt),List.getElem_replicate]
    simp [Fin.ext_iff,lt.ne]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate]
  by_cases eq : j = a.val
  · simp [eq]
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j-a.val ≠ 0 by omega)
    simp only [hm,List.getElem_cons_succ,List.getElem_replicate]
    simp [Fin.ext_iff,eq]

variable {X : Type} {r : Regime X} (P : X → Parent) (q : (i : X) → Gate (P i).k)

structure GateInfo (r : Regime X) (P : X → Parent) (q : (i : X) → Gate (P i).k) : Prop where
  shape : Known r (fun i => predecessor (P i).k) (fun i => (P i).s)
  labels : Realizes r (fun i => labelWidth (P i).k)
  shifts : Realizes r (fun i => walshShiftCount (P i).k)
  tag : Realizes r (fun i => (label (P i).k (q i).1).val)
  dst : Realizes r (fun i => (q i).2.1.val)
  src : Realizes r (fun i => (q i).2.2.val)

variable {P q}

theorem GateInfo.table (b : GateInfo r P q) : r.Has (fun i => indicators (P i) (q i)) := by
  let active i := decide ((q i).2.1 ≠ (q i).2.2)
  have diff := (b.dst.minused b.src).plus (b.src.minused b.dst)
  obtain ⟨test,h,e⟩ := (Realizes.fix 0).below diff
  have he : active = test := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← e]
    simp only [active,decide_eq_true_eq]; omega
  have bit : r.Has active := he.symm ▸ h
  have blank {n : X → ℕ} (hn : Realizes r n) : r.Has (fun i => List.replicate (n i) false) := by
    have t := Regime.Has.ez hn (Easy.const false).mapping
    simpa only [Function.comp_apply,box,List.map_const',tally_length] using t
  have tail := blank (b.labels.minused (b.tag.plus (Realizes.fix 1)))
  have row := ((blank b.tag).pair ((bit.pair tail).ez Easy.cons)).ez Easy.append
  convert row using 1
  funext i
  refine Eq.trans ?_ (oneHot (label (P i).k (q i).1) (active i))
  unfold indicators
  apply congrArg List.ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [active]

theorem GateInfo.mask (b : GateInfo r P q) : PhysicalWalsh.Mint r (fun i => flags (P i) (q i)) := by
  have axes : Realizes r (fun i => grow (A (P i).k) (P i).s.level) := by
    convert (b.shape.arity.plus (Realizes.fix 1)).times b.shape.span using 1
    funext i
    unfold spanBits predecessor grow
    rw [Nat.sub_add_cancel (arity_pos _),Nat.mul_left_comm (A _) 2,← pow_succ',Nat.sub_add_cancel (P i).hl]
  have cells' := ((Figure.natural 2).repeated axes).multiplied b.shape.low
  have pref := b.shape.high.quotients (Figure.of_spoken (b.shifts.times b.labels))
  apply flags_mint P q _ ((Figure.of_spoken b.shifts).multiplied cells') b.table
  exact (Figure.natural 1).maximum pref

#print axioms GateInfo.mask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
