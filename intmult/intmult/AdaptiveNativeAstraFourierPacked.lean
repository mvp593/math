/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPosition
import AdaptiveNativeThinPack

/-! One paired check exchange on a single skinny panel. -/
namespace AdaptiveTape.NativeFourier
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
open OAI.Computability.IntegerMultiplication.Code
noncomputable section
set_option maxHeartbeats 1000000

namespace Batch
variable (B : Batch)

def Rectangular (a : B.Sheet) := ∀ r d, (a r d).1.length = B.thin ∧ (a r d).2.length = B.thin

/-- The shape needed by `thinPack` is re-established by every route. -/
theorem gate_lengths (h : Gate) (x y : Checks) :
    let z := gate ((h,tally B.thin),x,y)
    z.1.length = B.thin ∧ z.2.length = B.thin := by
  simp only [gate,gateRow,tab_tally,List.length_ofFn,and_self]
end Batch

namespace Wire.Skinny
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))

abbrev PairBank := Index j hm → E × E

/-- Convert the two banks to a single pair bank at the chart ordinal. -/
def pack (a : (batch j hm).Sheet) : PairBank j hm := fun z =>
  let p := (order j hm).symm z
  let v := (finProdFinEquiv (m := (batch j hm).span) (n := (batch j hm).S)).symm p.2
  (Batch.thinPack (a v.1 v.2))[p.1.val]?.getD ([],[])

def unpack (x : PairBank j hm) : (batch j hm).Sheet :=
  fun r d => Batch.thinUnpack (List.ofFn fun i => x (loc j hm i r d))

/-- The single `Q` is independent of both the check index and side. -/
def exchangePairs (a : (batch j hm).Sheet) : PairBank j hm := pack j hm a ∘ Q j hm hJ k

variable (a : (batch j hm).Sheet) (ha : (batch j hm).Rectangular a)
    (r : Fin (batch j hm).span) (d : Fin (batch j hm).S)

theorem pack_at (i : Fin (batch j hm).thin) :
    pack j hm a (loc j hm i r d) = (Batch.thinPack (a r d))[i.val]?.getD ([],[]) := by
  simp only [pack,loc,Equiv.symm_apply_apply]

include ha in
theorem pack_list :
    (List.ofFn fun i => pack j hm a (loc j hm i r d)) = Batch.thinPack (a r d) := by
  have h := ha r d
  have he := (Batch.thinPack_length (q := a r d) (h.1.trans h.2.symm)).trans h.1
  apply List.ext_getElem
  · rw [List.length_ofFn,he]
  intro z hz hy
  rw [List.getElem_ofFn,pack_at,List.getElem?_eq_getElem hy]
  rfl

include ha in
theorem unpack_pack : unpack j hm (pack j hm a) = a := by
  funext u e
  rw [unpack,pack_list j hm a ha]
  exact Batch.thinUnpack_thinPack ((ha u e).1.trans (ha u e).2.symm)

include ha in
theorem unpack_exchange : unpack j hm (exchangePairs j hm hJ k a) r d =
    a r ((batch j hm).swaps.Q k d) := by
  simp only [unpack,exchangePairs,Function.comp_apply,Q_loc]
  exact congrFun (congrFun (unpack_pack j hm a ha) r) _

/-- Use actual physical comparison bits and the one moved pair bank. -/
def gateStep (p : ℕ) (b : Bool) : (batch j hm).Sheet :=
  let h := (AstraSolve.Setup.context p (m j)).1.1
  let z := unpack j hm (exchangePairs j hm hJ k a)
  let i : Fin (batch j hm).thin := ⟨0,Batch.physical_thin_pos j hm⟩
  fun u e => gate ((headers h b (Q j hm hJ k) (loc j hm i u e),tally (batch j hm).thin),a u e,z u e)

include ha in
theorem gateStep_eq (p : ℕ) (b : Bool) :
    gateStep j hm hJ k a p b r =
      route (AstraSolve.Setup.context p (m j)).1.1 (batch j hm).thin b ((batch j hm).swaps.Q k) (a r) := by
  funext e
  simp only [gateStep,gate_header,unpack_exchange j hm hJ k a ha,route]

theorem gateStep_rect (p : ℕ) (b : Bool) :
    (batch j hm).Rectangular (gateStep j hm hJ k a p b) := by
  intro u e
  unfold gateStep
  exact (batch j hm).gate_lengths _ _ _

#print axioms unpack_exchange
#print axioms gateStep_eq
#print axioms gateStep_rect
end Wire.Skinny
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
