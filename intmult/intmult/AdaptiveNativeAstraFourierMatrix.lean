/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSheet
import AdaptiveNativeRouteOrder

/-! Exact endpoint identities for the rectangular transpose: the local
rows are in [span*S] order, while the flattened transpose is precisely
the raw tape on the one short panel. No padding of s to a dyadic count. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
open OAI.Computability.IntegerMultiplication.Bits
noncomputable section
set_option maxHeartbeats 900000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))

abbrev Space := (batch j hm).span * (batch j hm).S

def matrix (x : PairBank j hm) (enc : E × E → Word)
    (i : Fin (batch j hm).thin) (u : Fin (Space j hm)) : List Word :=
  [enc (x (order j hm (i,u)))]

/-- The check-major list (Narrow.inner) flattened for `Sheet`. -/
theorem matrix_tape (x : PairBank j hm) (enc : E × E → Word) :
    (List.ofFn fun i => List.ofFn (matrix j hm x enc i)).flatten = tape j hm x enc := by
  rw [Route.flatten_ofFn_pair]
  have reindex {N M : ℕ} (h : N = M) (x : Fin M → Word) :
      serialize (fun i => x (Fin.cast h i)) = serialize x := by subst M; rfl
  unfold tape
  rw [← reindex (cardinal j hm)]
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective z
  simp only [Equiv.symm_apply_apply]
  change [enc (x (order j hm (i,u)))] = [enc (x (relabel j hm (flat j hm (i,u))))]
  simp only [relabel,Equiv.trans_apply,Equiv.symm_apply_apply]

def localRecords (a : (batch j hm).Sheet) (enc : E × E → Word) :=
  List.ofFn fun u : Fin (Space j hm) =>
    let v := (finProdFinEquiv (m := (batch j hm).span) (n := (batch j hm).S)).symm u
    (Batch.thinPack (a v.1 v.2)).map (fun z => [enc z])

def crossed (a : (batch j hm).Sheet) : (batch j hm).Sheet := fun r d => a r ((batch j hm).swaps.Q k d)

variable (a : (batch j hm).Sheet) (ha : (batch j hm).Rectangular a) (enc : E × E → Word)

/- The transposer's outer endpoint is simply the actual list of local
thinPack vectors, encoded entrywise. -/
include ha in
theorem matrix_input :
    (List.ofFn fun u => List.ofFn fun i => matrix j hm (pack j hm a) enc i u) =
      localRecords j hm a enc := by
  apply congrArg List.ofFn
  funext u
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp only [Equiv.symm_apply_apply]
  rw [← pack_list j hm a ha r d,List.map_ofFn]
  rfl

theorem exchange_eq : exchangePairs j hm hJ k a = pack j hm (crossed j hm k a) := by
  funext z
  obtain ⟨i,r,d,rfl⟩ := loc_surj j hm z
  simp only [exchangePairs,Function.comp_apply,Q_loc,pack_at,crossed]

include ha in
theorem matrix_output :
    (List.ofFn fun u => List.ofFn fun i => matrix j hm (exchangePairs j hm hJ k a) enc i u) =
      localRecords j hm (crossed j hm k a) enc := by
  rw [exchange_eq]
  exact matrix_input j hm _ (fun r d => ha r ((batch j hm).swaps.Q k d)) enc

#print axioms matrix_tape
#print axioms matrix_input
#print axioms matrix_output
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
