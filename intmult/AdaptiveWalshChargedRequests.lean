/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedRectangleExecution

/-! Count the actual ordered requests of the charged common kernel, rather
than counting pairs of labels that it covers. Each element of the list is a
request for one physical role. -/

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p queries_eq axes_eq from AdaptiveWalshSharedPencil
open private chargedPartialOps commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private columnWord from AdaptiveWalshFreeSourceFactor
open private axes axes_split centerIn centerOut from AdaptiveWalshChargedPlans
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts

private def childAxis {a : ℕ} : SourceOp a → Option (Fin a)
  | .child i => some i
  | _ => none

private theorem length_childAxis_cast {a b : ℕ} (e : a = b) (xs : List (SourceOp a)) :
    ((xs.map (fun op => cast (congrArg SourceOp e) op)).filterMap childAxis).length =
      (xs.filterMap childAxis).length := by
  subst b
  simp

private theorem sourceAxes_length {a : ℕ} (xs : List (SourceOp a)) :
    (sourceAxes xs).length = (xs.filterMap childAxis).length := by
  unfold sourceAxes
  change (xs.reverse.filterMap childAxis).length = _
  rw [List.filterMap_reverse, List.length_reverse]

private theorem chargedPartial_childCount {a n r : ℕ} (e : a = n+r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) :
    ((chargedPartialOps e out inp).filterMap childAxis).length = n := by
  subst a
  simp [chargedPartialOps, childAxis, List.filterMap_map, Function.comp_def]

/-- One common visit uses exactly `2D` child calls, on a single role.
The chart changes and phases contribute no Walsh child requests. -/
theorem chargedCommonRequests_length (k : ℕ) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) :
    (chargedCommonRequests w b).length =
      2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D := by
  rw [chargedCommonRequests, List.length_map, sourceAxes_length, commonOpsAt,
    length_childAxis_cast (axes_eq k)]
  let m := walshHalfLabels k
  let a := walshAlphabetExponent k
  let u := p k
  let chirp : SourceOp (axes m a u) := .sign (walshChargedCenterPhase m a u)
  let ops : List (SourceOp (axes m a u)) :=
    chargedPartialOps (axes_split m a u) (centerOut m a u) (centerIn m a u)
  change (([chirp] ++ (ops ++ [chirp])).filterMap childAxis).length =
    2 * walshDictionarySize m a
  have hc : ([chirp].filterMap childAxis).length = 0 := rfl
  simp only [List.filterMap_append, List.length_append, hc, zero_add, Nat.add_zero]
  exact (chargedPartial_childCount (axes_split m a u) (centerOut m a u)
    (centerIn m a u)).trans (two_mul _).symm

/-- The common kernel is run once for each query and shift, including when
several source labels contribute to the same summed operand. -/
theorem scheduledChargedRequests_length (k : ℕ) (w : WalshFilmLabel k) :
    (scheduledChargedRequests w).length =
      walshQueryCount k * walshShiftCount k *
        (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D) := by
  rw [scheduledChargedRequests, List.length_flatMap]
  simp only [chargedCommonRequests_length, List.map_const', List.sum_replicate_nat,
    scheduledChargedEntries, List.length_flatMap, List.length_map, List.length_finRange,
    queries_eq]

end AdaptiveTape.SharedExecution

#print axioms AdaptiveTape.SharedExecution.chargedCommonRequests_length
#print axioms AdaptiveTape.SharedExecution.scheduledChargedRequests_length
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
