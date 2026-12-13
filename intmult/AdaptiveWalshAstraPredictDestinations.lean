/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictGroup
import AdaptiveWalshAstraPredictAxes

/-! Actual charged gather/scatter, with endpoints in increasing physical
label order. The archived endpoint order may be opaque; both rounded folds
are equal. No change of query order or descriptor order is involved. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Gather
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private sh N slot endpointRead endpoints selectedFold gatherEntries scatterEntries plus ChargedAt
  from AdaptiveWalshChargedRectangleExecution
open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution
open private p queries_eq queryWeight from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {k : ℕ}

def labels (k : ℕ) := (List.finRange _).map (label k).symm

def destinations (r : ChargedAt k) := (labels k).filter (fun v => decide (v ∈ chargedEndpoint r))

theorem perm (r : ChargedAt k) : (destinations r).Perm (endpoints r) := by
  refine (List.perm_ext_iff_of_nodup
    (((List.nodup_finRange _).map (label k).symm.injective).filter _) (Finset.nodup_toList _)).mpr ?_
  intro x
  have z : x ∈ labels k := List.mem_map.mpr ⟨label k x,List.mem_finRange _,(label k).symm_apply_apply x⟩
  simp only [List.mem_filter,decide_eq_true_eq,Finset.mem_toList,Set.mem_toFinset]
  exact ⟨fun a => a.2,fun a => ⟨z,a⟩⟩

variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length) (hs : (sh mask j).level = 1)
  (r : ChargedAt k) (d : Fin (p k+1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))

theorem gather (x : Bank k (N mask j)) :
    selectedFold ((destinations r).map fun v => (endpointRead mask j hs d v w v b false,plus)) x
       (fun _ => 0) = chargedGather mask j hs r d w b x :=
  gather_perm _ (perm r) x _

private theorem apart (v t : WalshFilmLabel k) (i l m : Fin (N mask j))
    (a : endpointRead mask j hs d w v v b true i = some l)
    (c : endpointRead mask j hs d w t t b true i = some m) : v = t := by
  unfold endpointRead at a c
  split at a
  case isFalse => contradiction
  split at c
  case isFalse => contradiction
  rename_i ha hc
  obtain ⟨u,hu⟩ := ha
  obtain ⟨z,hz⟩ := hc
  have e := scheduledFreeSlot_injective mask j hs (a₁ := (u.1,v,b,u.2)) (a₂ := (z.1,t,b,z.2)) (hu.trans hz.symm)
  exact congrArg (fun a => a.2.1) e

theorem scatter (x a : Bank k (N mask j)) (rect : HermiteFraction) :
    selectedFold ((destinations r).map fun v => (endpointRead mask j hs d w v v b true,
      exactFraction (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect))) x a =
      chargedScatter mask j hs r d w b rect x a :=
  scatter_perm (fun v => endpointRead mask j hs d w v v b true) _ (apart mask j hs d w b) (perm r) x a

#print axioms perm
#print axioms gather
#print axioms scatter
end
end AdaptiveTape.SharedExecution.AstraPredict.Gather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
