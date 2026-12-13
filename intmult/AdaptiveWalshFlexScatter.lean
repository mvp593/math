/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPool
import AdaptiveWalshAstraPredictOrder

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private plus from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private p queries_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {k : ℕ} {P : Parent}

def fanOut (q : HermiteFraction) (src : Lane k → Lane k) (l : List (Lane k)) : List (Edge k) :=
  l.map fun v => (q,src v,v)

theorem out_read (q : HermiteFraction) (src : Lane P.k → Lane P.k) (x a : P.Bank)
    (l : List (Lane P.k)) (nd : l.Nodup) (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k)
    (b : Shift P.k) (z : Addr (A P.k) (H P.k P.s)) :
    read (edges x a (fanOut q src l)) g t w b z =
      if (w,b) ∈ l then walshGrainMulAdd q (read x g t (src (w,b)).1 (src (w,b)).2 z)
        (read a g t w b z) else read a g t w b z := by
  induction l generalizing a with
  | nil => simp [fanOut,edges]
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp nd
    rw [show fanOut q src (v::l) = (q,src v,v)::fanOut q src l from rfl,edges_cons,ih _ nd,edge_read]
    by_cases h : (w,b) = v
    · subst v; simp [hv]
    · simp [h]

def copiesOf (s : Shift k) := fanOut plus (fun _ => (scratchLabel k,s)) (canonical k)

theorem broadcast_eq (s : Shift P.k) (x : P.Bank) :
    edges x 0 (copiesOf s) = liftRows (broadcast s) x := by
  apply Film.ext
  intro g t
  funext w b z
  have nd : (canonical P.k).Nodup :=
    (((List.nodup_finRange _).map (label P.k).symm.injective).product (List.nodup_finRange _))
  have hit : (w,b) ∈ canonical P.k := List.mem_product.mpr
    ⟨List.mem_map.mpr ⟨label P.k w,List.mem_finRange _,(label P.k).symm_apply_apply _⟩,List.mem_finRange _⟩
  rw [copiesOf,out_read _ _ _ _ _ nd,ite_eq_left hit,Gather.mac_add,liftRows,read_write]
  exact add_zero _

def credits (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) :=
  fanOut (Lookup.chargedWord r (j.cast (queries_eq k)) s) id ((Gather.destinations r).map (fun v => (v,s)))

theorem credits_eq (r : Lookup.ChargedRow P.k) (j : Fin (p P.k+1)) (s : Shift P.k) (x a : P.Bank) :
    edges x a (credits r j s) = mergeRows (addAt r j s) x a := by
  apply Film.ext
  intro g t
  funext w b z
  have nd : (Gather.destinations r).Nodup := ((List.nodup_finRange _).map (label P.k).symm.injective).filter _
  have all : w ∈ Gather.labels P.k := List.mem_map.mpr
    ⟨label P.k w,List.mem_finRange _,(label P.k).symm_apply_apply _⟩
  have e : (w,b) ∈ (Gather.destinations r).map (fun v => (v,s)) ↔ w ∈ chargedEndpoint r ∧ b = s := by
    simp only [List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨v,hv,rfl,rfl⟩
      exact ⟨of_decide_eq_true (List.mem_filter.mp hv).2,rfl⟩
    · rintro ⟨hw,rfl⟩
      exact ⟨w,List.mem_filter.mpr ⟨all,decide_eq_true hw⟩,rfl,rfl⟩
  rw [credits,out_read _ _ _ _ _ (nd.map (fun _ _ h => congrArg Prod.fst h)),mergeRows,read_write]
  simp only [e,id_eq,addAt]

#print axioms broadcast_eq
#print axioms credits_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
