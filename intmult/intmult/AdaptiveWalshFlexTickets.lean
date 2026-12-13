/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLaneKey
import AdaptiveWalshFlexDistribute

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private plus from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 1024
variable {X : Type} {r : Regime X} {P : X → Parent} {s : (i : X) → Shift (P i).k}

def incoming (z : LaneBase × Tally) : Ticket := (plus,addressKey z,z.1.1)

theorem incoming_poly : Poly incoming :=
  (Easy.const plus).poly.pair (addressKey_poly.pair (Easy.fst.compose Easy.fst).poly)

theorem fanIn_has (b : Environment r P) (h : r.Has (fun i => tally (s i).val))
    {l : (i : X) → List (WalshFilmLabel (P i).k)} (keys : r.Has (fun i => (l i).map Gather.key)) :
    r.Has (fun i => ticketsOf (P i) (fanIn (s i) (l i))) := by
  have run := ((laneBase_has b (s:=s) h).pair keys).thenDo (Poly.push default [] incoming_poly)
  simp only [polyPush,List.map_map,Function.comp_def,incoming,addressKey_eq] at run
  simp only [ticketsOf,fanIn,List.map_map,Function.comp_def,ticket]
  exact run

theorem dispatch_has (b : Environment r P) (h : r.Has (fun i => tally (s i).val))
    {v : (i : X) → WalshFilmLabel (P i).k} (key : r.Has (fun i => Gather.key (v i)))
    {q : X → HermiteFraction} (weight : r.Has q) (c : (i : X) → Chart (P i).k) :
    r.Has (fun i => ticketsOf (P i) (dispatch (q i) (c i) (s i) (v i)).2) := by
  have base := laneBase_has b (s:=s) h
  have target := (base.pair key).thenDo addressKey_poly
  simp only [addressKey_eq] at target
  have item := weight.pair ((base.ez Easy.fst).pair target)
  exact item.ez ((Easy.identity.pair (Easy.const [])).compose Easy.cons)

#print axioms fanIn_has
#print axioms dispatch_has
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
