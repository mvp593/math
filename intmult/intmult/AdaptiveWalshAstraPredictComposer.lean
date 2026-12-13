/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCommon

/-! Compile all markers, including Horner and delivery boundaries, with
one uniform polynomial machine on the runtime rulers computed in Mint. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private port_eq from AdaptiveWalshAstraPredictFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

attribute [local fun_prop] port_poly buildCharged_poly

def pairSides (x : Tally × Tests.Frame × Free) : List Packet :=
  [((x.1,tally 4,[],[],[],x.2.1),port x.2.2.1),
   ((x.1,tally 5,[],[],[],x.2.1),port x.2.2.2),
   ((x.1,tally 6,[],[],[],x.2.1),[])]

theorem pairSides_poly : Poly pairSides := by unfold pairSides; fun_prop

def buildSides (x : (Tally × Setup) × Tests.Frame) := pairSides (x.1.1,x.2,make (x.1.2,x.2))

theorem buildSides_poly : Poly buildSides :=
  ((Easy.fst.poly.compose Easy.fst.poly).pair (Easy.snd.poly.pair
    (((Easy.fst.poly.compose Easy.snd.poly).pair Easy.snd.poly).compose make_poly))).compose pairSides_poly

abbrev Guide := Charged × Setup × List Tests.Frame

def guide (x : Numbers × List Tally) : Guide := (x.1.1.2,bankArg x,frames x.1)

theorem guide_poly : Poly guide :=
  (show Easy (fun x : Numbers × List Tally => x.1.1.2) by fun_prop).poly.pair
    (bankArg_poly.pair (Easy.fst.poly.compose frames_poly))

def buildPass (x : Guide × Tally) : List Packet :=
  [((x.2,tally 1,[],[],[],[]),[])] ++ buildCharged (x.2,x.1.1) ++
  spread buildSides ((x.2,x.1.2.1), x.1.2.2) ++ [((x.2,tally 7,[],[],[],[]),[])]

theorem buildPass_poly : Poly buildPass := by
  have a : Poly (fun x : Guide × Tally => spread buildSides ((x.2,x.1.2.1), x.1.2.2)) :=
    (show Easy (fun x : Guide × Tally => ((x.2,x.1.2.1), x.1.2.2)) by fun_prop).poly.compose
      (spread_poly buildSides_poly)
  exact (((show Poly (fun x : Guide × Tally => [((x.2,tally 1,[],[],[],[]),[])] :
      Guide × Tally → List Packet) by fun_prop).app (by fun_prop)).app a).app (by fun_prop)

def build (x : Numbers × List Tally) : List Packet :=
  [((x.1.1.1,tally 0,[],[],[],[]),[])] ++
  spread buildPass (guide x,down x.1.1.1) ++ [(([],tally 8,[],[],[],[]),[])]

theorem build_poly : Poly build := by
  have h := (guide_poly.pair (show Poly (fun x : Numbers × List Tally => down x.1.1.1) by
    unfold down; fun_prop)).compose (spread_poly buildPass_poly)
  exact ((show Poly (fun x : Numbers × List Tally => [((x.1.1.1,tally 0,[],[],[],[]),[])] :
    Numbers × List Tally → List Packet) by fun_prop).app h).app (Easy.const _).poly

variable {k : ℕ}

theorem buildSides_eq (rs : List (Lane k)) (n : ℕ) (f : Rect k) :
    buildSides ((tally n,setup rs),Tests.fixedFrame f) = (sides n f).map (packet rs) := by
  have a := port_eq (srcRank f) (fun r : Lane k => r.1 ∈ bitSources f.val) laneKey rs
  have b := port_eq (dstRank f) (fun r : Lane k => r.1 ∈ bitTargets f.val) laneKey rs
  simp only [buildSides,make_eq,pairSides,freeSeed,a,b,sides,List.map_cons,List.map_nil,packet,pin,
    req,List.map_flatMap]
  have u (r : Lane k) := source_axes f r.1
  have v (r : Lane k) := target_axes f r.1
  simp only [← u,← v,generatedSourceRequests,List.map_map,Function.comp_def,key,laneKey]

theorem buildPass_eq (rs : List (Lane k)) (n : ℕ) :
    buildPass (guide (numbers k,rs.map laneKey),tally n) = (pass k n).map (packet rs) := by
  simp only [buildPass,guide,bankArg_eq,frames_eq,show (numbers k).1.2 = chargedSeed k from rfl,
    buildCharged_eq rs,spread,List.flatMap_map,buildSides_eq,pass,List.map_append,List.map_flatMap]
  rfl

theorem build_eq (rs : List (Lane k)) :
    build (numbers k,rs.map laneKey) = (plan k).map (packet rs) := by
  simp only [build,spread,down,show (numbers k).1.1 = tally (walshWindowDegree k) from rfl,
    lined,← List.map_reverse,List.flatMap_map,buildPass_eq,plan,List.map_append,List.map_flatMap,
    scheduledDescending_eq]
  rfl

def assemble (x : Numbers) := build (x,nativeOrder x)

theorem assemble_poly : Poly assemble := (Poly.identity.pair nativeOrder_poly).compose build_poly

theorem assemble_eq (k : ℕ) : assemble (numbers k) = (plan k).map (packet (canonical k)) := by
  rw [assemble,nativeOrder_eq,build_eq]

#print axioms assemble_poly
#print axioms assemble_eq
#print axioms build_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
