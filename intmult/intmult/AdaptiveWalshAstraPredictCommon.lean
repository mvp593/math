/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictBlocks

/-! Emit the charged portion with full chronological charged-rectangle,
query and shift addresses. Includes the gather and scatter boundaries. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p queries_eq from AdaptiveWalshSharedPencil
open private line_eq from AdaptiveWalshAstraPredictFilm
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y Z : Type}

def spread (f : X × Y → List Z) (x : X × List Y) := x.2.flatMap fun y => f (x.1,y)

theorem spread_poly [Codec X] [Codec Y] [Codec Z] [Inhabited X] [Inhabited Y]
    {f : X × Y → List Z} (h : Poly f) : Poly (spread f) :=
  (Poly.push default default h).compose Easy.flatten.poly

theorem lined (n : ℕ) : Iter.lineup (tally n) = (List.range n).map tally := by
  rw [Iter.lined]
  apply List.ext_getElem <;> simp

attribute [local fun_prop] line_poly

abbrev Four := Tally × Tally × Tally × Tally

def entry (x : Four × Tally) : List Packet :=
  [((x.1.1,tally 2,x.1.2.1,x.1.2.2.1,x.2,[]),line (x.1.2.2.2,x.2)),
   ((x.1.1,tally 3,x.1.2.1,x.1.2.2.1,x.2,[]),[])]

@[local fun_prop] theorem entry_poly : Poly entry := by unfold entry; fun_prop

-- Context for a query: Horner degree, descriptor, R, D.
def row (x : Four × Tally) :=
  spread entry ((x.1.1,x.1.2.1,x.2,x.1.2.2.2),Iter.lineup x.1.2.2.1)

@[local fun_prop] theorem row_poly : Poly row :=
  (show Poly (fun x : Four × Tally => ((x.1.1,x.1.2.1,x.2,x.1.2.2.2),Iter.lineup x.1.2.2.1)) by
    fun_prop).compose (spread_poly entry_poly)

-- Context for a descriptor: Horner degree, query count, R, D.
def descriptor (x : Four × Tally) :=
  spread row ((x.1.1,x.2,x.1.2.2),Iter.lineup x.1.2.1)

@[local fun_prop] theorem descriptor_poly : Poly descriptor :=
  (show Poly (fun x : Four × Tally => ((x.1.1,x.2,x.1.2.2),Iter.lineup x.1.2.1)) by fun_prop).compose
    (spread_poly row_poly)

def buildCharged (x : Tally × Charged) :=
  spread descriptor ((x.1,x.2.2),Iter.lineup x.2.1)

theorem buildCharged_poly : Poly buildCharged :=
  (show Poly (fun x : Tally × Charged => ((x.1,x.2.2),Iter.lineup x.2.1)) by fun_prop).compose
    (spread_poly descriptor_poly)

variable {k : ℕ}

theorem entry_eq (rs : List (Lane k)) (n i : ℕ) (d : Fin (p k + 1)) (b : Fin (walshShiftCount k)) :
    entry ((tally n,tally i,tally d.val,tally (Geom k).D),tally b.val) =
      (common n i (d,b)).map (packet rs) := by
  simp only [entry,common,List.map_cons,List.map_nil,packet,pin,req,line_eq,← charged_axes,
    chargedCommonRequests,axisWord,List.map_map,Function.comp_def,key,scratch_role]

theorem descriptor_eq (rs : List (Lane k)) (n i : ℕ) :
    descriptor ((tally n,(chargedSeed k).2),tally i) = (chargedAt k n i).map (packet rs) := by
  simp only [descriptor,chargedSeed,spread,← queries_eq,Iter.lined,List.ofFn_eq_map,List.flatMap_map,
    chargedAt,scheduledChargedEntries,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  simp only [row,spread,Iter.lined,List.ofFn_eq_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  exact entry_eq rs n i d b

theorem buildCharged_eq (rs : List (Lane k)) (n : ℕ) :
    buildCharged (tally n,chargedSeed k) = (charged k n).map (packet rs) := by
  simp only [buildCharged,spread,show (chargedSeed k).1 = tally (chargedRectCount k) from rfl,
    lined,List.flatMap_map,charged,List.map_flatMap,descriptor_eq rs]

#print axioms buildCharged_poly
#print axioms buildCharged_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
