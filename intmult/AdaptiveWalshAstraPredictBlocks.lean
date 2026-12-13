/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictSynthesis
import AdaptiveWalshVisitTrace

/-! A predictor word with every local-arithmetic boundary made explicit.
`prepare` and `collect` enclose one charged (descriptor,query,shift)
common spine. A free rectangle has a source spine, ordinary deliveries,
a target spine, then a commit. No zero-length spine loses its marker.
Markers carry the descending Horner index and actual descriptor address. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private p from AdaptiveWalshSharedPencil
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private factor from AdaptiveWalshAstraPredictOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

inductive Kind (k : ℕ) where
  | start
  | pencil
  | prepare (i d : ℕ) (b : Fin (walshShiftCount k))
  | collect (i d : ℕ) (b : Fin (walshShiftCount k))
  | source (f : Rect k)
  | deliver (f : Rect k)
  | commit (f : Rect k)
  | horner
  | finish

abbrev Block (k : ℕ) := ℕ × Kind k
abbrev Request (k : ℕ) := Fin (A k) × Fin (W k)
/-- Horner index, opcode, charged descriptor ordinal, query, shift,
free descriptor (owner and cuts). Unused fields are empty. -/
abbrev Pin := Tally × Tally × Tally × Tally × Tally × Tests.Frame
abbrev Packet := Pin × List Key

variable {k : ℕ}

def pin (b : Block k) : Pin :=
  (tally b.1,match b.2 with
    | .start => (tally 0,[],[],[],[])
    | .pencil => (tally 1,[],[],[],[])
    | .prepare i d s => (tally 2,tally i,tally d,tally s.val,[])
    | .collect i d s => (tally 3,tally i,tally d,tally s.val,[])
    | .source f => (tally 4,[],[],[],Tests.fixedFrame f)
    | .deliver f => (tally 5,[],[],[],Tests.fixedFrame f)
    | .commit f => (tally 6,[],[],[],Tests.fixedFrame f)
    | .horner => (tally 7,[],[],[],[])
    | .finish => (tally 8,[],[],[],[]))

def req (rs : List (Lane k)) (x : Block k) : List (Request k) :=
  match x.2 with
  | .prepare _ _ b => chargedCommonRequests (scratchLabel k) b
  | .source f => rs.flatMap (fun r => generatedSourceRequests f r.1 r.2)
  | .deliver f => rs.flatMap (fun r => (generatedTargetAxes f r.1).map (fun a => (a, role r.1 r.2)))
  | _ => []

def packet (rs : List (Lane k)) (x : Block k) : Packet := (pin x,(req rs x).map key)

def common (n i : ℕ) (v : Fin (p k + 1) × Fin (walshShiftCount k)) : List (Block k) :=
  [(n,.prepare i v.1.val v.2),(n,.collect i v.1.val v.2)]

def chargedAt (k n i : ℕ) := (scheduledChargedEntries k).flatMap (common n i)

def charged (k n : ℕ) := (List.range (chargedRectCount k)).flatMap (chargedAt k n)

def sides (n : ℕ) (f : Rect k) : List (Block k) :=
  [(n,.source f),(n,.deliver f),(n,.commit f)]

def pass (k n : ℕ) : List (Block k) :=
  [(n,.pencil)] ++ charged k n ++ (freeList k).flatMap (sides n) ++ [(n,.horner)]

def plan (k : ℕ) : List (Block k) :=
  [(walshWindowDegree k,.start)] ++
  (scheduledDescending (walshWindowDegree k)).flatMap (pass k) ++ [(0,.finish)]

theorem chargedAt_eq (rs : List (Lane k)) (n i : ℕ) :
    (chargedAt k n i).flatMap (req rs) = scheduledChargedRequests (scratchLabel k) := by
  simp only [chargedAt,List.flatMap_assoc,common,List.flatMap_cons,List.flatMap_nil,req,
    List.append_nil,scheduledChargedRequests]

theorem charged_eq (rs : List (Lane k)) (n : ℕ) :
    (charged k n).flatMap (req rs) = (chargedList k).flatMap fun _ => scheduledChargedRequests (scratchLabel k) := by
  simp only [charged,List.flatMap_assoc,chargedAt_eq]
  simp only [List.flatMap_def,List.map_const',List.length_range]
  rfl

theorem sides_eq (rs : List (Lane k)) (n : ℕ) (f : Rect k) :
    (sides n f).flatMap (req rs) = freeRequests rs f := by
  simp only [sides,List.flatMap_cons,List.flatMap_nil,req,List.append_nil,freeRequests]

theorem pass_eq (rs : List (Lane k)) (n : ℕ) :
    (pass k n).flatMap (req rs) =
      (chargedList k).flatMap (fun _ => scheduledChargedRequests (scratchLabel k)) ++
        (freeList k).flatMap (freeRequests rs) := by
  simp only [pass,List.flatMap_append,charged_eq,List.flatMap_assoc,sides_eq,List.flatMap_cons,
    List.flatMap_nil,req,List.nil_append,List.append_nil]

theorem plan_eq (rs : List (Lane k)) : (plan k).flatMap (req rs) = orderedWith rs := by
  simp only [plan,List.flatMap_append,List.flatMap_assoc,pass_eq,List.flatMap_cons,
    List.flatMap_nil,req,List.nil_append,List.append_nil,orderedWith]

theorem ordered (k : ℕ) :
    (plan k).flatMap (req (scheduledFreeRoles k)) = scheduledOrderedRectangleRequests k := by
  rw [plan_eq,orderedWith_eq]

def visits (src : CoreSource) (rs : List (Lane k)) (x : Block k) := (req rs x).map (tag src)

theorem plan_visits (p : Parent) (src : CoreSource) :
    (plan p.k).flatMap (visits src (scheduledFreeRoles p.k)) = p.predictorVisits src := by
  rw [Parent.predictorVisits,← ordered,List.map_flatMap]; rfl

theorem same (p : Parent) (prog : p.Programs) (src : CoreSource) (x : Block p.k) :
    Same p prog (visits src (canonical p.k) x) (visits src (scheduledFreeRoles p.k) x) := by
  rcases x with ⟨n,h⟩
  cases h <;> try exact Same.refl _
  · simp only [visits,req,List.map_flatMap]
    exact factor p prog _ (by simp [generatedSourceRequests,tag]) (canonical_perm p.k)
  · simp only [visits,req,List.map_flatMap]
    exact factor p prog _ (by simp [tag]) (canonical_perm p.k)

#print axioms ordered
#print axioms plan_visits
#print axioms same
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
