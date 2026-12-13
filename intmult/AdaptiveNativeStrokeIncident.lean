/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeInnerTest
import AdaptiveNativeStrokeOuterTest
import AdaptiveNativeStrokeLetterTest
import AdaptiveNativeStrokeBinaryEq

namespace AdaptiveTape.StrokeMinor.Incidence
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot
open LetterTest BinaryEqSlim32 InnerTest OuterTest
noncomputable section
set_option maxHeartbeats 850000
variable {h p k : ℕ} {hp : 0 < p}

/-- Every list of coordinates follows the numerical order, also when
the first active position has already been consumed. -/
def coords (P : Fin h → Prop) [DecidablePred P] : List {i // P i} :=
  (List.finRange h).filterMap fun i => if hi : P i then some ⟨i,hi⟩ else none

theorem mem_coords {P : Fin h → Prop} [DecidablePred P] (j : {i // P i}) : j ∈ coords P := by
  exact List.mem_filterMap.mpr ⟨j.val,List.mem_finRange _,by simp [j.property]⟩

abbrev BitKey := Tally × List Bool × Bool
abbrev RowKey := Enc BitKey
abbrev Row := List (List Bool)
abbrev Key := List (Tally × RowKey) × List (Tally × Row)

def bits (t : LetterRectangles.Key k) : BitKey := (tally t.1.val,List.ofFn t.2.1,t.2.2)
def row (x : FarRectangles.Word h k) : Row := List.ofFn fun i => List.ofFn (x i)

def rowKey (r : FarRectangles.Key h p k hp) : RowKey :=
  let a := FarRectangles.anchor hp r.1
  (tally a.val.val,List.ofFn r.2.1.1,List.ofFn r.2.1.2,
    (coords (fun i => i ∈ r.1.val.erase a.val)).map (fun j => (tally j.val.val,bits (r.2.2.1 j))),
    (coords (fun i => i ∉ r.1.val)).map (fun j => (tally j.val.val,List.ofFn (r.2.2.2 j))))

def key (r : FarRectangles.LabelKey h p k hp) : Key :=
  ((coords (fun i => i ∈ r.1.val)).map (fun j => (tally j.val.val,rowKey (r.2.1 j))),
    (coords (fun i => i ∉ r.1.val)).map (fun j => (tally j.val.val,row (r.2.2 j))))

def checkRow := innerTest letterTest boolListEq

theorem checkRow_eq (s : Bool) (r : FarRectangles.Key h p k hp) (x : FarRectangles.Word h k) :
    checkRow (s,rowKey r,row x) = true ↔ FarRectangles.Incident s r x := by
  apply innerTest_iff (encK := bits) (testLetter := letterTest) (eqT := boolListEq)
    letterTest_iff boolListEq_iff s r x
  · exact fun j => List.mem_map.mpr ⟨j,mem_coords j,rfl⟩
  · intro e he; obtain ⟨j,_,rfl⟩ := List.mem_map.mp he; exact ⟨j,rfl⟩
  · exact fun j => List.mem_map.mpr ⟨j,mem_coords j,rfl⟩
  · intro e he; obtain ⟨j,_,rfl⟩ := List.mem_map.mp he; exact ⟨j,rfl⟩

theorem equal (x y : FarRectangles.Word h k) : nestedListEq (row x,row y) = true ↔ x = y := by
  rw [nestedListEq_iff]
  refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
  funext i j
  have t := congrArg (fun l : Row => l[i.val]?) he
  simp only [row,List.getElem?_ofFn,Fin.isLt,dite_eq_left,Option.some.injEq] at t
  exact congrFun (ofFn_bool_inj.mp t) j

def check (q : Key × Bool × List Row) := outerTest checkRow nestedListEq (q.2.1,q.1.1,q.1.2,q.2.2)

theorem check_poly : Poly check := by
  have h : Poly checkRow := innerTest_poly _ _ letterTest_poly boolListEq_poly
  have prep : Poly (fun q : Key × Bool × List Row => (q.2.1,q.1.1,q.1.2,q.2.2)) := by fun_prop
  exact prep.compose (outerTest_poly h nestedListEq_poly)

theorem check_eq (s : Bool) (r : FarRectangles.LabelKey h p k hp) (x : FarRectangles.Label h k) :
    check (key r,s,List.ofFn fun i => row (x i)) = true ↔ FarRectangles.LabelIncident s r x := by
  apply outerTest_iff_incident (r := r) (x := x) (side := s) (encK := rowKey) (encA := row)
    (testI := checkRow) (testEq := nestedListEq) (I := FarRectangles.Incident (hp := hp)) checkRow_eq equal
  · exact fun i hi => List.mem_map.mpr ⟨⟨i,hi⟩,mem_coords _,rfl⟩
  · exact fun i hi => List.mem_map.mpr ⟨⟨i,hi⟩,mem_coords _,rfl⟩
  · intro e he; obtain ⟨⟨i,hi⟩,_,rfl⟩ := List.mem_map.mp he; exact ⟨i,hi,rfl⟩
  · intro e he; obtain ⟨⟨i,hi⟩,_,rfl⟩ := List.mem_map.mp he; exact ⟨i,hi,rfl⟩

#print axioms checkRow_eq
#print axioms check_poly
#print axioms check_eq
end
end AdaptiveTape.StrokeMinor.Incidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
