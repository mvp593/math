/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRow
import AdaptiveNativeOpenFold

/-! Open, dependent paths of arbitrary slots. Only the initial row is
supplied: the next recursive packet always uses the preceding response. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeStrideGather InterchangeFrameExec Layout
noncomputable section
set_option maxHeartbeats 650000
variable {cutoff parameter : ℕ} {j : StrideStage cutoff parameter}

abbrev Tick := Compact × Tally × Tally
abbrev order (v : Leaf cutoff parameter) : Tick := v.wire.1
abbrev x (v : Leaf cutoff parameter) := v.wire.2
abbrev y (v : Leaf cutoff parameter) := v.sheet.result
abbrev openCmd := OpenFold.foldStage (ticket := order) (x := x) (y := y)
  (Batch.one (cutoff := cutoff) (parameter := parameter))
abbrev Path (cutoff parameter : ℕ) := OpenFold.Path (x (cutoff := cutoff) (parameter := parameter)) y
abbrev Move (j : StrideStage cutoff parameter) := Loc j × Loc j
variable (h : slack j)

def perform (v : Row j) (t : Move j) := v.permute h t.1 t.2

def answer (v : Row j) (l : List (Move j)) := l.foldl (perform h) v

def asks (v : Row j) : List (Move j) → List (Demand j)
  | [] => []
  | t::l => v.demand t.1 t.2 :: asks (perform h v t) l

def tick (t : Move j) : Tick := (compact j,tally t.1.val,tally t.2.val)

theorem len (v : Row j) (l : List (Move j)) : (asks h v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons t l ih => rw [asks,List.length_cons,List.length_cons,ih]

theorem chain (v : Row j) (l : List (Move j)) :
    OpenFold.Chain x y v.code ((asks h v l).map (Demand.leaf h)) (answer h v l).code := by
  induction l generalizing v with
  | nil => exact .nil _
  | cons t l ih => exact .cons ((v.demand t.1 t.2).leaf h) (ih (perform h v t))

def make (v : Row j) (l : List (Move j)) : Path cutoff parameter := ⟨_,_,_,chain h v l⟩

abbrev payload (q : Path cutoff parameter) := (q.schedule.map order,q.start)

theorem input (v : Row j) (l : List (Move j)) :
    payload (make h v l) = (l.map tick,v.code) := by
  suffices ((asks h v l).map (Demand.leaf h)).map order = l.map tick from congrArg (·,v.code) this
  induction l generalizing v with
  | nil => rfl
  | cons t l ih => rw [asks,List.map_cons,List.map_cons,List.map_cons,ih]; rfl

theorem trace (v : Row j) (l : List (Move j)) :
    openCmd.calls (make h v l) = Batch.calls h (asks h v l) := by
  change ((asks h v l).map (Demand.leaf h)).flatMap Batch.one.calls = _
  exact Batch.trace h _

theorem budget : ∃ K : ℕ, ∀ (j : StrideStage cutoff parameter) (h : slack j) (v : Row j)
    (l : List (Move j)), OpenFold.budget (ticket := order) (x := x) Batch.one
      (make h v l).schedule (make h v l).finish ≤ K*((l.length+1)*rate j) := by
  obtain ⟨C,hC⟩ := Batch.raw_cost (cutoff := cutoff) (parameter := parameter)
  refine ⟨C+26,fun j h v l => ?_⟩
  let bill := OpenFold.bill (ticket := order) (x := x) (y := y)
    (Batch.one (cutoff := cutoff) (parameter := parameter))
  have bb (d : Demand j) : bill (d.leaf h) ≤ C*rate j := by
    refine le_trans ?_ (hC j h d)
    change 100*(size (d.leaf h).wire.1 + size (d.leaf h).wire.2 + _ + 1) ≤
      100*(size (d.leaf h).wire + size (d.result h) + _ + 1)
    simp only [size_prod]; omega
  have b (s : List (Demand j)) : ((s.map (Demand.leaf h)).map bill).sum ≤ C*(s.length*rate j) := by
    induction s with
    | nil => simp
    | cons t s ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.add_comm (C*_)]
      exact Nat.add_le_add (bb t) ih
  have h₁ := b (asks h v l); rw [len] at h₁
  have h₂ := (answer h v l).size_le h
  have hp := (one_le j).trans (paid j)
  change 10 + size (answer h v l).code + (((asks h v l).map (Demand.leaf h)).map bill).sum ≤ _
  rw [Nat.add_mul,Nat.succ_mul,Nat.mul_add,Nat.mul_add]; omega

#print axioms chain
#print axioms input
#print axioms trace
#print axioms budget
end
end AdaptiveTape.NativeAstraChart.Slab.Walk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
