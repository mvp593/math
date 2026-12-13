/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeScatter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 1024
variable {k a h : ℕ}

theorem neg_component (i : Bool) (x : Record k) : component i (-x) = -component i x := by
  have hf : Grid.focus (componentBits k) (-Grid.aspect x) := by
    simpa [Grid.focus,Grid.tiny] using Grid.aspect_f x
  have e := Grid.recovers _ hf
  rw [map_neg,Grid.back] at e
  simp only [component,e]
  cases i <;> simp [neg_div]

theorem component_act (s : Signed a) (i : Bool) (x : Addr a h → Record k) :
    (fun z => component i (s.act x z)) = s.act (fun z => component i (x z)) := by
  funext z; unfold Signed.act; split <;> simp [neg_component]

def part (i : Bool) (x : Grid.Cell) : ℤ := if i then x.im else x.re

theorem part_sum (i : Bool) (l : List Grid.Cell) : part i l.sum = (l.map (part i)).sum := by
  induction l with
  | nil => cases i <;> simp [part]
  | cons x l ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,← ih]
    cases i <;> simp [part]

theorem component_sum (i : Bool) (l : List (Record k))
    (hf : Grid.focus (componentBits k) (l.map Grid.aspect).sum) :
    component i l.sum = (l.map (component i)).sum := by
  have e := Grid.recovers _ hf
  rw [map_list_sum,List.map_map,show (Grid.wrapMap (componentBits k)) ∘ Grid.aspect = id from
    funext Grid.back,List.map_id] at e
  change (part i (Grid.aspect l.sum) : ℚ) / (2 : ℚ)^fractionBits k = _
  rw [e,part_sum,List.map_map]
  clear e hf
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    rw [ih]; rfl

variable {P : Parent} (v : View P) (x : Panel P) (i : Index P.k) (q : Query P.k)

def operands (z : Addr (A P.k) (H P.k P.s)) := (Gather.destinations (rowAt i)).map fun w =>
  x v.g v.t w q.2 (endpoint q.1 w false z)

def GatherFits := ∀ z, Grid.focus (componentBits P.k) ((operands v x i q z).map Grid.aspect).sum

def collected : Panel P := fun g t => collect (rowAt i) q.1 q.2 (x g t)

theorem gather_eq (hf : GatherFits v x i q) :
    (fun z => component v.part (collected x i q v.g v.t (scratchLabel P.k) q.2 z)) =
    (common_split P.k).wings.right.chart.act (sumQ (rowAt i) q.1 (extract v x) q.2) := by
  have h : (fun z => component v.part (operands v x i q z).sum) =
      sumQ (rowAt i) q.1 (extract v x) q.2 := by
    funext z; rw [component_sum _ _ (hf z),operands,List.map_map]; rfl
  rw [← h,← component_act]
  simp only [collected,collect,ite_true,and_self,operands]

#print axioms gather_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
