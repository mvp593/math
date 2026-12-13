/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartProgram

/-! Remove all compact headers from the program input by one flattened
generation, then split back at exactly the original list boundaries. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec Layout
open private fund from AdaptiveNativeAstraChartPlates
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

abbrev Bare := List (Tally × Tally) × TapeBuffer

def bare (w : wire) : Bare := (w.1.map Prod.snd,w.2)
def slotsOf (l : List Bare) := (l.map Prod.fst).flatten

def attachAll (z : List Compact × List Bare) : List wire :=
  let tickets := zipFair default default (z.1,slotsOf z.2)
  let groups := (Piecework.segment (z.2.map fun r => Code.ruler r.1) tickets).1
  zipFair [] [] (groups,z.2.map Prod.snd)

theorem bare_easy : Easy bare := (Easy.fst.compose Easy.snd.mapping).pair Easy.snd

theorem slots_easy : Easy slotsOf := Easy.fst.mapping.compose Easy.flatten

theorem attachAll_easy : Easy attachAll := by
  have ht : Easy (fun z : List Compact × List Bare => zipFair default default (z.1,slotsOf z.2)) :=
    (Easy.fst.pair (Easy.snd.compose slots_easy)).compose (easy_zip _ _)
  have hu : Easy (fun z : List Compact × List Bare => z.2.map fun r => Code.ruler r.1) :=
    Easy.snd.compose (Easy.ruler Easy.fst).mapping
  exact ((Piecework.easySegment hu ht).fstCompose.pair (Easy.snd.compose Easy.snd.mapping)).compose (easy_zip [] [])

variable {j : NativeStrideGather.StrideStage cutoff parameter}

private theorem push (l : List (Job j)) :
    slotsOf ((l.map emit).map bare) = ((l.flatMap Job.plan).map tick).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold slotsOf at ih ⊢
    rw [List.map_cons,List.map_cons,List.map_cons,List.flatten_cons,ih,List.flatMap_cons,List.map_append,List.map_append]
    rfl

theorem attachAll_eq (l : List (Job j)) :
    attachAll (List.replicate (l.flatMap Job.plan).length (compact j),(l.map emit).map bare) = l.map emit := by
  let t := l.flatMap Job.plan
  have h := fair (fun _ => compact j) (fun b : Move j => (tick b).2) t default default
  rw [List.map_const'] at h
  have hh : zipFair default default (List.replicate t.length (compact j),(t.map tick).map Prod.snd) = t.map tick := by
    rw [List.map_map]; exact h
  have h₁ : ((l.map emit).map bare).map (fun b => Code.ruler b.1) =
      ((l.map emit).map Prod.fst).map (tally ∘ List.length) := by
    simp only [List.map_map]; apply List.map_congr_left; intro d _
    change Code.ruler ((emit d).1.map Prod.snd) = tally (emit d).1.length
    rw [← recover_tally (Code.ruler _),Code.ruler_length,List.length_map]
  have h₂ : t.map tick = ((l.map emit).map Prod.fst).flatten := by
    unfold t; clear h hh h₁ t; induction l with
    | nil => rfl
    | cons b l ih => rw [List.map_cons,List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,ih]
  have h₃ : ((l.map emit).map bare).map Prod.snd = (l.map emit).map Prod.snd := by rw [List.map_map]; rfl
  unfold attachAll; dsimp only
  rw [push,hh,h₁,h₂,Piecework.prescribed,h₃,fair]
  exact List.map_id _

#print axioms attachAll_easy
#print axioms attachAll_eq
end
end AdaptiveTape.NativeAstraChart.Slab.Walk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
