/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartStencil

/-! Zip a binary mask with actual reserve tickets in physical order;
no encoded slot addresses come from callers. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Code Bits Strip.Dims
open OAI.Computability.NearSquareRoot.Interchange
open NativeStrideGather Layout AstraPivot Walk
noncomputable section
set_option maxHeartbeats 740000
open scoped Classical
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter} (ha : a j = hammingReserve p k)

abbrev Fingers := Word × TapeBuffer
abbrev Item (j : StrideStage cutoff parameter) (p k : ℕ) := Face p k × Row j

def retain (z : Bool × Tick) : Stencil := bif z.1 then [z.2] else []

def snip (z : Stencil × Fingers) : wire :=
  ((lock retain false default (z.2.1,z.1)).flatten,z.2.2)

def bulk := lock snip ([] : Stencil) (default : Fingers)

theorem snip_easy : Easy snip := by
  have h : Easy retain := Easy.ifst (Easy.const []) (show Easy (fun v : Tick => [v]) by fun_prop)
  have hl : Easy (fun z : Stencil × Fingers => lock retain false default (z.2.1,z.1)) :=
    Easy.compose (by fun_prop) (easy_lock _ h _ _)
  exact (hl.compose Easy.flatten).pair (Easy.snd.compose Easy.snd)

theorem bulk_easy : Easy bulk := easy_lock _ snip_easy _ _

def axes := (List.finRange (a j)).map (slot ha).symm

def bitsOf (F : Face p k) : Word := (axes ha).map fun b => decide (F b)

def fingers (d : Item j p k) : Fingers := (bitsOf ha d.1,d.2.code)

def job (d : Item j p k) : Job j := ⟨d.2,moves ha d.1,few ha d.1⟩

theorem flags_length (F : Face p k) : (bitsOf ha F).length = a j := by simp [bitsOf,axes]

theorem stencil_eq : stencil j = (axes ha).map (tick ∘ cross ha) := by
  simp [axes,stencil,cross,List.map_map,Function.comp_def]

private theorem select_list {U : Type} (l : List U) (f : U → Bool) (t : U → Tick) :
    (lock retain false default (l.map f,l.map t)).flatten = (l.filter f).map t := by
  rw [lock,fair,List.map_map]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.filter_cons]
    cases h : f a <;> simp [retain,h]

theorem snip_eq (d : Item j p k) : snip (stencil j,fingers ha d) = emit (job ha d) := by
  rw [stencil_eq ha]; unfold snip fingers bitsOf; dsimp only; rw [select_list]
  unfold emit job moves list axes; dsimp only; rw [List.map_map]

theorem bulk_eq (l : List (Item j p k)) :
    bulk (List.replicate l.length (stencil j),l.map (fingers ha)) = (l.map (job ha)).map emit := by
  have h := fair (fun _ : Item j p k => stencil j) (fingers ha) l ([] : Stencil) (default : Fingers)
  rw [List.map_const'] at h
  rw [bulk,lock,h,List.map_map,List.map_map]
  exact List.map_congr_left (fun d _ => snip_eq ha d)

theorem finger_cost (h : slack j) (d : Item j p k) : size (fingers ha d) ≤ 22*rate j := by
  have hv := d.2.size_le h
  have hs := (slots_le j).trans ((dim_le j).trans (paid j))
  have hp := (one_le j).trans (paid j)
  unfold slots at hs
  change size (bitsOf ha d.1)+size d.2.code + 1 ≤ _
  rw [size_word,flags_length]; omega

theorem source_size (h : slack j) (l : List (Item j p k)) :
    size (l.map (fingers ha)) ≤ 23*(l.length*rate j)+1 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons,size_cons,List.length_cons,Nat.succ_mul l.length,Nat.mul_add]
    have := finger_cost ha h d; have := (one_le j).trans (paid j); omega

#print axioms snip_easy
#print axioms bulk_eq
#print axioms source_size
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
