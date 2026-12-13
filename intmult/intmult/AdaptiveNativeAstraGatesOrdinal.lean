/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesLive

/-! Relate the j-th scheduled letter, not just membership or a total count,
to its reached singleton Program. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 95000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

variable {E A D : Type}

def Singles (l : List (EntryRow H i)) := ∀ d ∈ l, ∃ t, d = entry H i d.src t

theorem singles_entries (x : Cell H i) (ts : List (Atom H i)) : Singles H i (entries H i x ts) := by
  induction ts generalizing x with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    intro d hd
    rw [entries,List.mem_append] at hd
    rcases hd with hd|hd
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨w,rfl⟩
    · exact ih _ _ hd

theorem singles_record (h : Handler H i E) (t : StageScript.Program (Instr H i) E A D)
    (X : A → Cell H i) : Singles H i (record H i h t X).2 := by
  induction t with
  | table => exact fun _ h => False.elim (List.not_mem_nil h)
  | @route A D fa fd src op =>
    intro d hd
    change d ∈ routeRows H i src op X at hd
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hd
    exact singles_entries H i (X (src k)) (emit H i (op k)) _ hk
  | seq t w ih ik =>
    intro d hd
    change d ∈ (record H i h t X).2 ++ (record H i h w (record H i h t X).1).2 at hd
    exact (List.mem_append.mp hd).elim (ih X d) (ik _ d)

theorem at_letter (l : List (EntryRow H i)) (hs : Singles H i l) (j : ℕ)
    (w : Letter H i) (e : (l.flatMap EntryRow.ops)[j]? = some w) :
    ∃ x, l[j]? = some (entry H i x w) := by
  induction l generalizing j with
  | nil => simp at e
  | cons d l ih =>
    obtain ⟨q,hq⟩ := hs d (List.mem_cons_self ..)
    have hx : d.ops = [q] := congrArg EntryRow.ops hq
    rw [List.flatMap_cons,hx,List.singleton_append] at e
    cases j with
    | zero =>
      have he : q = w := Option.some.inj e
      subst w
      exact ⟨d.src,congrArg some hq⟩
    | succ j => exact ih (fun a h => hs a (List.mem_cons_of_mem _ h)) j e

#print axioms singles_record
#print axioms at_letter
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
