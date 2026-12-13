/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplayCost
import AdaptiveNativeStrokeSingleRibbon

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
section
variable (i : WidePacket cutoff)

/-- Local work is applied before entering the plate. For a paid letter the
row is untouched; for a free gate the plate has an empty physical plan. -/
def prepared (x : Cell H i) (g : Atom H i) : Cell H i :=
  match g.calls with
  | [] => free H i g x
  | _::_ => x

def mixedRow (x : Cell H i) (g : Atom H i) : EntryRow H i :=
  ⟨prepared H i x g,g.calls,by
    have h : 0 < a (Jb H i) := by
      have e := actual_pos H i
      rw [exact_count] at e
      exact Nat.pos_of_mul_pos_left e
    cases g <;> first | exact h | exact Nat.zero_le _⟩

def mixedCalls (x : Cell H i) (g : Atom H i) :=
  paidCalls i (singles H i (g.calls.map (entry H i x)))

theorem mixed_result (x : Cell H i) (g : Atom H i) :
    Walk.run (job_slack H.clock.radices i) (Program.compile i (mixedRow H i x g)) =
      (advance H i x g).code := by
  cases g <;> rfl

theorem mixed_trace (x : Cell H i) (g : Atom H i) :
    Batch.calls (job_slack H.clock.radices i)
      ([Program.compile i (mixedRow H i x g)].flatMap (Walk.demands (job_slack H.clock.radices i))) =
      mixedCalls H i x g := by
  have paid (w : Letter H i) :
      (one H i x w).plates.calls i = Batch.calls (job_slack H.clock.radices i)
        ([Program.compile i (entry H i x w)].flatMap (Walk.demands (job_slack H.clock.radices i))) := by
    unfold Walk.Plates.calls Walk.Plates.visits Program.plates
    simp only [here,List.map_singleton]
  unfold mixedCalls singles paidCalls
  cases g <;> simp only [AstraPivot.Gate.calls,List.map_nil,List.map_singleton,List.flatMap_nil,
    List.flatMap_singleton,paid,entry] <;> rfl
end

variable {I : Type} (w : I → WidePacket cutoff) (x : ∀ j, Cell H (w j)) (g : ∀ j, Atom H (w j))

def mixedVisits : Visits H.clock.radices w where
  rows j := [Program.compile (w j) (mixedRow H (w j) (x j) (g j))]
  bound j := by
    have := positive H.clock.radices (w j)
    simp only [List.length_singleton]; omega

/-- A single open command handles every interleaving, with no dummy
recursive exchange on local transitions. -/
theorem mixedRibbon (e : ℕ) : Ribbon (fun j => budget parameter e (w j))
    (fun j => ((score H).context (w j),[Program.addresses (w j) (mixedRow H (w j) (x j) (g j))]))
    (fun j => (advance H (w j) (x j) (g j)).code)
    (fun j => mixedCalls H (w j) (x j) (g j)) := by
  have h := ((mixedVisits H w x g).ribbon e).post List.flatten Easy.flatten
  have eq : (mixedVisits H w x g).calls = fun j => mixedCalls H (w j) (x j) (g j) :=
    funext (fun j => mixed_trace H (w j) (x j) (g j))
  rw [eq] at h
  have he : (mixedVisits H w x g).raw = fun j =>
      [Program.addresses (w j) (mixedRow H (w j) (x j) (g j))] := by
    funext j
    simp only [Visits.raw,Visits.input,mixedVisits,List.map_singleton,Program.compile,
      Walk.emit,Walk.bare,Program.addresses,List.map_map]
    rfl
  rw [he] at h
  refine h.out_eq ?_
  intro j
  simp only [Visits.output,mixedVisits,List.map_singleton,List.flatten_singleton,mixed_result]

#print axioms mixed_result
#print axioms mixed_trace
#print axioms mixedRibbon
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
