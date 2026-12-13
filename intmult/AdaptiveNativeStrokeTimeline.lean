/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplayCost
import AdaptiveNativeAstraMintRoll

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

/-- The interpreter index includes the actual arriving state. Only the
instruction (not that state) will be copied to the instruction tape. -/
abbrev Occ := Σ i : WidePacket cutoff, Cell H i × Atom H i
abbrev arrival (u : Occ H) := u.2.1.code
abbrev departure (u : Occ H) := (advance H u.1 u.2.1 u.2.2).code
abbrev toll (u : Occ H) := paidCalls u.1
  (singles H u.1 (u.2.2.calls.map (entry H u.1 u.2.1)))

variable (i : WidePacket cutoff)

def timeline : Cell H i → List (Atom H i) → List (Occ H)
  | _, [] => []
  | x, g::gs => ⟨i,x,g⟩ :: timeline (advance H i x g) gs

theorem chronological (x : Cell H i) (gs : List (Atom H i)) :
    OpenFold.Chain (arrival H) (departure H) x.code (timeline H i x gs) (walk H i x gs).code := by
  induction gs generalizing x with
  | nil => exact .nil _
  | cons g gs ih =>
    rw [timeline,walk,List.foldl_cons]
    have rest := ih (advance H i x g)
    unfold walk at rest
    exact OpenFold.Chain.cons (x := arrival H) (y := departure H) (⟨i,x,g⟩ : Occ H)
      (l := timeline H i (advance H i x g) gs)
      (z := (gs.foldl (advance H i) (advance H i x g)).code) rest

def journey (x : Cell H i) (gs : List (Atom H i)) : OpenFold.Path (arrival H) (departure H) :=
  ⟨x.code,timeline H i x gs,(walk H i x gs).code,chronological H i x gs⟩

theorem timeline_input {X : Type} (tag : ∀ i, Atom H i → X) (x : Cell H i) (gs : List (Atom H i)) :
    (timeline H i x gs).map (fun u => tag u.1 u.2.2) = gs.map (tag i) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => rw [timeline,List.map_cons,List.map_cons,ih]

theorem timeline_packet (x : Cell H i) (gs : List (Atom H i)) {u : Occ H}
    (h : u ∈ timeline H i x gs) : u.1 = i := by
  induction gs generalizing x with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons g gs ih =>
    rw [timeline,List.mem_cons] at h
    rcases h with rfl|h
    · rfl
    · exact ih _ h

theorem timeline_length (x : Cell H i) (gs : List (Atom H i)) :
    (timeline H i x gs).length = gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => rw [timeline,List.length_cons,List.length_cons,ih]

/-- Exact list equality, including repeated paid exchanges. This is the
same list as the one in `replayTariff`, not its cardinality or a permutation. -/
theorem timeline_paid (x : Cell H i) (gs : List (Atom H i)) :
    (timeline H i x gs).flatMap (toll H) = paidCalls i (singles H i (entries H i x gs)) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline,List.flatMap_cons,ih,entries]
    simp only [paidCalls,singles,List.flatMap_append,toll]

#print axioms chronological
#print axioms timeline_input
#print axioms timeline_packet
#print axioms timeline_length
#print axioms timeline_paid
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
