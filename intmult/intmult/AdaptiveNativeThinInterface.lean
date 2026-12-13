/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinMeter
import AdaptiveNativeAstraMintSpeed

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

/-- Uniformity includes the clock parameter. The polynomial degree is fixed
before the clock parameter, never specialized to a particular packet. -/
structure Case where
  cutoff : ℕ
  parameter : ℕ
  H : Ready cutoff parameter
  i : WidePacket cutoff

namespace Case
variable (v : Case)
abbrev batch := B v.H v.i
abbrev R := v.batch.R
abbrev N := v.batch.N
abbrev count := v.batch.span * v.batch.S
abbrev p := prime v.parameter v.i

def source := (v.H.clock.radices.metaStock.pair
  ((Plan.stored (physicalPlan v.H) (Plan.predict (physicalPlan v.H) (Plan.input (physicalPlan v.H)))).pair
  (Plan.stored (physicalPlan v.H) (Plan.input (physicalPlan v.H))))).get v.i

def target := Plan.repaired (physicalPlan v.H) v.i
abbrev beginLoop (b : Bool) := start v.H b v.i
abbrev endLoop (b : Bool) := finish v.H b v.i
end Case

structure Locals : Prop where
  form : Fast Case.R Case.N Case.source (fun v => v.beginLoop false)
  recover : Fast Case.R Case.N (fun v => v.endLoop false) (fun v => v.beginLoop true)
  deposit : Fast Case.R Case.N (fun v => v.endLoop true) Case.target

variable {cutoff parameter : ℕ} {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]

def Metered (parameter : ℕ) (x : WidePacket cutoff → X) (y : WidePacket cutoff → Y) :=
  ∃ r : FrameStage (WidePacket cutoff) (fun i => send (x i)) (fun i => send (y i)),
    Nonempty (FieldMeter r parameter)

theorem Metered.seq {x : WidePacket cutoff → X} {y : WidePacket cutoff → Y} {z : WidePacket cutoff → Z}
    (h : Metered parameter x y) (k : Metered parameter y z) : Metered parameter x z := by
  obtain ⟨r,⟨a⟩⟩ := h
  obtain ⟨s,⟨b⟩⟩ := k
  exact ⟨r.seq s,a.seq b⟩

theorem Metered.localTask {x : WidePacket cutoff → X} {y : WidePacket cutoff → Y}
    {t : WidePacket cutoff → ℕ}
    (h : BoundedTask t t (fun i => send (x i)) (fun i => send (y i)))
    (price : ∃ K, ∀ i, t i ≤ K * Entry.allowance parameter i) : Metered parameter x y := by
  let r := FrameStage.ofBoundedTask h
  obtain ⟨K,hK⟩ := price
  refine ⟨r,⟨⟨?_,0,0,le_rfl,?_,1,le_rfl,0,?_,?_⟩⟩⟩
  · intro i q hq; exact False.elim (List.not_mem_nil hq)
  · intro i; simp [show r.calls i = [] from rfl]
  · intro i q hq; exact False.elim (List.not_mem_nil hq)
  · obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost h
    refine ⟨C*(K+K+1),fun i => (hC i).trans ?_⟩
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (hK i) (hK i)) (Entry.allowance_pos _ _))

abbrev atCase (H : Ready cutoff parameter) (i : WidePacket cutoff) : Case := ⟨cutoff,parameter,H,i⟩

theorem join (H : Ready cutoff parameter)
    (front : Metered parameter (Case.source ∘ atCase H) (start H false))
    (middle : Metered parameter (finish H false) (start H true))
    (back : Metered parameter (finish H true) (Case.target ∘ atCase H))
    (gates : ∀ b, ∃ s : Gate H b, Paid s) : Plan.RunsRepair (physicalPlan H) := by
  obtain ⟨s,hs⟩ := gates false
  obtain ⟨t,ht⟩ := gates true
  have a : Metered parameter (start H false) (finish H false) := ⟨loop s,hs.metered⟩
  have b : Metered parameter (start H true) (finish H true) := ⟨loop t,ht.metered⟩
  exact (((front.seq a).seq middle).seq b).seq back

#print axioms Metered.localTask
#print axioms join
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
