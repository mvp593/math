/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCast

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
open NativeSite.AstraMint Filter
open private repairScanPayload from AdaptiveWalshTapeRepairRows
open private PackedRepairHeader walshRepairHeader_dom from AdaptiveWalshTapeRepairSolve
noncomputable section
set_option maxHeartbeats 580000

structure Stub where
  k : ℕ
  sign : Fin (walshQueryCount k) → ZMod 2
  clean : ∀ j : Check k, liftFactor j = 2 ^ walshScaledScale k j.val

namespace Stub
abbrev Input := PackedRepairHeader × Tally × Tally
def src (p : Stub) := (p.k,List.ofFn (fun j => p.sign j == 1))
def input (p : Stub) : Input := (generatedWalshRepairHeader p.src,
  tally (walshShiftCount p.k),tally (walshRepairChecks p.k))
def ticket (p : Stub) (i : Check p.k) : Ticket := ⟨p.k,p.sign,i,p.clean⟩
def slices (r : Bool) (p : Stub) := List.ofFn (fun i => Ticket.slice r (p.ticket i))
def scale (p : Stub) := walshBatchWidth p.k

theorem gauge : Dom scale (fun p => size p.input) := by
  have h : Dom scale (fun p => walshRepairRowsScale p.src) := by
    refine ⟨1,48,fun p => ?_⟩
    obtain ⟨a,b,c,d,e⟩ := small_axes p.k
    unfold walshWindowDegree at e
    simp only [walshRepairRowsScale,walshRepairBankScale,repairScanPayload,src,scale,size_prod,
      size_word,size_tally,tally_length,List.length_ofFn,pow_one]
    omega
  have g := (walshRepairHeader_dom.map src).sub h
  refine (g.add ((Dom.const _ 8).mul ((Dom.base _).add (Dom.const _ 1)))).mono ?_
  intro p
  obtain ⟨a,b,_⟩ := small_axes p.k
  change size (generatedWalshRepairHeader p.src)+size (tally (walshShiftCount p.k),tally (walshRepairChecks p.k))+1 ≤ _
  simp only [size_prod,size_tally,tally_length,scale]; omega

def reg : Regime Stub := ⟨scale,send ∘ input,gauge⟩
theorem data : reg.Has input := Regime.self

theorem allRows (r : Bool) : reg.Has (slices r) := by
  have n : Realizes reg (fun p => walshRepairChecks p.k) := data.ez Easy.snd.sndCompose
  refine tab n (fun p i => Ticket.slice r (p.ticket i)) ?_
  intro J s u a j hj
  let f (l : J) := (u l).ticket (j l)
  have h : s.Has (fun l => (f l).input) :=
    ((a.has data).pair (show s.Has (fun l => tally (j l).val) from hj)).ez
      (show Easy (fun q : Input × Tally => (q.1.1,q.1.2.1,q.1.2.2,q.2)) by fun_prop)
  exact Regime.Small.chain h ((Task.BT.map (Ticket.produce r) f).mono a.scale)

theorem service (r : Bool) : ∃ n, (∀ p : Stub, n ≤ p.k → size p.input + size (slices r p) ≤ p.k) ∧
    ∀ {I : Type} (p : I → Stub), (∀ i, n ≤ (p i).k) →
      BoundedTask (fun i => (p i).k) (fun i => (p i).k)
        (fun i => send (p i).input) (fun i => send (slices r (p i))) := by
  have run := allRows r
  have sz := NativeSite.AstraMint.extent run
  obtain ⟨t,ht,h⟩ := run
  obtain ⟨n,hn⟩ := poly_fits Stub.k ((gauge.add ht).add sz)
  refine ⟨n,fun p hp => ?_,?_⟩
  · have := hn p hp; omega
  intro I p hp
  refine ((BoundedTask.of_time h).on p).mono ?_ ?_ <;> intro i
  · have := hn _ (hp i); omega
  · change size (p i).input+t (p i) ≤ _
    exact (Nat.le_add_right ..).trans (hn _ (hp i))

#print axioms service
end Stub
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
