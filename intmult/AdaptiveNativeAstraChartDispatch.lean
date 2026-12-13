/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartSheet
import AdaptiveNativeStageLeft

/-! Exact ordered callback witness.  The only `.again` reads a packet
made from the reached escaped rows. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication.Code (Codec size send Tree)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1200000
variable {I X : Type} [Codec X] {E : I → ℕ} {v : I → Sheet} {u : I → X}

def jump (q : I → Packet) : FrameStage I (fun i => (q i).input) (fun i => (q i).output) where
  cmd := .again 0
  calls i := [q i]
  work _ := 1
  cells _ := 0
  stack _ := 0
  run i parent env time data depth ih deck base room := by
    have hh := (ih (q i) List.mem_cons_self deck base room).again0
    simpa [InterchangeSpace.childPeak,Nat.add_comm] using hh

theorem paid_stage {a b : I → Tree} (h : BoundedTask E E a b) :
    Fits E (FrameStage.ofBoundedTask h).localCost := by
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost h
  exact (((Fits.budget E).add (Fits.budget E)).succ.scale C).mono hC

theorem paid_seq {a b c : I → Tree} {r : FrameStage I a b} {s : FrameStage I b c}
    (hr : Fits E r.localCost) (hs : Fits E s.localCost) : Fits E (r.seq s).localCost :=
  ((hr.add hs).add (Fits.const _ 2)).mono (FrameStage.seq_localCost r s)

/-- The opening and closing syntax is uniform over *every* chosen query,
payload and header, not one command per pair of addresses. -/
theorem Sheet.dispatch (h : Pass E u (fun i => (v i).raw))
    (hv : Fits E (fun i => (v i).packetCost)) :
    ∃ r : FrameStage I (fun i => send (u i)) (fun i => send (v i).result),
      (∀ i, r.calls i = [(v i).child]) ∧ Fits E r.localCost := by
  have hfront := Sheet.front h hv
  have hout := (Pass.counts (x := u) (y := fun i => Tree.fork (v i).cut.input
    (send (v i).saved)) (E := E) hfront).2
  have hs : Fits E (fun i => size (v i).saved) := by
    apply hout.mono; intro i
    change size (v i).saved ≤ (v i).cut.input.count + size (v i).saved + 1
    omega
  have hready : BoundedTask E E (fun i => send (u i))
      (fun i => .fork (v i).child.input (send (v i).saved)) := by
    have hprep := (Slice.preparePacket.on (fun i => (v i).cut)).left (fun i => send (v i).saved)
    have ht := hfront.compose hprep
    obtain ⟨T,hT⟩ := ((Fits.budget E).add hv).succ
    obtain ⟨S,hS⟩ := (((Fits.budget E).add hv).add hs).succ
    refine ht.bound T S hT (fun i => ?_)
    exact le_trans (Nat.succ_le_succ (show max (E i) ((v i).packetCost + size (v i).saved) ≤
      E i + (v i).packetCost + size (v i).saved by omega)) (hS i)
  have hend := Sheet.back hv hs
  let mid := (jump (fun i => (v i).child)).onLeft (fun i => send (v i).saved)
  have hp : Fits E mid.localCost := by
    have hx : Fits E (fun i => (v i).child.input.count) := by
      have ht := (Pass.counts (x := u) (y := fun i => Tree.fork (v i).child.input
        (send (v i).saved)) (E := E) hready).2
      exact ht.mono fun i => (Nat.le_add_right _ _).trans (Nat.le_succ _)
    have hy : Fits E (fun i => (v i).child.output.count) := by
      have ht := (Pass.counts (x := fun i => Tree.fork (v i).child.output
        (send (v i).saved)) (y := fun i => (v i).result) (E := E) hend).1
      exact ht.mono fun i => (Nat.le_add_right _ _).trans (Nat.le_succ _)
    apply (((((Fits.const E 1).add hs).add hx).add hy).add (Fits.const E 100)).mono
    exact FrameStage.onLeft_localCost _ _
  exact ⟨_,fun i => rfl,paid_seq (paid_seq (paid_stage hready) hp) (paid_stage hend)⟩

#print axioms jump
#print axioms Sheet.dispatch
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
