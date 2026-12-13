/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartGrid
import AdaptiveNativeAstraChartPass

/-! Uniform pack/unpack commands for one positive cross query.  `caps`
is materialized by `Code.generate` exactly once and parked over the callback. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
noncomputable section
set_option maxHeartbeats 1200000

structure Sheet where
  a : Panel
  d : ℕ
  x : Fin (a.live * a.p.w) → Word
  bound : ∀ k, (x k).length ≤ d

namespace Sheet
variable (s : Sheet)

abbrev payload := s.a.packed s.d s.x
abbrev cut := s.payload.cut
abbrev child := s.cut.child
abbrev N := s.a.live*s.a.p.w
abbrev packetCost := AdaptivePacketDirect.volume s.payload.parent

abbrev Raw := (Slice.Ticket × Header) × Tally × List Tally × Tally × TapeBuffer
abbrev Saved := Tally × List Tally
abbrev Dispatch := (Slice.Ticket × Header × Rows) × Saved

def raw : Raw := ((s.cut.ticket,s.cut.parentHeader),tally (2*s.a.p.rows.count),
    List.replicate s.a.live (tally s.a.p.w),tally (2*s.d),serialize s.x)

def saved : Saved := (tally s.a.live,caps s.N s.d)
def result := serialize (s.x ∘ extendPerm s.a.perm s.a.p.w)

def load (z : Raw × List Tally) : Dispatch :=
  let packed := rowPack (z.1.2.2.1,z.2,z.1.2.2.2.2)
  ((z.1.1.1,z.1.1.2,(cutLists (z.1.2.1,packed ++ packed)).1),ruler z.1.2.2.1,z.2)

def unload (z : Rows × Saved) : TapeBuffer :=
  rowUnpack (z.2.2,(cutLists (z.2.1,z.1)).1)

theorem load_easy : Easy load := by
  have p : Easy (fun z : Raw × List Tally => rowPack (z.1.2.2.1,z.2,z.1.2.2.2.2)) :=
    Easy.compose (by fun_prop) rowPack_easy
  unfold load
  dsimp only
  apply Easy.pair
  · apply Easy.pair (by fun_prop); apply Easy.pair (by fun_prop)
    apply Easy.fstCompose; apply easy_cut
    apply Easy.pair (by fun_prop)
    fun_prop
  · fun_prop

theorem unload_easy : Easy unload := by
  have h : Easy (fun z : Rows × Saved => (z.2.2,(cutLists (z.2.1,z.1)).1)) := by
    apply Easy.pair (by fun_prop); apply Easy.fstCompose; apply easy_cut; fun_prop
  exact h.compose rowUnpack_easy

theorem load_eq : send (load (s.raw,caps s.N s.d)) = .fork s.cut.input (send s.saved) := by
  simp only [load,raw,cutLists,tally_length,N,rowPack_encode]
  have he : ruler (List.replicate s.a.live (tally s.a.p.w)) = tally s.a.live := by
    simp [ruler,tally]
  rw [he,send_prod,s.payload.child_input]; rfl

theorem unload_eq : unload (s.payload.reply,s.saved) = s.result := by
  simp only [unload,saved,cutLists,tally_length]
  exact s.a.callback_decode s.x s.bound

theorem caps_le : s.N * (2*s.d) ≤ s.packetCost := by
  unfold N packetCost
  rw [Panel.Payload.parent_volume, Nat.mul_assoc]
  exact (Nat.mul_le_mul s.a.hi (Nat.le_succ s.payload.w)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem reply_le : size s.payload.reply ≤ 2 * (s.packetCost + 1) := by
  have hh := AdaptivePacketDirect.input_count s.cut.result
  have hp : s.cut.result.input.count = s.cut.result.description.count +
      (Slice.payload s.cut.result).count + 1 := rfl
  rw [hp,s.cut.resultPayload,s.payload.child_output] at hh
  exact (show size s.payload.reply ≤ s.cut.result.description.count +
      (send s.payload.reply).count + 1 from
    (Nat.le_add_left _ _).trans (Nat.le_succ _)).trans hh

variable {I X : Type} [Codec X] {E : I → ℕ} {v : I → Sheet} {u : I → X}

theorem front (h : Pass E u (fun i => (v i).raw)) (hv : Fits E (fun i => (v i).packetCost)) :
    BoundedTask E E (fun i => send (u i))
      (fun i => .fork (v i).cut.input (send (v i).saved)) := by
  have hn : Pass E u (fun i => tally (v i).N) := by
    apply (h.post (fun z => ruler z.2.2.2.2) (by fun_prop)).eq
    intro i; rw [← recover_tally (ruler _),ruler_length]; simp [raw,serialize,N]
  have hd : Pass E u (fun i => tally (2*(v i).d)) :=
    h.post (fun z => z.2.2.2.1) (by fun_prop)
  have hc := Pass.duplicate hn hd (hv.mono fun i => (v i).caps_le)
  have ht := (h.pair hc).post load load_easy
  exact BoundedTask.conform ht (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => (v i).load_eq)

theorem back (hv : Fits E (fun i => (v i).packetCost))
    (hs : Fits E (fun i => size (v i).saved)) :
    BoundedTask E E (fun i => .fork (v i).child.output (send (v i).saved))
      (fun i => send (v i).result) := by
  have hr : Fits E (fun i => size (v i).payload.reply) :=
    (hv.succ.scale 2).mono (fun i => (v i).reply_le)
  have hsz : Fits E (fun i => size ((v i).payload.reply,(v i).saved)) := by
    simp only [size_prod]; exact (hr.add hs).succ
  have hu := Pass.easy (x := fun i => ((v i).payload.reply,(v i).saved)) hsz unload unload_easy
  exact BoundedTask.conform hu (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [(v i).payload.child_output]; rfl) (fun i => congrArg send (v i).unload_eq)

#print axioms front
#print axioms back
end Sheet
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
