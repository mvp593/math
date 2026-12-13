/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartQuery
import AdaptiveNativeMakeRun
import AdaptiveNativeLabelInvariant

/-! Incoming and outgoing stock for production canonical residue words or
`inject`ed bits. Every occupied, padded, and spectator ordinal is included. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLabelWire NativeTileInject NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

/-- Finite ordinal transport uses only equalities of lengths. -/
def transport {M N : ℕ} (e : M = N) (p : Equiv.Perm (Fin N)) : Equiv.Perm (Fin M) :=
  ((finCongr e).trans p).trans (finCongr e).symm

theorem serialize_transport {M N : ℕ} (e : M = N) (p : Equiv.Perm (Fin N))
    (x : Fin M → Word) :
    serialize (fun k => x (Fin.cast e.symm (p k))) = serialize (x ∘ transport e p) := by
  subst N; rfl

theorem serialize_bits (l : List Bool) :
    serialize (fun i : Fin l.length => bitWord (l.get i)) = inject l :=
  List.ofFn_getElem_eq_map l (fun b => [bitWord b])

theorem born_width {n p d : ℕ} [NeZero p] (x : Fin n → ZMod p)
    (h : ∀ r ∈ residueBuffer x, ∀ w ∈ r, w.length ≤ d) (k : Fin n) :
    (born (x k).val).length ≤ d :=
  h _ (List.mem_ofFn.mpr ⟨k,rfl⟩) _ List.mem_cons_self

namespace Input
variable (D : Radices cutoff parameter)

abbrev Slots := (i : WidePacket cutoff) → Fin (m (D.job i))

def first : Slots D := fun i => ⟨0,m_pos (D.job i)⟩

def initialTicket (j : StrideStage cutoff parameter) (k : Fin (m j)) : Ticket j :=
  ⟨k,fun a => bitWord ((bits (strideLabels j)).get a),fun _ => Nat.succ_pos _⟩

def bitsTicket (k : Slots D) : Ticket.Family D := fun i => initialTicket (D.job i) (k i)

end Input

namespace Residue
open NativeFieldZmod
variable (c : Clock cutoff parameter)

abbrev Family := (i : WidePacket cutoff) → Bank c i

theorem size_eq (i : WidePacket cutoff) :
    (destBits c i).length = (bits (strideLabels (c.radices.job i))).length :=
  bits_retarget_length _

def Qbank (k : Input.Slots c.radices) (i : WidePacket cutoff) :=
  transport (size_eq c i) (Q (c.radices.job i) (k i))

def query (k : Input.Slots c.radices) (x : Family c) : Family c :=
  fun i => x i ∘ Qbank c k i

def ask (k : Input.Slots c.radices) (x : Family c) : Ticket.Family c.radices := fun i =>
  ⟨k i,fun a => born (x i (Fin.cast (size_eq c i).symm a)).val,fun _ =>
    (born_width (x i) (bankWidth c i (x i)) _).trans (wordCap_lo _)⟩

theorem input (k : Input.Slots c.radices) (x : Family c) (i : WidePacket cutoff) :
    (Ticket.input (ask c k x)).get i = (c.radices.context i,tally ((k i).val+1),residueBuffer (x i)) := by
  rw [Ticket.input_eq]
  exact congrArg (fun b => (c.radices.context i,tally ((k i).val+1),b))
    (serialize_reindex (size_eq c i).symm (fun a => born (x i a).val))

theorem output (k : Input.Slots c.radices) (x : Family c) (i : WidePacket cutoff) :
    (Ticket.output (ask c k x)).get i = residueBuffer (query c k x i) := by
  rw [Ticket.output_eq]
  exact serialize_transport (size_eq c i) (Q (c.radices.job i) (k i)) (fun a => born (x i a).val)

theorem read (k : Input.Slots c.radices) (x : Family c) (i : WidePacket cutoff)
    (a : Fin (destBits c i).length) :
    wordValZ _ (((((Ticket.output (ask c k x)).get i)[a.val]?).getD [])[0]?.getD []) =
      x i (Qbank c k i a) := by
  rw [output]; exact residueBuffer_read (query c k x i) a

#print axioms input
#print axioms output
#print axioms read
end Residue
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
