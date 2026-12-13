/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartNative
import AdaptiveNativeAstraChartSigned
import AdaptiveNativeAstraChartBridge

/-! End-to-end positive native chart regressions: a physical packet feeds
two ordered callbacks and a signed `ZMod` sweep. The theorem exposes the
physical point read as well as the exact two reached packets; it is not a
claim of the full predictor factorization. -/
namespace AdaptiveTape.NativeAstraChart.Signed
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLabelWire NativeTileInject NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices NativeFieldZmod
noncomputable section
set_option maxHeartbeats 720000
variable {cutoff parameter : ℕ}

abbrev Axis (j : StrideStage cutoff parameter) := Fin (bits (strideLabels j)).length

def sourceBit (j : StrideStage cutoff parameter) (p : ℕ) (i : Axis j) : ZMod p :=
  (digit ((bits (strideLabels j)).get i) : ℕ)

private theorem bit_eval (j : StrideStage cutoff parameter) (p : ℕ) (k : Fin (m j)) (i : Axis j) :
    wordValZ p ((Input.initialTicket j k).x i) = sourceBit j p i :=
  congrArg (fun z : ℕ => (z : ZMod p)) (value_bitWord _)

private theorem coeff_eval (p : ℕ) : wordValZ p coefficient = 2 := by
  change ((value coefficient : ℕ) : ZMod p) = _
  rw [show value coefficient = 2 by decide]; norm_num

private theorem init_read (j : StrideStage cutoff parameter) (k l : Fin (m j)) (p : Word)
    (hp : 0 < value p) (hw : p.length ≤ mintWidth (m j)) (i : Axis j) :
    Sweep.read (value p) (init j k l p hp hw).out i.val =
      sourceBit j (value p) i + 2 * sourceBit j (value p) (Q j k i) - sourceBit j (value p) (Q j l i) := by
  have h := (init j k l p hp hw).result i
  change _ = wordValZ (value p) ((Input.initialTicket j k).x i) +
    wordValZ (value p) coefficient * wordValZ (value p) ((Input.initialTicket j k).x (Q j k i)) -
    wordValZ (value p) ((Input.initialTicket j l).x (Q j l i)) at h
  rw [bit_eval,coeff_eval,bit_eval,bit_eval] at h; exact h

variable (c : Clock cutoff parameter) (k l : Slot c)

abbrev job (i : WidePacket cutoff) := c.radices.job i
abbrev p (i : WidePacket cutoff) := value (prime (parameter := parameter) i)
abbrev bit (i : WidePacket cutoff) := sourceBit (job c i) (p (parameter := parameter) i)

theorem value_at (i : WidePacket cutoff) (z : Axis (job c i)) :
    Sweep.read (p (parameter := parameter) i) ((result c k l).get i) z.val =
      bit c i z + 2 * bit c i (Q (job c i) (k i) z) - bit c i (Q (job c i) (l i) z) := by
  rw [result_eq]
  exact init_read _ _ _ _ (mint c i).1 (mint c i).2 _

theorem shrink (i : WidePacket cutoff) (q : Packet) (hq : q ∈ trace c k l i) :
    0 < q.n ∧ q.n < i.val.n ∧ q.n * interchangeArity parameter i.val.n ≤ i.val.n := by
  have H (t : Slot c) : 0 < (Ticket.child (T c t) i).n ∧ (Ticket.child (T c t) i).n < i.val.n ∧
      (Ticket.child (T c t) i).n * interchangeArity parameter i.val.n ≤ i.val.n := by
    let v := Visit.visit (Ticket.pick (T c t)) i
    exact ⟨v.smaller.1,v.smaller.2,v.contract⟩
  simp only [trace,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl; exact H k; exact H l

/-- A real signed callback pair, with no given mixed streams or prefix
controls. This is one scoped program per clock, uniform in every packet. -/
theorem native :
    let a := Input.first c.radices
    let b := second c
    ∃ r : FrameStage (WidePacket cutoff) (fun i => AdaptivePacketNative.input i.val)
        (fun i => send ((result c a b).get i)),
      Nonempty (FieldMeter r parameter) ∧
      (∀ i, r.calls i = [Ticket.child (T c a) i,Ticket.child (T c b) i]) ∧
      (∀ i q, q ∈ r.calls i → 0 < q.n ∧ q.n < i.val.n ∧
        q.n * interchangeArity parameter i.val.n ≤ i.val.n) ∧
      (∀ i (z : Axis (job c i)), Sweep.read (p (parameter := parameter) i) ((result c a b).get i) z.val =
        bit c i z + 2 * bit c i (Q (job c i) (a i) z) - bit c i (Q (job c i) (b i) z)) := by
  intro a b
  obtain ⟨r,hm,hf⟩ := Native.fromPacket c.radices (actual c)
  exact ⟨r,hm,hf,fun i q hq => shrink c a b i q ((hf i) ▸ hq),value_at c a b⟩

#print axioms value_at
#print axioms shrink
#print axioms native
end
end AdaptiveTape.NativeAstraChart.Signed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
