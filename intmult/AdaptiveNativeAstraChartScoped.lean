/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartFirst
import AdaptiveNativeAstraChartRoute

/-! The `Stock.Acts` interface enriched with the actual ordered trace.
Useful to compose positive queries across parked real production data. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec Layout
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]

abbrev Trace (cutoff : ℕ) := WidePacket cutoff → List Packet

def Scoped (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y) (f : Trace cutoff) : Prop :=
  ∃ r : FrameStage (WidePacket cutoff) (fun i => send (x.get i)) (fun i => send (y.get i)),
    Nonempty (FieldMeter r parameter) ∧ ∀ i, r.calls i = f i

namespace Scoped
variable {x : Stock cutoff parameter X} {y : Stock cutoff parameter Y} {z : Stock cutoff parameter Z}
    {f g : Trace cutoff}

theorem acts (h : Scoped x y f) : x.Acts y := by obtain ⟨r,m,_⟩ := h; exact ⟨r,m⟩

theorem costed (h : Pass (Slab.Setup.scale (parameter := parameter)) x.get y.get) :
    Scoped x y (fun _ => []) := by
  let s := FrameStage.ofBoundedTask h
  have no (i : WidePacket cutoff) : s.calls i = [] := rfl
  obtain ⟨C,hC⟩ := paid_stage h
  refine ⟨s,⟨⟨?_,0,0,le_rfl,?_,1,le_rfl,0,?_,?_⟩⟩,no⟩
  · intro i q hq; simp [no] at hq
  · intro i; simp [no]
  · intro i q hq; simp [no] at hq
  · refine ⟨C*2,fun i => (hC i).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add (Entry.scale_le_allowance parameter i)
      (Entry.allowance_pos parameter i)).trans (Nat.two_mul _).symm.le

theorem route (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y)
    (w : X → Y) (h : Easy w) (he : ∀ i, w (x.get i) = y.get i) : Scoped x y (fun _ => []) :=
  costed ((Pass.easy (Slab.stock_paid x) _ h).eq he)

theorem seq (h : Scoped x y f) (k : Scoped y z g) : Scoped x z (fun i => f i ++ g i) := by
  obtain ⟨r,⟨m⟩,hh⟩ := h; obtain ⟨s,⟨n⟩,hk⟩ := k
  exact ⟨r.seq s,m.seq n,fun i => congrArg₂ List.append (hh i) (hk i)⟩

theorem before (h : Scoped x y (fun _ => [])) (k : Scoped y z f) : Scoped x z f := h.seq k

theorem after (h : Scoped x y f) (k : Scoped y z (fun _ => [])) : Scoped x z f := by
  simpa only [List.append_nil] using h.seq k

theorem keep (h : Scoped x y f) (z : Stock cutoff parameter Z) : Scoped (x.pair z) (y.pair z) f := by
  obtain ⟨r,⟨hr⟩,hf⟩ := h
  let t := r.onLeft (fun i => send (z.get i))
  refine ⟨t,hr.park (fun _ => rfl) ?_,hf⟩
  obtain ⟨K,hK⟩ := x.paid; obtain ⟨L,hL⟩ := y.paid; obtain ⟨M,hM⟩ := z.paid
  refine ⟨K+L+M+100,fun i => (r.onLeft_localCost (fun j => send (z.get j)) i).trans ?_⟩
  change r.localCost i + size (z.get i) + size (x.get i) + size (y.get i) + 100 ≤ _
  have hp : 1 ≤ Entry.scale parameter i 100000 := Nat.mul_pos (by omega) (by positivity)
  have hx := hK i; have hy := hL i; have hz := hM i
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul K]; omega

theorem pair (h : Scoped x y f) (k : Scoped x z g) : Scoped x (y.pair z) (fun i => f i ++ g i) := by
  have init := route x (x.pair x) (fun w => (w,w)) Easy.clone (fun _ => rfl)
  have turn := route (y.pair x) (x.pair y) (fun w => (w.2,w.1)) (by fun_prop) (fun _ => rfl)
  have done := route (z.pair y) (y.pair z) (fun w => (w.2,w.1)) (by fun_prop) (fun _ => rfl)
  exact ((init.before (h.keep x)).after turn).seq ((k.keep y).after done)

theorem alone (x : Stock cutoff parameter X) : Scoped x x (fun _ => []) :=
  route x x id Easy.identity (fun _ => rfl)
end Scoped

namespace Ticket
variable {D : Radices cutoff parameter} (T : Family D)

def child (i : WidePacket cutoff) := (Visit.visit (pick T) i).sheet.child

theorem traced : Scoped (input T) (output T) (fun i => [child T i]) := by
  have init := Scoped.route (input T) (issued T) select select_easy (select_entry T)
  exact init.before ⟨Visit.atSelection (D := D) (pick T), Visit.metered (D := D) (pick T),
    Visit.trace (D := D) (pick T)⟩

theorem given (d : ℕ) (b : Stock cutoff parameter TapeBuffer)
    (hk : ∀ i, (T i).k.val + 1 = d) (hx : ∀ i, b.get i = serialize (T i).x) :
    Scoped (D.metaStock.pair b) (output T) (fun i => [child T i]) := by
  have h : Scoped (D.metaStock.pair b) (input T) (fun _ => []) := by
    refine Scoped.route _ _ (fun z => (z.1,tally d,z.2)) (by fun_prop) (fun i => ?_)
    exact (congrArg (Prod.mk (D.context i)) (congrArg₂ Prod.mk (congrArg tally (hk i).symm) (hx i))).trans
      (input_eq T i).symm
  exact h.before (traced _)

#print axioms traced
#print axioms given
#print axioms Scoped.pair
end Ticket
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
