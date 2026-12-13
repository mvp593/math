/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMergeDims
import AdaptiveNativeMeasured

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeMergeDims NativeStrideGather NativeLiveFragment NativePacketSignedStage
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

def returned (i : WidePacket cutoff) := Tree.fork (D.geometry.regime.header i)
  (send (strideLabels (D.changed i)))

private abbrev Raw := StageHeader × List Label
private def extract (x : Raw) := (x,redOf x.1)
private def attach (x : Raw × Tally × Tally) :=
  (x.1.1,((x.1.2,x.2.1.map (fun _ => ([] : List Record))),x.2.2))
private theorem extract_easy : Easy extract := by unfold extract redOf; fun_prop
private theorem attach_easy : Easy attach := by
  have e : Easy (fun xs : Tally => xs.map (fun _ => ([] : List Record))) :=
    (Easy.const ([] : List Record)).mapping
  unfold attach
  exact (Easy.fst.compose Easy.fst).pair (((Easy.fst.compose Easy.snd).pair
    ((Easy.snd.compose Easy.fst).compose e)).pair (Easy.snd.compose Easy.snd))

private def raw (i : WidePacket cutoff) : Raw := (hdrVal D i,strideLabels (D.changed i))
private def rulers (i : WidePacket cutoff) := (tally (profP D i),tally (profW D i))

theorem load_task : BoundedTask (fun i : WidePacket cutoff => vol i) vol D.returned D.load := by
  obtain ⟨C,t,r,g,hg⟩ := genStage D
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    D.geometry.regime.gauge
  have pre := BoundedTask.of_time (extract_easy.on D.raw)
  have mid := g.right (fun i => send (D.raw i))
  have post := BoundedTask.of_time (attach_easy.on (fun i => (D.raw i,D.rulers i)))
  have rawCost (i : WidePacket cutoff) : size (D.raw i) ≤ (H+49)*(vol i+1) := by
    have hh : size (hdrVal D i) ≤ H*vol i := hH i
    have hl := labels_size_le D i
    simp only [raw,size_prod] at hh hl ⊢
    rw [Nat.add_mul H,Nat.mul_succ H]; omega
  have assembled : BoundedTask (fun i : WidePacket cutoff => vol i) vol D.returned
      (fun i => send (attach (D.raw i,D.rulers i))) := by
    refine ((pre.compose mid).compose post).bound (4*(H+49)+2*C+5) (4*(H+49)+2*C+5) ?_ ?_ <;>
      intro i <;> have h := rawCost i <;>
      have hc : t i + r i + size (D.rulers i) ≤ C*(vol i+1) := hg i
    · change size (D.raw i) + (size (D.raw i) + t i) +
        (size (D.raw i) + size (D.rulers i) + 1) + 1 ≤ _
      rw [Nat.add_mul _ 5,Nat.add_mul _ (2*C),Nat.mul_assoc 4,Nat.mul_assoc 2]; omega
    · change max (max (size (D.raw i) + size (D.raw i)) (r i + size (D.raw i)))
        ((size (D.raw i)+size (D.rulers i)+1)+(size (D.raw i)+size (D.rulers i)+1))+1 ≤ _
      rw [Nat.add_mul _ 5,Nat.add_mul _ (2*C),Nat.mul_assoc 4,Nat.mul_assoc 2]; omega
  apply assembled.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro i
  unfold attach rulers
  simp only [List.map_const',tally_length]
  rfl

def reload : FrameStage (WidePacket cutoff) D.returned D.load := FrameStage.ofBoundedTask D.load_task
abbrev Interleave := FrameStage (WidePacket cutoff) D.entry.labels D.returned

def loaded (r : D.Interleave) : D.Loaded := r.seq D.reload

theorem measured_loaded (r : D.Interleave) (h : D.Measured r) : Nonempty (D.Measured (D.loaded r)) := by
  have calls (i : WidePacket cutoff) : (D.loaded r).calls i = r.calls i := List.append_nil _
  refine ⟨⟨?_,h.degree,h.total,h.nonneg,?_,h.single,h.one,h.exp,?_,?_⟩⟩
  · intro i q; rw [calls]; exact h.contract i q
  · intro i; rw [calls]; exact h.sum i
  · intro i q; rw [calls]; exact h.each i q
  · obtain ⟨K,hK⟩ := h.ordinary
    obtain ⟨L,hL⟩ := FrameStage.ofBoundedTask_localCost D.load_task
    refine ⟨K+2*L+2,fun i => (FrameStage.seq_localCost r D.reload i).trans ?_⟩
    have hp : vol i + 1 ≤ Entry.allowance parameter i := Entry.vol_le_allowance parameter i
    have h₁ := hK i
    have h₂ : D.reload.localCost i ≤ L*(2*Entry.allowance parameter i) :=
      (hL i).trans (Nat.mul_le_mul_left _ (show vol i+vol i+1 ≤ _ by omega))
    rw [Nat.mul_left_comm L 2] at h₂
    rw [Nat.add_mul,Nat.add_mul K,Nat.mul_assoc 2 L]
    omega

#print axioms load_task
#print axioms measured_loaded
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
