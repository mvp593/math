/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartScissor

/-! Uniform preparation of arbitrary rows in the physical `Ready`
grouping, with masks supplied as one bit per reserve coordinate only.
The compact descriptor, offsets and all subsequent row states are native. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec InterchangeStepLedger Layout Walk AstraPivot.Physical
open private fund from AdaptiveNativeAstraChartPlates
noncomputable section
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

abbrev Jb (i : WidePacket cutoff) := H.clock.radices.job i
abbrev Mod (i : WidePacket cutoff) := NativeFourier.Batch.modulus parameter i
abbrev Input (i : WidePacket cutoff) := Item (Jb H i) (Mod (parameter := parameter) i) (k parameter i)

structure Masks (H : Ready cutoff parameter) where
  requests : (i : WidePacket cutoff) → List (Input H i)
  paid : ∀ i, (requests i).length ≤ 2*N H.clock.radices i

namespace Masks
variable {H} (v : Masks H)

def plates : Plates H.clock.radices where
  rows i := (v.requests i).map (job (reserve_eq H i))
  bound i := by rw [List.length_map]; exact v.paid i

abbrev entries (i : WidePacket cutoff) := (v.requests i).map (fingers (reserve_eq H i))

theorem entries_size (i : WidePacket cutoff) : size (v.entries i) ≤ 93*Entry.scale parameter i 100000 := by
  refine (source_size _ (job_slack H.clock.radices i) _).trans ?_
  have h : (v.requests i).length * rate (Jb H i) ≤ 4*Entry.scale parameter i 100000 := by
    refine (Nat.mul_le_mul_right _ (v.paid i)).trans ?_
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (rate_le H.clock.radices i)).trans (le_of_eq (Nat.mul_assoc 2 2 _).symm)
  have := Plan.positive (parameter := parameter) i
  unfold Jb at h; omega

def source : Stock cutoff parameter (List Fingers) := ⟨v.entries,93,v.entries_size⟩
abbrev context := H.clock.radices.metaStock.pair v.source

theorem cost (i : WidePacket cutoff) :
    ((v.requests i).length+1)*size (stencil (Jb H i)) ≤ 7344*Entry.scale parameter i 100000 := by
  let d := H.clock.radices
  let n := N d i
  have h : (v.requests i).length+1 ≤ 2*(2*n) := by
    have hn : 0 < n := positive d i
    have hv : (v.requests i).length ≤ 2*n := v.paid i
    omega
  refine (Nat.mul_le_mul h (stencil_size _ (job_slack d i))).trans ?_
  have e (x y : ℕ) : 2*x*(102*y) = 204*(x*y) := by ring
  rw [e]
  exact (Nat.mul_le_mul_left _ (fund d i)).trans (le_of_eq (Nat.mul_assoc 204 36 _).symm)

theorem formed (i : WidePacket cutoff) :
    bulk (List.replicate (v.requests i).length (stencil (Jb H i)),v.entries i) = v.plates.source.get i := by
  simp only [Plates.source,Plates.input,plates,entries]
  exact bulk_eq (reserve_eq H i) (v.requests i)

private theorem convertRows (m : Stock cutoff parameter Radices.Meta)
    (w : WidePacket cutoff → Stencil) (hw : Pass (Setup.scale (parameter := parameter)) m.get w) (x : Stock cutoff parameter (List Fingers))
    (y : Stock cutoff parameter (List wire)) (n : WidePacket cutoff → ℕ)
    (hn : ∀ i, (x.get i).length = n i)
    (hf : ∀ i, (n i + 1)*size (w i) ≤ 7344*Entry.scale parameter i 100000)
    (he : ∀ i, bulk (List.replicate (n i) (w i),x.get i) = y.get i) :
    Pass (Setup.scale (parameter := parameter)) (m.pair x).get y.get := by
  let e := Setup.scale (parameter := parameter) (cutoff := cutoff)
  let z := (m.pair x).get
  have h := stock_paid (m.pair x)
  have hm : Pass e z m.get := Pass.easy h _ Easy.fst
  have ht := hm.trans hw
  have hu : Pass e z x.get := Pass.easy h _ Easy.snd
  have hr : Pass e z (fun i => tally (n i)) :=
    (hu.post Code.ruler (by fun_prop)).eq (fun i => by
      rw [← recover_tally (Code.ruler _),Code.ruler_length,hn])
  have hp : NativeAstraChart.Fits e (fun i => (n i+1)*size (w i)) :=
    ⟨7344, fun i => (hf i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact (((duplicate hr ht hp).pair hu).post bulk bulk_easy).eq he

private theorem get_minted (D : Radices cutoff parameter) :
    Pass (Setup.scale (parameter := parameter)) D.metaStock.get (fun i => stencil (D.job i)) := by
  simp only [metaStock]; exact minted D

theorem prepare : Pass (Setup.scale (parameter := parameter)) v.context.get v.plates.source.get :=
  convertRows H.clock.radices.metaStock _ (get_minted _) v.source v.plates.source (fun i => (v.requests i).length)
    (fun i => List.length_map _) v.cost v.formed

theorem execute : Scoped v.context v.plates.target v.plates.calls :=
  (Scoped.costed v.prepare).before v.plates.certified

theorem acts : v.context.Acts v.plates.target := v.execute.acts

#print axioms entries_size
#print axioms prepare
#print axioms execute
#print axioms acts
end Masks
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
