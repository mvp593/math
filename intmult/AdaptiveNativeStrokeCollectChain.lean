/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDrawRun
import AdaptiveNativeStrokeSeriesChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group.Slice StrokeMinor.Control ReadyMint
noncomputable section
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 512

abbrev job {c t : ℕ} (H : Ready c t) (s : Here H) := atPacket H s.i

def drawing {c t : ℕ} (H : Ready c t) (s : Here H) (x : (job H s).signal (Undone (job H s))) : Draw :=
  ⟨job H s,s.s,x⟩

theorem collectChain (o : RectOrder) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {C V : Type} [Codec C] [Codec V]
    (X : ∀ s : Here H, (job H s).signal (Undone (job H s)))
    (input : Here H → V) (carry : Here H → C) {n : Here H → ℕ} {g : ℕ},
    Series H (fun s : Here H => s.i) g input (fun s => ((job H s).readRows (o.undoneRows (job H s)) (X s),
      H.clock.radices.context s.i,s.tickets,carry s)) n →
    Series H (fun s : Here H => s.i) (g+e) input (fun s => ((job H s).readRows (o.collectedRows (job H s))
      (drawing H s (X s)).combined,H.clock.radices.context s.i,carry s)) n := by
  obtain ⟨a,ha⟩ := planPass picks_poly
  obtain ⟨b,hb⟩ := workingRequest (Draw.run o)
  refine ⟨a+b,?_⟩
  filter_upwards [ha] with t ht
  filter_upwards [ht] with c hc
  intro H C V _ _ X input carry n g prev
  let i := fun s : Here H => s.i
  have act := hb H i (fun s => drawing H s (X s)) (fun _ => le_rfl) (fun _ => le_rfl)
  have k : NativeAstraChart.Pass (fun s : Here H => budget t a s.i)
      (fun s => (job H s).ctx) (fun s => picks (planHeader (job H s).params)) := BoundedTask.on (hc H) i
  have p := prev.promote (Nat.le_add_right g (a+b))
  have pre := p.nextInput
  have ctrl := (pre.post Prod.fst Easy.fst).trans (NativeAstraChart.Pass.promote (w := i)
    (k.eq (fun s => o.selectorHeader (job H s))) (show a ≤ g+(a+b) by omega))
  have data := pre.post Prod.snd Easy.snd
  have payload := data.post (fun z => ((z.2.1,z.2.2.1),z.1)) (by fun_prop)
  have out := (payload.pair ctrl).trans
    (NativeAstraChart.Pass.promote (w := i) act (show b ≤ g+(a+b) by omega))
  exact p.seq (Series.localPass (out.pair (data.post (fun z => (z.2.1,z.2.2.2)) (by fun_prop))))

#print axioms collectChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
