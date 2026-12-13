/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintTicks
import AdaptiveNativeAstraMintBeat
import AdaptiveNativeAstraMintRibbon

/-! Keep the immutable data across a physical exchange. This packaging
only changes local tape work: the packet trace is exactly the given one. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I} {E : I → ℕ} {t : Beat A → List Packet}

abbrev C (E : I → ℕ) (v : Beat A) := E v.i

def Asked (v : Beat A) := (v.ticket,v.source)

def Ask (v : Beat A) := (A.context v.i,tally v.q.val,residueBuffer v.u.x)

def Replies (A : Score I) (E : I → ℕ) (t : Beat A → List Packet) :=
  Ribbon (C E) (@Ask _ A) (fun v => v.step.other) t

def Plays (A : Score I) (E : I → ℕ) (t : Beat A → List Packet) :=
  Ribbon (C E) (@Asked _ A) Beat.target t

theorem pulse (h : ReadyMint.Performs A E)
    (hm : NativeAstraChart.Fits E (fun i => Code.size (A.context i))) (g : Replies A E t) : Plays A E t := by
  have step : NativeAstraChart.Pass (C E) (fun v : Beat A => (v.ticket,v.start,v.step.other)) Beat.finish := h
  have m : NativeAstraChart.Fits (C E) (fun v : Beat A => Code.size (A.context v.i)) := by
    obtain ⟨K,k⟩ := hm; exact ⟨K,fun v => k _⟩
  have a : NativeAstraChart.Fits (C E) (fun v : Beat A => Code.size (Asked v)) := by
    refine (step.counts.1.add m).mono ?_
    intro v; simp only [Asked,Beat.source,size_prod]; omega
  have p : NativeAstraChart.Pass (C E) (@Asked _ A) Ask :=
    NativeAstraChart.Pass.easy a (fun b : Ticket × PairState => (b.2.1,b.1.2.2,b.2.2.1)) (by fun_prop)
  have gg : Ribbon (C E) (@Ask _ A) (fun v => v.step.other) t := g
  have b := (gg.load p).keep (z := Asked) a
  have pair := b.pre (fun w => (w,w)) Easy.clone a (fun _ => rfl)
  have port : Ribbon (C E) (@Asked _ A) (fun v => (A.context v.i,v.ticket,v.start,v.step.other)) t :=
    pair.post (fun b : Buffer × Ticket × PairState => (b.2.2.1,b.2.1,b.2.2.2,b.1)) (by fun_prop)
  have x := port.finish
  have head := NativeAstraChart.Pass.easy x Prod.fst Easy.fst
  have tail := NativeAstraChart.Pass.easy x Prod.snd Easy.snd
  exact port.move (head.pair (tail.trans step))

#print axioms pulse
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
