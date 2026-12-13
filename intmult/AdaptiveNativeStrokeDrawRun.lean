/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectSlice
import AdaptiveNativeStrokeChannelRun
import AdaptiveNativeStrokeRunChannels

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder.Draw
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor StrokeMinor.Control StrokeMinor.LinearRows
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 760000
attribute [local instance] partialPrime
variable (v : Draw) (o : RectOrder)

abbrev speed := v.1.R
abbrev volume := v.1.V

def port (d : v.dest) : Channel := ⟨v.1.1,v.1.2.1,⟨v.1.H⟩,v.tick,v.bias d,v.feeds d⟩

def header := (v.1.ctx,v.tick.tickets)
def answer (d : v.dest) := (diagonal v.1.H v.1.i v.combined d).code

def address (d : v.dest) (j : Fin (m v.1.j)) := o.position v.1 (querySource d j)

def request (d : v.dest) := (v.header,Fast.biasAt ((o.selector v.1 d).1,v.data o,(o.selector v.1 d).2.1),
  List.ofFn fun j => Iter.pick [] (v.data o,v.address o d j))

theorem request_eq (d : v.dest) : v.request o d = (v.port d).input := by
  refine Prod.ext rfl (Prod.ext (v.pickBias o d) ?_)
  exact congrArg List.ofFn (funext fun j => v.pickFeed o d j)

theorem one : Fast (fun j : Sigma dest => j.1.speed) (fun j => j.1.volume)
    (fun j => j.1.request o j.2) (fun j => j.1.answer j.2) := by
  have h := Channel.run.on (fun j : Sigma dest => j.1.port j.2)
  have e : (fun j : Sigma dest => j.1.request o j.2) = (fun j => (j.1.port j.2).input) :=
    funext fun j => j.1.request_eq o j.2
  rw [e]
  exact h.eq (fun j => j.1.result j.2)

theorem headerFits : Fits speed volume header := by
  let k := fun a : Draw => a.port (.inl (fun _ _ => 0))
  exact (BankJob.contextFits.pull (fun a : Draw => a.1)).pair (Channel.ticketFits.pull k)

theorem dataFits : Fits speed volume (fun a => a.data o) := by
  refine Fits.mapped (fun a : Draw => o.undoneRows a.1) words (o.undoneDom.map Sigma.fst) ?_
  exact BankJob.columnFits (fun j : Σ a : Draw, Undone a.1 => j.1.1)
    (fun j => readColumn j.1.1.H j.1.tick j.1.cells j.2)

theorem run : Fast speed volume
    (fun a => ((a.header,a.data o),(o.collectedRows a.1).map (o.selector a.1)))
    (fun a => a.1.readRows (o.collectedRows a.1) a.combined) := by
  have fit : Fits speed volume (fun a => (o.collectedRows a.1).map (o.selector a.1)) :=
    Cost.small _ (o.selectorDom.map Sigma.fst)
  exact Fast.runChannels (D := dest) (fun a => o.collectedRows a.1) (fun a => o.collectedPerm a.1)
    (BankJob.arityDom.map Sigma.fst) (o.collectedDom.map Sigma.fst)
    (fun a d => (o.selector a.1 d).1) (fun a d => (o.selector a.1 d).2.1)
    (fun a => a.address o) headerFits (dataFits o) fit answer (one o)

#print axioms run
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder.Draw
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
