/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookBias

/-! One closed stage-accumulator command. In addition to a single bias
input there is one already prepared input per positive query, paired
with its ticket. The result remains in prepared order. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score.Stroke
open OAI.Computability.IntegerMultiplication Code Bits
open NativeFourier NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I}

structure Mix (A : Score I) where
  u : Stroke A
  feed : Fin u.B.m → u.Data

namespace Mix
variable (w : Mix A)
abbrev R := w.u.shifts
abbrev N := w.u.volume
abbrev num := w.u.B.m
abbrev Bank := w.u.Data

def check (j : Fin w.num) := (w.u.key j.succ,residueBuffer (w.feed j))

def item (j : Fin w.num) := w.u.move j (w.feed j)

def output := w.u.diagonal + ∑ j, w.item j

def input := (List.ofFn w.check,w.u.tickets,residueBuffer w.u.x)

def step (j : Fin w.num) (z : w.Bank) : Step := ⟨w.u.callOn (w.feed j) j.succ,z⟩

abbrev Slot (A : Score I) := BookSum.Index (@num I A) (@Bank I A)

theorem one (A : Score I) : Fast (fun a : Slot A => a.1.R) (fun a => a.1.N)
    (fun a => (a.1.check a.2.1,residueBuffer a.2.2))
    (fun a => residueBuffer (a.2.2 + a.1.item a.2.1)) := by
  have h := Step.add_moved.on (fun a : Slot A => a.1.step a.2.1 a.2.2)
  have input : Fits (fun a : Slot A => a.1.R) (fun a => a.1.N)
      (fun a => (a.1.check a.2.1,residueBuffer a.2.2)) :=
    ((h.start.easy Easy.fst).pair (h.start.easy Easy.snd.fstCompose)).pair (h.start.easy Easy.snd.sndCompose)
  have f := Fast.easy input (Easy.fst.fstCompose.pair (Easy.fst.sndCompose.pair Easy.snd))
  have g := f.thenDo h
  exact g.thenDo (Fast.easy g.finish Easy.snd)

theorem task (A : Score I) : Fast (@R I A) N input (fun w => residueBuffer w.output) := by
  have m : Dom (@R I A) num := (Dom.base _).mono (fun w => NativePrice.le_largeR w.u.B.arity)
  have h := BookSum.fast (n := @num I A) (fun w => Nat.lt_of_lt_of_le (by decide : 0 < 2) w.u.B.arity)
    (S := @Bank I A) check (fun _ => residueBuffer) item (fun w => w.u.diagonal) m (one A)
  have b := (diagonal_task A).on u
  exact (b.right (h.start.easy Easy.fst)).thenDo h

theorem read_output (r : Fin w.R) (a : w.u.col r) (z : Fin w.u.B.S) :
    w.u.read r a z w.output =
      AstraPivot.Clock.bias (w.u.piece r) w.u.s.val (w.u.read r a z w.u.x) +
      ∑ j, AstraPivot.Clock.moved (w.u.piece r) w.u.s.val j (w.u.read r a z (w.feed j)) := by
  unfold output item
  rw [map_add,map_sum,w.u.diagonal_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun j _ => w.u.move_eq r a z j _))
end Mix
end
#print axioms Mix.one
#print axioms Mix.task
#print axioms Mix.read_output
end AdaptiveTape.NativeSite.AstraMint.Score.Stroke
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
