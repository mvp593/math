/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRoute
import AdaptiveNativeAstraMintAnswer

/-! One complete local query update, after the exchange. Keeps x live,
returns only the new collecting register alongside x, and costs a fixed
polynomial in R times volume. The q=0 exchange result is x itself. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices NativeFourier NativeLabelWire
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

structure Step where
  c : ShiftCall
  z : c.Data

namespace Step
variable (u : Step)
abbrev a := u.c.a
abbrev R := u.c.R
abbrev N := u.c.N

def here := (residueBuffer u.a.x,residueBuffer u.z)
def there := (residueBuffer u.a.x,residueBuffer (u.z + u.a.reply))
def other := residueBuffer (u.c.exchange u.a.q.val)
def input := (u.a.header,u.here,u.other)

def add := u.c.duo u.z u.a.reply

theorem action : Fast R N (fun u => u.c.input) (fun u => residueBuffer u.a.reply) :=
  (ShiftCall.route.on c).thenDo (BankCall.answer_task.on a)

theorem charged : Fits R N input := by
  have h := action.start
  have z := (Duo.plus_task.on add).start.easy Easy.snd.fstCompose
  exact (h.easy Easy.fst).pair (((h.easy Easy.snd.fstCompose).pair z).pair (h.easy Easy.snd.sndCompose))

theorem update : Fast R N input there := by
  have h : Fast R N input (fun u => u.c.input) := Fast.easy charged
    (show Easy (fun t : Ticket × (Buffer × Buffer) × Buffer => (t.1,t.2.1.1,t.2.2)) by fun_prop)
  have ans := h.thenDo action
  have p := Fast.easy charged Easy.fst.fstCompose.sndCompose.fstCompose
  have z := Fast.easy charged Easy.snd.fstCompose.sndCompose
  have next := (p.pair (z.pair ans)).thenDo (Duo.plus_task.on add)
  exact (Fast.easy charged Easy.snd.fstCompose.fstCompose).pair next

/-- Reset the collecting register at every stage, without an extra ruler. -/
def reset (t : Buffer) : Buffer × Buffer := (t,t.map (fun _ => [born 0]))

theorem reset_easy : Easy reset := Easy.identity.pair (Easy.mapping (Easy.const _))

theorem reset_eq {p n : ℕ} [Fact p.Prime] (x : Fin n → ZMod p) :
    reset (residueBuffer x) = (residueBuffer x,residueBuffer (0 : Fin n → ZMod p)) := by
  simp only [reset,residueBuffer,List.map_ofFn,Function.comp_def,Pi.zero_apply,ZMod.val_zero]

#print axioms update
#print axioms reset_easy
#print axioms reset_eq
end Step
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
