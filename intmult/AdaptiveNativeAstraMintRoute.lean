/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDuo
import AdaptiveNativeAstraMintResidue
import AdaptiveNativeAstraFourierCalls

/-! Only the exchanged bank is external here. Arithmetic and the q=0
case split are both uniform commands read from the actual ticket. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices NativeFourier NativeLabelWire
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

structure ShiftCall where
  a : BankCall
  odd : a.p % 2 = 1

namespace ShiftCall
variable (c : ShiftCall)
abbrev R := c.a.B.R
abbrev N := c.a.n
abbrev Data := Fin c.N → ZMod c.a.p

def duo (x y : c.Data) : Duo where
  R := c.R
  n := c.N
  p := c.a.p
  prime := c.a.prime
  small := c.a.small.trans (Nat.add_le_add_left (NativePrice.le_largeR c.a.B.arity) _)
  odd := c.odd
  x := x
  y := y

def exchange : ℕ → c.Data
  | 0 => c.a.x
  | j+1 => if h : j < c.a.B.m then c.a.x ∘ c.a.B.Q c.a.length ⟨j,h⟩ else 0

def two := c.duo c.a.x (c.exchange c.a.q.val)

def input := (c.a.header,residueBuffer c.a.x,residueBuffer (c.exchange c.a.q.val))

def localBank := residueBuffer (c.a.B.queryBank c.a.length c.a.x c.a.q.val)

theorem local_eq : (bif decide (c.a.q.val = 0) then residueBuffer c.a.x else c.two.query) = c.localBank := by
  unfold localBank two
  have h := c.a.q.isLt
  generalize c.a.q.val = j at h ⊢
  cases j with
  | zero => rfl
  | succ k =>
    have hk := Nat.lt_of_succ_lt_succ h
    rw [Batch.queryBank,dite_eq_left hk,exchange,dite_eq_left hk]
    rfl

theorem inputPaid : Fits R N input := by
  have g := (Duo.query_task.on two).start.easy Easy.snd
  have f := (BankCall.action.on a).start.easy Easy.fst
  exact Fits.pair f g

theorem route : Fast R N input (fun c => (c.a.header,c.localBank)) := by
  have h : Fast R N input (fun c => c.two.input) :=
    Fast.easy inputPaid (show Easy (fun t : Ticket × Buffer × Buffer => (t.1.1.2.1,t.2)) by fun_prop)
  have d : Fast R N input (fun c => c.two.query) := h.thenDo (Duo.query_task.on two)
  have t := Fast.easy inputPaid Easy.fst.sndCompose.sndCompose
  have e : Fast R N input (fun c => decide (c.a.q.val = 0)) := by
    refine (t.thenDo (Fast.easy t.finish ((Easy.identity.pair (Easy.const ([] : Tally))).compose Iter.linked))).eq ?_
    intro c; change decide ((tally c.a.q.val).length = ([] : Tally).length) = _; simp
  have x := Fast.easy inputPaid Easy.snd.fstCompose
  have w := e.pair (d.pair x)
  have b := w.thenDo (Fast.easy w.finish (Easy.ifst Easy.fst Easy.snd))
  exact (Fast.easy inputPaid Easy.fst).pair (b.eq local_eq)

#print axioms route
end ShiftCall
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
