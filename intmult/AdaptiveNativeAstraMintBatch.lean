/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMint
import AdaptiveNativeAstraFourierPredict

/-! Adapter for the numbered native Fourier batch. No dependence on the
algebraic correctness of the operator; only the actual physical pencil's
shift/start, limits, stage and query clocks are used. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

theorem fourierShift {m : ℕ} (hm : 2 ≤ m) (i : Fin (NativeGood.rows m)) :
    NativeFourier.shift m i = shift hm i := by
  funext j
  unfold NativeFourier.shift
  rw [shiftOrdered hm,List.getElem?_eq_getElem (l := List.ofFn (fun k => row (shift hm k))) (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn,Option.getD_some,row,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn,Option.getD_some]
  change (if (shift hm i j == 1) then 1 else 0) = shift hm i j
  rcases zmod2_eq_zero_or_one (shift hm i j) with h|h <;> rw [h] <;> decide

structure BatchCall where
  B : NativeFourier.Batch
  p : ℕ
  prime : p.Prime
  small : p ≤ 2 + B.m
  i : Fin B.R
  s : Fin (@NativeFourier.Batch.pencil B p ⟨prime⟩ i).tree.stageLen
  q : Fin (B.m + 1)
  x : Buffer
  full : Full (@NativeFourier.Batch.pencil B p ⟨prime⟩ i).limits x

namespace BatchCall
variable (b : BatchCall)
instance : Fact (b.p.Prime) := ⟨b.prime⟩

def job : Job where
  c := {
    a := b.B.pencil b.p b.i
    start := rfl
    prime := b.small
    width := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
    stage := b.s
    query := b.q
    x := b.x
    full := b.full }
  i := b.i
  selected := fourierShift b.B.arity b.i

def header : Job.Compact := ((binary b.B.P,binary b.B.S),(tally b.p,tally b.B.m),
  (tally b.s.val,tally b.q.val),tally b.i.val)

def family := (b.B.pencil b.p b.i).family b.s.val b.q.val b.x b.full

def cost (e : ℕ) (b : BatchCall) := (b.B.span * b.B.S + 1) * (b.B.R + 1)^e

theorem wire : ∃ e, BoundedTask (cost e) (cost e)
    (fun b => send (b.header,b.x)) (fun b => send b.family.toProgram.wire) := by
  obtain ⟨e,h⟩ := Job.compact_wire
  exact ⟨e,h.on job⟩

theorem execute : ∃ e, BoundedTask (cost e) (cost e)
    (fun b => send (b.header,b.x)) (fun b => send b.family.toProgram.out) := by
  obtain ⟨e,h⟩ := Job.compact_execute
  exact ⟨e,h.on job⟩

#print axioms fourierShift
#print axioms wire
#print axioms execute
end BatchCall
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
