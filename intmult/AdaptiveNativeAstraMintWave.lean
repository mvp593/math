/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintBatch
import AdaptiveNativeAstraMintGroup

/-! Numbered Fourier batch, one query on all shifts. The ABI for the
query input does not have a shift argument, a count or a phase table. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

structure Wave where
  B : NativeFourier.Batch
  p : ℕ
  prime : p.Prime
  small : p ≤ 2 + B.m
  s : Fin (height B.m)
  q : Fin (B.m+1)
  x : Fin B.R → Buffer
  full : ∀ i, Full (@NativeFourier.Batch.pencil B p ⟨prime⟩ i).limits (x i)

namespace Wave
variable (w : Wave)
instance : Fact w.p.Prime := ⟨w.prime⟩

abbrev R := w.B.R
abbrev n := w.B.span * w.B.S
abbrev N := w.B.N
abbrev cost := bill R N

def turn : Turn := ⟨⟨w.B.m,w.B.arity,w.p,w.prime,w.small,w.B.P,w.B.S,w.B.pre,w.B.post⟩,w.s,w.q⟩

def call (j : Across R) : BatchCall :=
  let w := j.1
  let i := j.2
  { B := w.B
    p := w.p
    prime := w.prime
    small := w.small
    i := i
    s := w.s.cast (synced (w.B.pencil w.p i)).symm
    q := w.q
    x := w.x i
    full := w.full i }

def family (i : Fin w.B.R) := (w.B.pencil w.p i).family w.s.val w.q.val (w.x i) (w.full i)

def header : Ticket := (((binary w.B.P,binary w.B.S),tally w.p,tally w.B.m),tally w.s.val,tally w.q.val)

def input := send (w.header,List.ofFn w.x)

theorem all {Z : Type} [Codec Z] {e : ℕ} (z : BatchCall → Z)
    (h : BoundedTask (BatchCall.cost e) (BatchCall.cost e)
      (fun b => send (b.header,b.x)) (fun b => send (z b))) :
    ∃ f, BoundedTask (cost f) (cost f) input
      (fun w => send (List.ofFn (fun i : Fin w.R => z (call ⟨w,i⟩)))) := by
  obtain ⟨d,p⟩ := Turn.ordinals
  exact prepare_fleet (R := R) (n := n) (d := d) (e := e)
    (x := fun j => j.1.turn.ordinal j.2) (y := fun j => j.1.x j.2)
    (z := fun j => z (call j)) (fun w => w.turn.toPage.n_le) (p.on turn) (h.on call)

theorem wire : ∃ f, BoundedTask (cost f) (cost f) input
    (fun w => send (List.ofFn (fun i => (w.family i).toProgram.wire))) := by
  obtain ⟨e,h⟩ := BatchCall.wire
  exact all (fun b => b.family.toProgram.wire) h

theorem execute : ∃ f, BoundedTask (cost f) (cost f) input
    (fun w => send (List.ofFn (fun i => (w.family i).toProgram.out))) := by
  obtain ⟨e,h⟩ := BatchCall.execute
  exact all (fun b => b.family.toProgram.out) h

#print axioms wire
#print axioms execute
end Wave
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
