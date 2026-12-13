/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open NativeTileSizes NativeTileStock

noncomputable section

/-- A chained pair of actions: the second action's flat source is exactly
the first action's output. -/
abbrev ChainPair := {p : Action × Action // p.2.src = p.1.out}

/-- Compact controls for an action: its factors, prefix word and stock
dimensions, with the flat source omitted (it will be supplied by the
previous action's output). -/
def compactControls (b : Action) :=
  (b.fs, (b.p, (tally b.i.P, tally b.i.b, tally b.i.S)))

/-- Reassociation `(controls, out) ↦ wire`: nest the parked source as the
stock's flat records. -/
def reassocPair
    (z : (List Factor × (Word × (Tally × Tally × Tally))) × List (List Word)) :
    List Factor × (Word × ((Tally × Tally × Tally) × List (List Word))) :=
  (z.1.1, (z.1.2.1, (z.1.2.2, z.2)))

theorem reassocPair_easy : Easy reassocPair := by
  unfold reassocPair
  fun_prop

theorem compactControls_size_wire (b : Action) :
    size b.wire = size (compactControls b) + size b.src + 1 := by
  simp only [Action.wire, Action.stock, compactControls, size_prod]
  omega

theorem reassocPair_compactControls (p : ChainPair) :
    reassocPair (compactControls p.1.2, p.1.1.out) = p.1.2.wire := by
  have h := p.property
  simp only [reassocPair, compactControls, Action.wire, Action.stock]
  rw [← h]

/-- Chain two actions. Given a uniform `BoundedTask` on single actions,
priced on both clocks by `a.price d`, from `send a.wire` to `send a.out`,
two chained actions (`b.src = a.out`) run from the pair of `b`'s compact
controls and `a.wire` to `b.out`, at cost
`a.price d + b.price d + size b.wire + size a.out` on both clocks.

Construction: park `b`'s compact controls as a right spectator while `a`
runs, reassociate `(controls, a.out)` to `b.wire` by an `Easy` map, then
run `b`. The intermediate clocks are rescaled to the stated cost by
`BoundedTask.bound`. -/
theorem Action.chain_bounded {d : ℕ}
    (h : BoundedTask (fun a : Action => a.price d) (fun a : Action => a.price d)
      (fun a => send a.wire) (fun a => send a.out)) :
    BoundedTask
      (fun p : ChainPair => p.1.1.price d + p.1.2.price d + size p.1.2.wire + size p.1.1.out)
      (fun p : ChainPair => p.1.1.price d + p.1.2.price d + size p.1.2.wire + size p.1.1.out)
      (fun p : ChainPair => send (compactControls p.1.2, p.1.1.wire))
      (fun p : ChainPair => send p.1.2.out) := by
  -- Step 1: run `a` on the right field, `b`'s compact controls parked left.
  have step1 := (h.on (fun p : ChainPair => p.1.1)).right
    (fun p : ChainPair => send (compactControls p.1.2))
  have step1' : BoundedTask
      (fun p : ChainPair => (send (compactControls p.1.2)).count + p.1.1.price d)
      (fun p : ChainPair => p.1.1.price d + (send (compactControls p.1.2)).count)
      (fun p : ChainPair => send (compactControls p.1.2, p.1.1.wire))
      (fun p : ChainPair => send (compactControls p.1.2, p.1.1.out)) :=
    step1.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 2: reassociate `(controls, a.out)` to `b.wire` (Easy-priced).
  have step2 := BoundedTask.of_time (reassocPair_easy.on
    (fun p : ChainPair => (compactControls p.1.2, p.1.1.out)))
  have step2' : BoundedTask
      (fun p : ChainPair => size (compactControls p.1.2, p.1.1.out))
      (fun p : ChainPair => size (compactControls p.1.2, p.1.1.out) + size (compactControls p.1.2, p.1.1.out))
      (fun p : ChainPair => send (compactControls p.1.2, p.1.1.out))
      (fun p : ChainPair => send (reassocPair (compactControls p.1.2, p.1.1.out))) :=
    step2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 3: run `b`.
  have step3 := h.on (fun p : ChainPair => p.1.2)
  have step2'' := step2'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (reassocPair_compactControls p))
  have hcomp := (step1'.compose step2'').compose step3
  refine hcomp.bound 3 2 (fun p => ?_) (fun p => ?_)
  · have hw : size p.1.2.wire = size (compactControls p.1.2) + size p.1.1.out + 1 := by
      rw [compactControls_size_wire, p.property]
    have hpair : size (compactControls p.1.2, p.1.1.out) =
        size (compactControls p.1.2) + size p.1.1.out + 1 := size_prod _
    change ((send (compactControls p.1.2)).count + p.1.1.price d) +
        size (compactControls p.1.2, p.1.1.out) + p.1.2.price d + 1 ≤
      3 * ((p.1.1.price d + p.1.2.price d + size p.1.2.wire + size p.1.1.out) + 1)
    rw [hw, hpair]
    change (size (compactControls p.1.2) + p.1.1.price d) + _ + p.1.2.price d + 1 ≤ _
    omega
  · have hw : size p.1.2.wire = size (compactControls p.1.2) + size p.1.1.out + 1 := by
      rw [compactControls_size_wire, p.property]
    have hpair : size (compactControls p.1.2, p.1.1.out) =
        size (compactControls p.1.2) + size p.1.1.out + 1 := size_prod _
    change max (max (p.1.1.price d + (send (compactControls p.1.2)).count)
        (size (compactControls p.1.2, p.1.1.out) + size (compactControls p.1.2, p.1.1.out)))
        (p.1.2.price d) + 1 ≤
      2 * ((p.1.1.price d + p.1.2.price d + size p.1.2.wire + size p.1.1.out) + 1)
    rw [hw, hpair]
    change max (max (p.1.1.price d + size (compactControls p.1.2)) _) _ + 1 ≤ _
    omega

#print axioms Action.chain_bounded

end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
