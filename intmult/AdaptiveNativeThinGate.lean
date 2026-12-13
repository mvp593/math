/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-!
# Uniform bounded task for the thin spectral gate (chapters 03–04)

One `AstraSolve.route` step at a row `i` is one `AstraSolve.gate` call:
the header is the field header of the synthesized context
`AstraSolve.Setup.context p B.m = AstraSolve.prepare (tally p, table B.m)`,
the three bools are the route direction and the two header comparisons
`decide (i < Q i)`, `decide (Q i < i)` (`AstraSolve.headers`), the tally is
`tally B.thin`, and the two check inputs are the original row `a i` and the
swapped row `a (Q i)`.

Starting from the tape input `(tally B.m, tally p, tally B.thin, bools, a, a')`
the shift table is *generated* by `AstraSolve.withTable` (prefixing
`NativeGood.table_task`, exactly as in `AdaptiveNativeSlimTask` and
`AstraSolve.Request.task`): the remaining function is `prepare` (to make
the context header) followed by `gate`, all `Poly`.  The cost is
`C * (rows B.m + 1)^e`, uniform over all inputs with
`size (bools, a, a') ≤ 40 * (rows B.m + 1)^2`.

No downstream or `WalshVisit` imports.
-/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve
  OAI.Computability.IntegerMultiplication.Code
  OAI.Computability.IntegerMultiplication.Bits
  OAI.Computability.NearSquareRoot.Space

noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- Bounded single-row gate inputs: the direction/sign bools from
`AstraSolve.headers` together with the original and swapped `Checks`. -/
abbrev BoundedGateInput :=
  {s : Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks //
    size s ≤ 40 * (rows B.m + 1) ^ 2}

/-- The constant query at arity `B.m` used by every task below. -/
def batchQuery : NativeGood.Query := ⟨B.m, B.arity⟩

/-- `Dom` bound for the tally inputs paired with a bounded gate input. -/
theorem dom_tally_gate :
    Dom (fun _ : B.BoundedGateInput => rows B.m)
      (fun i => size (tally p, tally B.thin, i.1)) := by
  have hb : ∀ b : Bool, size b = 1 := fun b => by cases b <;> rfl
  have hthin : B.thin ≤ (rows B.m + 1) ^ 2 := by
    calc B.thin ≤ rows B.m := Nat.div_le_self _ _
      _ ≤ rows B.m + 1 := Nat.le_succ _
      _ ≤ (rows B.m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine (Dom.const _ (2 * p + 2 * B.thin + 40 * (rows B.m + 1) ^ 2 + 6)).mono
    (fun i => ?_)
  have hi := i.2
  simp only [size_prod, size_tally, tally_length, hb] at hi ⊢
  omega

/-- Uniform bounded task for `AstraSolve.gate` on one row: from
`(tally B.m, tally p, tally B.thin, b₁, b₂, b₃, a, a')` to
`AstraSolve.gate (((context header, b₁, b₂, b₃), tally B.thin), a, a')`,
where the context header is `(AstraSolve.Setup.context p B.m).1.1`,
synthesized via `AstraSolve.withTable` from `tally p` and the generated
shift table, for every bounded `(b₁, b₂, b₃, a, a')`. -/

theorem gate_boundedTask :
    ∃ C e : ℕ,
      let cost (_ : B.BoundedGateInput) := C * (rows B.m + 1) ^ e
      BoundedTask cost cost
        (fun i => send (tally B.m, tally p, tally B.thin, i.1))
        (fun i => send (AstraSolve.gate
          ((((AstraSolve.Setup.context p B.m).1.1,
              i.1.1, i.1.2.1, i.1.2.2.1), tally B.thin),
            i.1.2.2.2.1, i.1.2.2.2.2))) := by
  obtain ⟨C, e, h⟩ := AstraSolve.withTable (I := B.BoundedGateInput)
    (A := Tally × Tally × Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks)
    (B := AstraSolve.Checks)
    (fun _ => B.batchQuery) (fun i => (tally p, tally B.thin, i.1))
    (f := fun q : List Word ×
        (Tally × Tally × Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks) =>
      AstraSolve.gate
        ((((AstraSolve.prepare (q.2.1, q.1)).1.1,
            q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1),
          q.2.2.1), q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2))
    (by unfold AstraSolve.gate; fun_prop)
    (B.dom_tally_gate (p := p))
  refine ⟨C, e, ?_⟩
  exact h

/-- Pointwise form of `gate_boundedTask` for bare bools and check rows. -/

theorem gate_boundedTask_of (b₁ b₂ b₃ : Bool)
    (a a' : AstraSolve.Checks)
    (ha : size (b₁, b₂, b₃, a, a') ≤ 40 * (rows B.m + 1) ^ 2) :
    ∃ C e : ℕ,
      let cost (_ : Unit) := C * (rows B.m + 1) ^ e
      BoundedTask cost cost
        (fun _ => send (tally B.m, tally p, tally B.thin, b₁, b₂, b₃, a, a'))
        (fun _ => send (AstraSolve.gate
          ((((AstraSolve.Setup.context p B.m).1.1, b₁, b₂, b₃), tally B.thin),
            a, a'))) := by
  obtain ⟨C, e, h⟩ := B.gate_boundedTask (p := p)
  exact ⟨C, e, h.on (fun _ => ⟨(b₁, b₂, b₃, a, a'), ha⟩)⟩

/-- Row form: one `AstraSolve.route` step at row `i`, with the sign bools
`decide (i < Q i)` and `decide (Q i < i)` from `AstraSolve.headers`, the
original row `a i` and the swapped row `a (Q i)`. -/

theorem gate_boundedTask_route (b : Bool) (Q : Fin B.S → Fin B.S)
    (a : Fin B.S → AstraSolve.Checks) (i : Fin B.S)
    (ha : size (b, decide (i < Q i), decide (Q i < i), a i, a (Q i))
      ≤ 40 * (rows B.m + 1) ^ 2) :
    ∃ C e : ℕ,
      let cost (_ : Unit) := C * (rows B.m + 1) ^ e
      BoundedTask cost cost
        (fun _ => send (tally B.m, tally p, tally B.thin, b,
          decide (i < Q i), decide (Q i < i), a i, a (Q i)))
        (fun _ => send (AstraSolve.route
          (AstraSolve.Setup.context p B.m).1.1 B.thin b Q a i)) := by
  obtain ⟨C, e, h⟩ := B.gate_boundedTask_of (p := p) b
    (decide (i < Q i)) (decide (Q i < i)) (a i) (a (Q i)) ha
  exact ⟨C, e, h⟩

#print axioms dom_tally_gate
#print axioms gate_boundedTask
#print axioms gate_boundedTask_of
#print axioms gate_boundedTask_route

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
