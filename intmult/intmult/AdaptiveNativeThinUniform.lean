/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-!
# Uniform slim/thin tasks (chapters 03–04)

Generalisation of `AdaptiveNativeSlimTask` / `AdaptiveNativeThinGate`:
the arity `m = (q i).val` and the prime `p i` vary with `i`.  No
`B.m` / `p` is hardcoded (the section variables `B, hn, g, hp` are the
ambient batch context only).

`AstraSolve.withTable` is fed `x i` containing a *duplicate* of
`tally (q i).val`; the function `f` computes the tally-`m` argument
from that duplicate by an `Easy` projection, and the tape input of
`withTable` preserves the header `tally (q i).val` as its first
component.  For the gate, `tally (rows m / m^3)` (the thin tally) is
likewise included in `x i`; its size is `Dom` in `rows m`.

Each theorem gives one `∃ C e` bounding time *and* space by
`C * (rows (q i).val + 1)^e` for **all** `i`, under
`hp : ∀ i, p i ≤ (q i).val + 2` and
`ha : Dom (fun i => rows (q i).val) (fun i => size (a i))`.

No downstream or `WalshVisit` imports.
-/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve
  OAI.Computability.IntegerMultiplication.Code
  OAI.Computability.IntegerMultiplication.Bits
  OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 1200000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- `size (tally m) = 2m+1` is `Dom` in `rows m`, since `m ≤ rows m`. -/
theorem dom_tally_query {I : Type} (q : I → NativeGood.Query) :
    Dom (fun i => rows (q i).val) (fun i => size (tally (q i).val)) := by
  refine ⟨1, 3, fun i => ?_⟩
  have h := AstraSolve.arity_rows (q i).property
  simp only [size_tally, tally_length, pow_one]
  omega

/-- `size (tally (p i))` is `Dom` in `rows (q i).val` when `p i ≤ (q i).val + 2`. -/
theorem dom_tally_p {I : Type} (q : I → NativeGood.Query) (pp : I → ℕ)
    (hpp : ∀ i, pp i ≤ (q i).val + 2) :
    Dom (fun i => rows (q i).val) (fun i => size (tally (pp i))) := by
  refine ⟨1, 7, fun i => ?_⟩
  have h := AstraSolve.arity_rows (q i).property
  have h2 := hpp i
  simp only [size_tally, tally_length, pow_one]
  omega

/-- `size (tally (rows m / m^3))` is `Dom` in `rows m`. -/
theorem dom_tally_thin {I : Type} (q : I → NativeGood.Query) :
    Dom (fun i => rows (q i).val)
      (fun i => size (tally (rows (q i).val / (q i).val ^ 3))) := by
  refine ⟨1, 3, fun i => ?_⟩
  have h : rows (q i).val / (q i).val ^ 3 ≤ rows (q i).val :=
    Nat.div_le_self _ _
  simp only [size_tally, tally_length, pow_one]
  omega

/-- Priority: uniform bounded task for `AstraSolve.gate` on all `i`:
from `(tally m, tally m, tally p, tally thin, b₁,b₂,b₃,a,a')` to
`AstraSolve.gate ((((context p m).1.1, b₁,b₂,b₃), tally thin), a, a')`,
where `m = (q i).val`, `p = pp i`, `thin = rows m / m^3`.
The duplicate `tally m` is projected by `f`; the header is preserved. -/
theorem gate_uniform {I : Type} (q : I → NativeGood.Query) (pp : I → ℕ)
    (a : I → Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks)
    (hpp : ∀ i, pp i ≤ (q i).val + 2)
    (ha : Dom (fun i => rows (q i).val) (fun i => size (a i))) :
    ∃ C e : ℕ,
      let cost (i : I) := C * (rows (q i).val + 1) ^ e
      BoundedTask cost cost
        (fun i => send (tally (q i).val, tally (q i).val, tally (pp i),
          tally (rows (q i).val / (q i).val ^ 3), a i))
        (fun i => send (AstraSolve.gate
          ((((AstraSolve.Setup.context (pp i) (q i).val).1.1,
              (a i).1, (a i).2.1, (a i).2.2.1),
            tally (rows (q i).val / (q i).val ^ 3)),
            (a i).2.2.2.1, (a i).2.2.2.2))) := by
  have hx : Dom (fun i => rows (q i).val)
      (fun i => size (tally (q i).val, tally (pp i),
        tally (rows (q i).val / (q i).val ^ 3), a i)) := by
    have hsum := (((dom_tally_query q).add (dom_tally_p q pp hpp)).add
      (dom_tally_thin q)).add ha
    refine (hsum.add (Dom.const _ 6)).mono (fun i => ?_)
    simp only [size_prod]
    omega
  obtain ⟨C, e, h⟩ := AstraSolve.withTable (I := I)
    (A := Tally × Tally × Tally ×
      Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks)
    (B := AstraSolve.Checks)
    q (fun i => (tally (q i).val, tally (pp i),
      tally (rows (q i).val / (q i).val ^ 3), a i))
    (f := fun w : List Word ×
        (Tally × Tally × Tally ×
          Bool × Bool × Bool × AstraSolve.Checks × AstraSolve.Checks) =>
      AstraSolve.gate
        ((((AstraSolve.prepare (w.2.2.1, w.1)).1.1,
            w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1),
          w.2.2.2.1), w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2))
    (by unfold AstraSolve.gate; fun_prop)
    hx
  exact ⟨C, e, h⟩

/-- Uniform bounded task for `AstraSolve.forward` on all `i`:
from `(tally m, tally m, tally p, a)` to
`AstraSolve.forward ((AstraSolve.Setup.context p m, tally m), a)`. -/
theorem forward_uniform {I : Type} (q : I → NativeGood.Query) (pp : I → ℕ)
    (a : I → AstraSolve.Checks)
    (hpp : ∀ i, pp i ≤ (q i).val + 2)
    (ha : Dom (fun i => rows (q i).val) (fun i => size (a i))) :
    ∃ C e : ℕ,
      let cost (i : I) := C * (rows (q i).val + 1) ^ e
      BoundedTask cost cost
        (fun i => send (tally (q i).val, tally (q i).val, tally (pp i), a i))
        (fun i => send (AstraSolve.forward
          ((AstraSolve.Setup.context (pp i) (q i).val,
            tally (q i).val), a i))) := by
  have hx : Dom (fun i => rows (q i).val)
      (fun i => size (tally (q i).val, tally (pp i), a i)) := by
    have hsum := ((dom_tally_query q).add (dom_tally_p q pp hpp)).add ha
    refine (hsum.add (Dom.const _ 4)).mono (fun i => ?_)
    simp only [size_prod]
    omega
  obtain ⟨C, e, h⟩ := AstraSolve.withTable (I := I)
    (A := Tally × Tally × AstraSolve.Checks) (B := AstraSolve.Checks)
    q (fun i => (tally (q i).val, tally (pp i), a i))
    (f := fun w : List Word × (Tally × Tally × AstraSolve.Checks) =>
      AstraSolve.forward
        ((AstraSolve.prepare (w.2.2.1, w.1), w.2.1), w.2.2.2))
    (by unfold AstraSolve.forward; fun_prop)
    hx
  exact ⟨C, e, h⟩

/-- Uniform bounded task for `AstraSolve.finish` on all `i`:
from `(tally m, tally m, tally p, a)` to
`AstraSolve.finish ((AstraSolve.Setup.context p m, tally m), a)`. -/
theorem finish_uniform {I : Type} (q : I → NativeGood.Query) (pp : I → ℕ)
    (a : I → AstraSolve.Checks)
    (hpp : ∀ i, pp i ≤ (q i).val + 2)
    (ha : Dom (fun i => rows (q i).val) (fun i => size (a i))) :
    ∃ C e : ℕ,
      let cost (i : I) := C * (rows (q i).val + 1) ^ e
      BoundedTask cost cost
        (fun i => send (tally (q i).val, tally (q i).val, tally (pp i), a i))
        (fun i => send (AstraSolve.finish
          ((AstraSolve.Setup.context (pp i) (q i).val,
            tally (q i).val), a i))) := by
  have hx : Dom (fun i => rows (q i).val)
      (fun i => size (tally (q i).val, tally (pp i), a i)) := by
    have hsum := ((dom_tally_query q).add (dom_tally_p q pp hpp)).add ha
    refine (hsum.add (Dom.const _ 4)).mono (fun i => ?_)
    simp only [size_prod]
    omega
  obtain ⟨C, e, h⟩ := AstraSolve.withTable (I := I)
    (A := Tally × Tally × AstraSolve.Checks) (B := AstraSolve.Checks)
    q (fun i => (tally (q i).val, tally (pp i), a i))
    (f := fun w : List Word × (Tally × Tally × AstraSolve.Checks) =>
      AstraSolve.finish
        ((AstraSolve.prepare (w.2.2.1, w.1), w.2.1), w.2.2.2))
    (by unfold AstraSolve.finish; fun_prop)
    hx
  exact ⟨C, e, h⟩

/-- Uniform bounded task for `AstraSolve.recover` on all `i`:
from `(tally m, tally m, tally p, signs, a)` to
`AstraSolve.recover ((AstraSolve.Setup.context p m, signs), a)`,
for `a i = (signs, checks) : Word × Checks`. -/
theorem recover_uniform {I : Type} (q : I → NativeGood.Query) (pp : I → ℕ)
    (a : I → Word × AstraSolve.Checks)
    (hpp : ∀ i, pp i ≤ (q i).val + 2)
    (ha : Dom (fun i => rows (q i).val) (fun i => size (a i))) :
    ∃ C e : ℕ,
      let cost (i : I) := C * (rows (q i).val + 1) ^ e
      BoundedTask cost cost
        (fun i => send (tally (q i).val, tally (q i).val, tally (pp i), a i))
        (fun i => send (AstraSolve.recover
          ((AstraSolve.Setup.context (pp i) (q i).val, (a i).1), (a i).2))) := by
  have hx : Dom (fun i => rows (q i).val)
      (fun i => size (tally (q i).val, tally (pp i), a i)) := by
    have hsum := ((dom_tally_query q).add (dom_tally_p q pp hpp)).add ha
    refine (hsum.add (Dom.const _ 4)).mono (fun i => ?_)
    simp only [size_prod]
    omega
  obtain ⟨C, e, h⟩ := AstraSolve.withTable (I := I)
    (A := Tally × Tally × Word × AstraSolve.Checks)
    (B := AstraSolve.Checks)
    q (fun i => (tally (q i).val, tally (pp i), a i))
    (f := fun w : List Word × (Tally × Tally × Word × AstraSolve.Checks) =>
      AstraSolve.recover
        ((AstraSolve.prepare (w.2.2.1, w.1), w.2.2.2.1), w.2.2.2.2))
    (by unfold AstraSolve.recover; fun_prop)
    hx
  exact ⟨C, e, h⟩

#print axioms gate_uniform
#print axioms forward_uniform
#print axioms finish_uniform
#print axioms recover_uniform

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
