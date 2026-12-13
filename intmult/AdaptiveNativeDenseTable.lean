/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowInit
import AdaptiveNativeRowTable
import AdaptiveNativeRowLast

/-!
# The dense cyclotomic table by iterating `next`

Per chapters 03 (§§2–3: scalar work is reduced mod `p` after every
operation, and the initial cyclotomic rows `Φ₀ = 1`, `Φ₁ = X - 1` are
concrete) and 04 (§1: trace by construction — a finite loop appends
the rows it visits in runtime order) of
`intmult-handoff/completion-proof`, this file proves, in
`AdaptiveTape.NativePoly`:

* for an arbitrary step `next : Tally × Tally × List Row → Row` which,
  on the encoded table `(cycloTable k).map (enc n)`, outputs
  `enc n (cyclotomic (k+1) (ZMod p))` for `1 ≤ k` and `k + 1 < n`, the
  outer iteration `tableT next` of `AdaptiveNativeRowTable`, started
  from `initT (tally n, tally p)` (`AdaptiveNativeRowInit`, the stage-1
  table `[Φ₀, Φ₁]`) and run `h - 1` times, produces exactly
  `(cycloTable h).map (enc n)` for `0 < h < n`; and

* the derived lookup: `rowAtT` of that produced table at `tally h`
  (`AdaptiveNativeRowLast`) is `enc n (cyclotomic h (ZMod p))`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open Polynomial
open AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-- One extension of the encoded cyclotomic table: appending
`Φ_{m+1}` (as `enc n`) to `(cycloTable m).map (enc n)` gives
`(cycloTable (m+1)).map (enc n)`.  This is the definitional recursion
of `cycloTable` (`cycloTableNext`/`cycloStep`), with the appended
entry identified as `cyclotomic (m+1)` via
`cycloStep_eq_cyclotomic`, the table agreeing with `cyclotomic` at
every proper divisor of `m+1` by `cycloTable_getD`. -/
theorem cycloTable_succ_map_enc (n m : ℕ) :
    (cycloTable (p := p) (m + 1)).map (enc n) =
      (cycloTable (p := p) m).map (enc n) ++
        [enc n (cyclotomic (m + 1) (ZMod p))] := by
  have hstep : cycloStep (cycloTable (p := p) m) (m + 1) =
      cyclotomic (m + 1) (ZMod p) := by
    apply cycloStep_eq_cyclotomic (Nat.succ_pos m)
    intro d hd
    exact cycloTable_getD (p := p) m d (by
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      omega)
  show (cycloTableNext (cycloTable (p := p) m)).map (enc n) = _
  rw [cycloTableNext, List.map_append, List.map_cons, List.map_nil,
    cycloTable_length, hstep]

/-- **Iteration invariant**: starting from the stage-`1` encoded table,
`s` iterations of the table step `t ↦ t ++ [next (tally n, tally p, t)]`
give the encoded stage-`(1 + s)` cyclotomic table, as long as every
step used is within the range `1 ≤ k`, `k + 1 < n` of the hypothesis. -/
theorem iterate_tableStep_at_cycloTable
    {next : Tally × Tally × List Row → Row} {n : ℕ}
    (hnext : ∀ k : ℕ, 1 ≤ k → k + 1 < n →
      next (tally n, tally p, (cycloTable (p := p) k).map (enc n)) =
        enc n (cyclotomic (k + 1) (ZMod p))) :
    ∀ s : ℕ, 1 + s < n →
      (fun t : List Row => t ++ [next (tally n, tally p, t)])^[s]
          ((cycloTable (p := p) 1).map (enc n)) =
        (cycloTable (p := p) (1 + s)).map (enc n) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega),
      hnext (1 + s) (by omega) (by omega)]
    have hidx : 1 + (s + 1) = (1 + s) + 1 := by omega
    rw [hidx, cycloTable_succ_map_enc]

/-- **The dense table**: for `0 < h < n`, iterating `next` via `tableT`
(h-1 times) from `initT (tally n, tally p)` reproduces exactly the
encoded cyclotomic table `(cycloTable h).map (enc n)`, given that
`next`, on the encoded table at stage `k` (`1 ≤ k`, `k + 1 < n`),
outputs `enc n (cyclotomic (k+1) (ZMod p))`.  The count matches:
`initT` has the two rows `Φ₀, Φ₁`, and `h - 1` steps append
`Φ₂, …, Φ_h` (none at all when `h = 1`). -/
theorem tableT_next_tally_eq
    {next : Tally × Tally × List Row → Row} {n h : ℕ}
    (hnext : ∀ k : ℕ, 1 ≤ k → k + 1 < n →
      next (tally n, tally p, (cycloTable (p := p) k).map (enc n)) =
        enc n (cyclotomic (k + 1) (ZMod p)))
    (hh0 : 0 < h) (hhn : h < n) :
    tableT next (tally (h - 1), tally n, tally p, initT (tally n, tally p)) =
      (cycloTable (p := p) h).map (enc n) := by
  unfold tableT
  simp only [tally_length]
  rw [initT_tally_eq (p := p) n]
  have hiter :=
    iterate_tableStep_at_cycloTable (next := next) (n := n) (p := p) hnext
      (h - 1) (by omega)
  have hidx : 1 + (h - 1) = h := by omega
  rw [hidx] at hiter
  exact hiter

/-- **Derived lookup at `h`**: `rowAtT` of the table produced in
`tableT_next_tally_eq`, read at the tally index `tally h`, is exactly
`enc n (cyclotomic h (ZMod p))`. -/
theorem rowAtT_tableT_next_tally_eq
    {next : Tally × Tally × List Row → Row} {n h : ℕ}
    (hnext : ∀ k : ℕ, 1 ≤ k → k + 1 < n →
      next (tally n, tally p, (cycloTable (p := p) k).map (enc n)) =
        enc n (cyclotomic (k + 1) (ZMod p)))
    (hh0 : 0 < h) (hhn : h < n) :
    rowAtT (tableT next (tally (h - 1), tally n, tally p,
      initT (tally n, tally p)), tally h) =
      enc n (cyclotomic h (ZMod p)) := by
  rw [tableT_next_tally_eq (next := next) (p := p) hnext hh0 hhn]
  exact rowAtT_cycloTable (p := p) n h

#print axioms cycloTable_succ_map_enc
#print axioms iterate_tableStep_at_cycloTable
#print axioms tableT_next_tally_eq
#print axioms rowAtT_tableT_next_tally_eq

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
