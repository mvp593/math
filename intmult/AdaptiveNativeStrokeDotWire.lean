/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul

/-!
# Native tally dot product on `ZMod p` rows (StrokeMinor.DotWire)

Correctness of the existing `NativePoly.polyTally` (chapters 03 §3 and 04 of
`intmult-handoff/completion-proof`: reductions mod `p` after every scalar
op) on two rows `x y : Fin n → ZMod p` encoded as
`List.ofFn fun i => tally (x i).val`:

`polyTally (tally p, enc x, enc y) = tally (∑ i, x i * y i).val`

for arbitrary `n p` with `[Fact p.Prime]`.  Plus the `Poly` (compact
control) theorem for `polyTally` itself, via its existing checked proof.
No downstream imports; no new axioms beyond the standard ones already in
the upstream `polyTally` theorems.
-/

namespace AdaptiveTape.StrokeMinor.DotWire

open OAI.Computability.IntegerMultiplication.Code

/-- Zipping two `ofFn` rows and taking pairwise products is the `ofFn`
of pairwise products (so its list sum is the `Finset` sum). -/
theorem zip_map_mul_ofFn {n : ℕ} (f g : Fin n → ℕ) :
    (((List.ofFn f).zip (List.ofFn g)).map fun pr => pr.1 * pr.2) =
      List.ofFn fun i => f i * g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zip_cons_cons, List.map_cons]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]

/-- Encoding a `ZMod p` row as tallies of its canonical representatives. -/
theorem polyTally_zmod_dot {n p : ℕ} [Fact p.Prime] (x y : Fin n → ZMod p) :
    AdaptiveTape.NativePoly.polyTally
        (tally p,
          List.ofFn fun i => tally (x i).val,
          List.ofFn fun i => tally (y i).val) =
      tally (∑ i, x i * y i).val := by
  have hprime : p.Prime := Fact.out
  have hppos : 0 < p := hprime.pos
  have : NeZero p := ⟨hppos.ne'⟩
  -- Re-encode the tally rows as `map tally` of the representative rows.
  have hencx : (List.ofFn fun i => tally (x i).val) =
      (List.ofFn fun i => (x i).val).map tally := by
    rw [List.map_ofFn]; rfl
  have hency : (List.ofFn fun i => tally (y i).val) =
      (List.ofFn fun i => (y i).val).map tally := by
    rw [List.map_ofFn]; rfl
  rw [hencx, hency,
    AdaptiveTape.NativePoly.polyTally_tally p _ _ (by simp)]
  rw [zip_map_mul_ofFn, List.sum_ofFn]
  congr 1
  -- `(∑ i, x i * y i).val = (∑ i, (x i).val * (y i).val) % p`
  have hcast : ((∑ i, (x i).val * (y i).val : ℕ) : ZMod p) =
      ∑ i, x i * y i := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast]

/-- Compact (`Poly`) control for `polyTally`, re-exported from
`AdaptiveNativePolyMul.polyTally_poly` (the checked upstream proof). -/
theorem polyTally_dot_poly :
    Poly AdaptiveTape.NativePoly.polyTally :=
  AdaptiveTape.NativePoly.polyTally_poly

#print axioms polyTally_zmod_dot
#print axioms polyTally_dot_poly
#print axioms AdaptiveTape.NativePoly.polyTally_poly

end AdaptiveTape.StrokeMinor.DotWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
