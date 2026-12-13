/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTab

/-!
# Uniform dense atlas by one-step shift

Per chapters 03 (elementary enumerations in ascending order; indexed
tables) and 04 (trace by construction: a finite loop concatenates the
lists of its visited indices in runtime order) of
`intmult-handoff/completion-proof`, this file packages a row generator
`row : Tally × Tally → Tally × List (List Word)` into a uniform atlas
over the second tally bound: the entry at index `i` is
`row (p, tally (i + 1))`.  The `+1` shift is `addTally (·, tally 1)`,
so the first atlas entry is the row at `b = 1` (never the degenerate
`b = 0`), matching `List.ofFn (fun i : Fin g => row (tally p, tally (i+1)))`
as used by `.scratch/astra6/mint/AdaptiveNativeAstraMintAtlas.lean`.

`Poly` is inherited from `tabulateT_poly` (`AdaptiveNativeRowTab`)
composed with the shifted-index preparation; the exact `List.ofFn`
readback on tally bounds is inherited from `tabulateT_tally` and
`addTally_tally`, transported along the given identification of the
generic family `F` (for `b > 0`) with `row (tally p, tally b)`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open NativeMatrix NativePrice
open OAI.Computability.IntegerMultiplication Code Bits

/-- The uniform dense atlas: from `(tally p, tally g)`, the list of
rows `row (tally p, tally (i + 1))` for `i < g`, gathered by
`tabulateT` at the shifted index `addTally (x.2, tally 1)`. -/
def atlasT (row : Tally × Tally → Tally × List (List Word))
    (q : Tally × Tally) : List (Tally × List (List Word)) :=
  tabulateT (fun x => row (x.1, addTally (x.2, tally 1))) q

/-- The shifted-index row map is `Poly` from `Poly row`: prepare
`x ↦ (x.1, addTally (x.2, tally 1))` (projections paired with the
`addTally_poly` leaf at the constant `tally 1`), then apply `row`. -/
theorem atlasT_inner_poly {row : Tally × Tally → Tally × List (List Word)}
    (hrow : Poly row) :
    Poly (fun x : Tally × Tally => row (x.1, addTally (x.2, tally 1))) := by
  have hpair : Poly (fun x : Tally × Tally => (x.2, tally 1)) :=
    (by fun_prop : Poly (fun x : Tally × Tally => x.2)).pair
      (by fun_prop : Poly (fun _ : Tally × Tally => tally 1))
  have hadd : Poly (fun x : Tally × Tally => addTally (x.2, tally 1)) :=
    hpair.compose addTally_poly
  have hprep : Poly (fun x : Tally × Tally =>
      (x.1, addTally (x.2, tally 1))) :=
    (by fun_prop : Poly (fun x : Tally × Tally => x.1)).pair hadd
  exact hprep.compose hrow

/-- **The uniform dense atlas is `Poly`** from `Poly row`, by
`tabulateT_poly` applied to the shifted-index row map. -/
theorem atlasT_poly {row : Tally × Tally → Tally × List (List Word)}
    (hrow : Poly row) : Poly (atlasT row) := by
  unfold atlasT
  exact tabulateT_poly (atlasT_inner_poly hrow)

/-- Exact `List.ofFn` readback on tally bounds: at `(tally p, tally g)`
the atlas is `[F 1, F 2, …, F g]`, where `F b hb` is the generic
positive-`b` family identified with `row (tally p, tally b)`. -/
theorem atlasT_readback {row : Tally × Tally → Tally × List (List Word)}
    {p : ℕ}
    {F : ∀ b : ℕ, 0 < b → Tally × List (List Word)}
    (hF : ∀ b (hb : 0 < b), F b hb = row (tally p, tally b))
    (g : ℕ) :
    atlasT row (tally p, tally g) =
      List.ofFn (fun i : Fin g => F (i.val + 1) (Nat.succ_pos i.val)) := by
  unfold atlasT
  rw [tabulateT_tally]
  congr 1
  funext i
  show row (tally p, addTally (tally i.val, tally 1)) =
    F (i.val + 1) (Nat.succ_pos i.val)
  rw [addTally_tally, hF]

#print axioms atlasT_poly
#print axioms atlasT_readback

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
