/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDose
import AdaptiveNativePriceStep

/-! Effective `Poly` control for the physical stroke-feed stride.

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file mints,
uniformly for ALL parameters `p k f m G` (none hardcoded), the compact
feed instruction for `StrokeDose.stride` (`AdaptiveNativeStrokeDose`) on
the physical input

`(isPair, width, m, aIndex, srcIndex) : Bool × Tally × Tally × Tally × Tally`

where `width = tally (hammingReserve p k)`, `aIndex = tally (axisIndex p k a).val`
at the actual target axis `a`, and `srcIndex` is `tally (axisIndex p k b).val`
for an axis source `.inl b`, resp. `tally j.val` for a pair source `.inr j`.

A recipe `(e, u, v) : Tally × Bool × Bool` evaluates (at external `f G S`) to
`(2^f)^e.length * (if u then G else 1) * (if v then S else 1)`.

The two physical strides are

* axis source `.inl b`:
  `restExp + m + m + aIndex` with `u = true (G)`, `v = false`
  (`rest b f * middle f m G * front a f`, `middle = (2^f)^m * G * (2^f)^m`);
* pair source `.inr j`:
  `(m - 1 - j) + m + aIndex` with `u = true (G)`, `v = false`
  (`(2^f)^(m-1-j) * G * (2^f)^m * front a f`).

Tally arithmetic is only append (`addTally`) and truncated drop
(`subTally`) from `AdaptiveTape.NativePrice`, plus `Poly.choose` on the
`isPair` tag. No downstream/WalshVisit imports. -/

namespace AdaptiveTape.StrokeMinor.FeedRecipe

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraTri
open AdaptiveTape.NativeSite.AstraMint.StrokeDose

noncomputable section

/-- Physical input `(isPair, width, m, aIndex, srcIndex)`. -/
abbrev FeedInput := Bool × Tally × Tally × Tally × Tally

/-- One recipe `(e, u, v)`: exponent tally, `G`-flag, `S`-flag. -/
abbrev Recipe := Tally × Bool × Bool

/-- Evaluation of a recipe at digit base `2^f` and factors `G`, `S`. -/
def evalRecipe (f G S : ℕ) (r : Recipe) : ℕ :=
  (2 ^ f) ^ r.1.length * (if r.2.1 then G else 1) * (if r.2.2 then S else 1)

/-- Reserve tail exponent `width - 1 - srcIndex` (the `rest b` exponent). -/
def restExp (q : FeedInput) : Tally :=
  subTally (subTally (q.2.1, tally 1), q.2.2.2.2)

/-- Main tail exponent `m - 1 - srcIndex` (the pair-source exponent). -/
def tailExp (q : FeedInput) : Tally :=
  subTally (subTally (q.2.2.1, tally 1), q.2.2.2.2)

/-- Axis-source recipe: `e = (width-1-srcIndex) + m + m + aIndex`, `u = true`, `v = false`. -/
def axisRecipe (q : FeedInput) : Recipe :=
  (addTally (addTally (addTally (restExp q, q.2.2.1), q.2.2.1), q.2.2.2.1), true, false)

/-- Pair-source recipe: `e = (m-1-srcIndex) + m + aIndex`, `u = true`, `v = false`. -/
def pairRecipe (q : FeedInput) : Recipe :=
  (addTally (addTally (tailExp q, q.2.2.1), q.2.2.2.1), true, false)

/-- Side-selected feed recipe: `isPair = true` picks the `.inr j` stride. -/
def feedRecipe (q : FeedInput) : Recipe :=
  bif q.1 then pairRecipe q else axisRecipe q

/-! ## Poly -/

@[fun_prop]
theorem restExp_poly : Poly restExp := by
  unfold restExp
  fun_prop

@[fun_prop]
theorem tailExp_poly : Poly tailExp := by
  unfold tailExp
  fun_prop

@[fun_prop]
theorem axisRecipe_poly : Poly axisRecipe := by
  have hr : Poly (fun q : FeedInput => restExp q) := restExp_poly
  have hm : Poly (fun q : FeedInput => q.2.2.1) := by fun_prop
  have ha : Poly (fun q : FeedInput => q.2.2.2.1) := by fun_prop
  unfold axisRecipe
  fun_prop

@[fun_prop]
theorem pairRecipe_poly : Poly pairRecipe := by
  have ht : Poly (fun q : FeedInput => tailExp q) := tailExp_poly
  have hm : Poly (fun q : FeedInput => q.2.2.1) := by fun_prop
  have ha : Poly (fun q : FeedInput => q.2.2.2.1) := by fun_prop
  unfold pairRecipe
  fun_prop

/-- **`feedRecipe` is `Poly`** on `Bool × Tally × Tally × Tally × Tally`:
`isPair` choice (`Poly.choose`) between the axis and pair constructions. -/
theorem feedRecipe_poly : Poly feedRecipe := by
  have htag : Poly (fun q : FeedInput => q.1) := by fun_prop
  unfold feedRecipe
  exact Poly.choose htag pairRecipe_poly axisRecipe_poly

/-! ## Exact evaluation on the actual axis and width -/

variable {p k f m G S : ℕ}

/-- **Exact axis-source evaluation**: at `width = hammingReserve p k` and the
actual `axisIndex p k a` (source axis `b` carried in `srcIndex`), the recipe
value is exactly `StrokeDose.stride (.inl b) a f G`, for all parameters. -/
theorem eval_axis (a b : Axis p k) :
    evalRecipe f G S
        (feedRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally (axisIndex p k b).val))
      = stride (m := m) (.inl b) a f G := by
  simp only [feedRecipe, cond_false, axisRecipe, evalRecipe, addTally_tally,
    subTally_tally, restExp, tally_length]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (hammingReserve p k - 1 - (axisIndex p k b).val + m + m
        + (axisIndex p k a).val) * G
      = rest b f * middle f m G * front a f
  rw [pow_add, pow_add, pow_add]
  simp only [rest, front, middle]
  ring

/-- **Exact pair-source evaluation**: at `width = hammingReserve p k`, the
actual `axisIndex p k a`, and `srcIndex = j.val`, the recipe value is exactly
`StrokeDose.stride (.inr j) a f G`, for all parameters. -/
theorem eval_pair (a : Axis p k) (j : Fin m) :
    evalRecipe f G S
        (feedRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val))
      = stride (m := m) (.inr j) a f G := by
  simp only [feedRecipe, cond_true, pairRecipe, evalRecipe, addTally_tally,
    subTally_tally, tailExp, tally_length]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (m - 1 - j.val + m + (axisIndex p k a).val) * G
      = (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f
  simp only [front]
  ring

/-- Combined exactness on both sources, at the actual `axisIndex` and width. -/
theorem feedRecipe_exact (a b : Axis p k) (j : Fin m) :
    evalRecipe f G S
        (feedRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally (axisIndex p k b).val))
      = stride (m := m) (.inl b) a f G
    ∧ evalRecipe f G S
        (feedRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val))
      = stride (m := m) (.inr j) a f G :=
  ⟨eval_axis a b, eval_pair a j⟩

#print axioms feedRecipe_poly
#print axioms eval_axis
#print axioms eval_pair
#print axioms feedRecipe_exact

end
end AdaptiveTape.StrokeMinor.FeedRecipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
