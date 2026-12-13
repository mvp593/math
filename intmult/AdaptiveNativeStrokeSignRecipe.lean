/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriLoc
import AdaptiveNativePriceStep

/-! Effective `Poly` controls for the two physical native sign instructions.

Per chapters 03–04 of `intmult-handoff/completion-proof`, the native sign
splits a packed Hamming reserve at the actual axis
(`AdaptiveNativeAstraTriDigit.front`/`rest`, `AdaptiveTape.NativeSite.AstraTri.pre`/
`post` in `AdaptiveNativeAstraTriLoc`).  This file mint​s, uniformly for ALL
parameters `p k f m G S` (none hardcoded), the two compact instructions

* `(b, width, m, aIndex) ↦ recipe for AstraTri.pre b a f m G`,
* `(b, width, m, aIndex) ↦ recipe for AstraTri.post b a f m G S`,

on the physical input `(b, width, m, aIndex) : Bool × Tally × Tally × Tally`,
where `width = tally (hammingReserve p k)` and
`aIndex = tally (axisIndex p k a).val` at the actual axis `a`.
A recipe `(e, u, v) : Tally × Bool × Bool` evaluates (at external `f G S`) to
`(2^f)^e.length * (if u then G else 1) * (if v then S else 1)`.

The tally arithmetic is only append (`addTally`) and truncated drop
(`subTally`) from `AdaptiveTape.NativePrice` (`AdaptiveNativePriceStep`),
plus `Poly.choose` on the Bool tag — no downstream/WalshVisit imports, no
gate oracles, and `G`/`S` occur solely as the two recipe flags.
-/

namespace AdaptiveTape.StrokeMinor.SignRecipe

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraTri

noncomputable section

variable {p k f m G S : ℕ}

/-- A recipe `(e, u, v)`: exponent tally, `G`-flag, `S`-flag. -/
abbrev Recipe := Tally × Bool × Bool

/-- Evaluation of a recipe at digit width `f` and spectator counts `G, S`. -/
def recipeValue (f G S : ℕ) (r : Recipe) : ℕ :=
  (2 ^ f) ^ r.1.length * (if r.2.1 then G else 1) * (if r.2.2 then S else 1)

/-- The truncated rest exponent tally `width - 1 - aIndex` on tallies. -/
def restTally (q : Bool × Tally × Tally × Tally) : Tally :=
  subTally (subTally (q.2.1, tally 1), q.2.2.2)

/-- Physical definition of the `pre` recipe:
`b = false ↦ (aIndex, false, false)`,
`b = true ↦ (width + m + m + aIndex, true, false)` (tally appends). -/
def signPre (q : Bool × Tally × Tally × Tally) : Recipe :=
  (bif q.1 then addTally (addTally (addTally (q.2.1, q.2.2.1), q.2.2.1), q.2.2.2)
   else q.2.2.2,
   q.1, false)

/-- Physical definition of the `post` recipe:
`b = true ↦ (width - 1 - aIndex, false, true)`,
`b = false ↦ ((width - 1 - aIndex) + m + m + width, true, true)`. -/
def signPost (q : Bool × Tally × Tally × Tally) : Recipe :=
  (bif q.1 then restTally q
   else addTally (addTally (addTally (restTally q, q.2.2.1), q.2.2.1), q.2.1),
   !q.1, true)

/-- **`signPre` is `Poly`** on `(Bool × Tally × Tally × Tally)`: Bool choice
(`Poly.choose`) between tally appends (`addTally`) and the index tally. -/
theorem signPre_poly : Poly signPre := by
  unfold signPre
  fun_prop

/-- **`signPost` is `Poly`** on `(Bool × Tally × Tally × Tally)`: Bool choice
between the truncated-subtraction rest tally and its appends with `m, m, width`. -/
theorem signPost_poly : Poly signPost := by
  unfold signPost restTally
  fun_prop

/-- The rest tally length on tally inputs is the truncated exponent. -/
theorem restTally_length_tally (b : Bool) (w m idx : ℕ) :
    (restTally (b, tally w, tally m, tally idx)).length = w - 1 - idx := by
  have h1 : subTally (tally w, tally 1) = tally (w - 1) := subTally_tally w 1
  show (subTally (subTally (tally w, tally 1), tally idx)).length = _
  rw [h1, subTally_tally, tally_length]

theorem addTally_length (x y : Tally) :
    (addTally (x, y)).length = x.length + y.length := List.length_append

/-- **Exact `pre` evaluation** at the actual axis `a`, with
`width = hammingReserve p k` and `aIndex = (axisIndex p k a).val`:
the recipe value is exactly `AstraTri.pre b a f m G`, for every `b`. -/
theorem signPre_value (b : Bool) (a : Axis p k) (f m G S : ℕ) :
    recipeValue f G S
        (signPre (b, tally (hammingReserve p k), tally m, tally (axisIndex p k a).val)) =
      pre b a f m G := by
  cases b <;>
    simp only [signPre, recipeValue, Bool.false_eq_true, Bool.cond_false,
      Bool.cond_true, ite_false, ite_true, mul_one, addTally_length,
      tally_length, pre, middle, radix, front] <;>
    try ring <;>
    (rw [pow_add, pow_add, pow_add]; ring)

/-- **Exact `post` evaluation** at the actual axis `a`, with
`width = hammingReserve p k` and `aIndex = (axisIndex p k a).val`:
the recipe value is exactly `AstraTri.post b a f m G S`, for every `b`. -/
theorem signPost_value (b : Bool) (a : Axis p k) (f m G S : ℕ) :
    recipeValue f G S
        (signPost (b, tally (hammingReserve p k), tally m, tally (axisIndex p k a).val)) =
      post b a f m G S := by
  have hrest : ∀ b : Bool, (restTally (b, tally (hammingReserve p k), tally m,
      tally (axisIndex p k a).val)).length =
      hammingReserve p k - 1 - (axisIndex p k a).val :=
    fun b => restTally_length_tally _ _ _ _
  cases b <;>
    simp only [signPost, recipeValue, Bool.false_eq_true, Bool.cond_false,
      Bool.cond_true, ite_false, ite_true, mul_one, addTally_length,
      tally_length, post, middle, radix, rest, hrest]
  · simp only [Bool.not_false, ite_true]
    ring
  · simp

/-- **Both recipes together**: on the physical input
`(b, tally (hammingReserve p k), tally m, tally (axisIndex p k a).val)`
the two `Poly` recipes evaluate exactly to `AstraTri.pre` and `AstraTri.post`
at the actual axis `a`, for all `p k f m G S` and both `b`. -/
theorem signRecipes_value (b : Bool) (a : Axis p k) (f m G S : ℕ) :
    recipeValue f G S
        (signPre (b, tally (hammingReserve p k), tally m, tally (axisIndex p k a).val)) =
      pre b a f m G ∧
    recipeValue f G S
        (signPost (b, tally (hammingReserve p k), tally m, tally (axisIndex p k a).val)) =
      post b a f m G S :=
  ⟨signPre_value b a f m G S, signPost_value b a f m G S⟩

#print axioms signPre_poly
#print axioms signPost_poly
#print axioms restTally_length_tally
#print axioms signPre_value
#print axioms signPost_value
#print axioms signRecipes_value

end
end AdaptiveTape.StrokeMinor.SignRecipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
