/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFirst
import AdaptiveNativeStrokeSecond
import AdaptiveNativePriceStep

/-! Pull recipes for both scalar gather pulls, as a single `Poly` on
`Bool × Tally × Tally × Tally × Tally = (second, width, m, aIndex, j)`.

A recipe `(e, u, v) : Tally × Bool × Bool` evaluated at `(f, G, S)` is
`(2^f)^e.length * (if u then G else 1) * (if v then S else 1)`.

First pull (`StrokeFirst`, `second = false`):
pre  `e = width + j`,                `u = false`, `v = false`;
post `e = (m-1-j) + m + width`,      `u = true (G)`, `v = true (S)`;
stride `e = (width-1-aIndex) + j`,   `u = false`, `v = false`.

Second pull (`StrokeSecond`, `second = true`):
pre  `e = width + m + j`,            `u = true (G)`, `v = false`;
post `e = (m-1-j) + width`,          `u = false`, `v = true (S)`;
stride `e = m + (width-1-aIndex) + j`, `u = true (G)`, `v = false`.

All parameters (`f G S p k m`, axis, `j`) vary; no `m`, `p` is hardcoded.
The chosen flags read off the literal definitions of `prePull`,
`postPull`, `stridePull` (first) and `preCountSecond`,
`postCountSecond`, `strideSecond` (second); the exponents are the
`rest`/`tail` block exponents assembled by `addTally`/`subTally`. -/
namespace AdaptiveTape.StrokeMinor.PullRecipe
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraTri
open AdaptiveTape.NativeSite.AstraMint.StrokeFirst
open AdaptiveTape.NativeSite.AstraMint.StrokeSecond

noncomputable section

/-- Input `(second, width, m, aIndex, j)` as tallies plus the side flag. -/
abbrev PullInput := Bool × Tally × Tally × Tally × Tally

/-- One recipe `(e, u, v)`. -/
abbrev Recipe := Tally × Bool × Bool

/-- Evaluation of a recipe at digit base `2^f` and factors `G`, `S`. -/
def evalRecipe (f G S : ℕ) (r : Recipe) : ℕ :=
  (2 ^ f) ^ r.1.length * (if r.2.1 then G else 1) * (if r.2.2 then S else 1)

/-- Reserve tail exponent `width - 1 - aIndex` (the `rest` exponent). -/
def restExp (q : PullInput) : Tally :=
  subTally (subTally (q.2.1, tally 1), q.2.2.2.1)

/-- Main tail exponent `m - 1 - j`. -/
def tailExp (q : PullInput) : Tally :=
  subTally (subTally (q.2.2.1, tally 1), q.2.2.2.2)

/-- The three first-pull recipes. -/
def firstRecipes (q : PullInput) : Recipe × Recipe × Recipe :=
  ((addTally (q.2.1, q.2.2.2.2), false, false),
   (addTally (addTally (tailExp q, q.2.2.1), q.2.1), true, true),
   (addTally (restExp q, q.2.2.2.2), false, false))

/-- The three second-pull recipes. -/
def secondRecipes (q : PullInput) : Recipe × Recipe × Recipe :=
  ((addTally (addTally (q.2.1, q.2.2.1), q.2.2.2.2), true, false),
   (addTally (tailExp q, q.2.1), false, true),
   (addTally (addTally (q.2.2.1, restExp q), q.2.2.2.2), true, false))

/-- Side-selected pull recipes: `second = true` picks the second pull. -/
def pullRecipe (q : PullInput) : Recipe × Recipe × Recipe :=
  cond q.1 (secondRecipes q) (firstRecipes q)

/-! ## Poly -/

@[fun_prop]
theorem restExp_poly : Poly restExp := by
  unfold restExp
  fun_prop

@[fun_prop]
theorem tailExp_poly : Poly tailExp := by
  unfold tailExp
  fun_prop

theorem firstRecipes_poly : Poly firstRecipes := by
  unfold firstRecipes
  fun_prop

theorem secondRecipes_poly : Poly secondRecipes := by
  unfold secondRecipes
  fun_prop

/-- **`pullRecipe` is `Poly`**: side selection by `Poly.choose` of the
two branch constructions. -/
theorem pullRecipe_poly : Poly pullRecipe := by
  have hcond : Poly (fun q : PullInput => q.1) := by fun_prop
  have h := Poly.choose hcond secondRecipes_poly firstRecipes_poly
  exact h

/-! ## Exact evaluation on the actual axis and width -/

variable {p k f m G S : ℕ}

theorem eval_first_pre (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).1
      = prePull p k f j := by
  simp only [pullRecipe, cond_false, firstRecipes, evalRecipe, addTally_tally,
    tally_length]
  simp only [Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (hammingReserve p k + j.val) = radix p k f * (2 ^ f) ^ j.val
  rw [pow_add]

theorem eval_first_post (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.1
      = postPull p k f m G S j := by
  simp only [pullRecipe, cond_false, firstRecipes, evalRecipe, addTally_tally,
    subTally_tally, tailExp, tally_length]
  simp only [if_true]
  show (2 ^ f) ^ (m - 1 - j.val + m + hammingReserve p k) * G * S
      = (2 ^ f) ^ (m - 1 - j.val) * G * ((2 ^ f) ^ m * (radix p k f * S))
  rw [pow_add, pow_add]
  ring

theorem eval_first_stride (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.2
      = stridePull (f := f) (p := p) (k := k) j a := by
  simp only [pullRecipe, cond_false, firstRecipes, evalRecipe, addTally_tally,
    subTally_tally, restExp, tally_length]
  simp only [Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (hammingReserve p k - 1 - (axisIndex p k a).val + j.val)
      = rest a f * (2 ^ f) ^ j.val
  rw [pow_add]

theorem eval_second_pre (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).1
      = preCountSecond p k f m G j := by
  simp only [pullRecipe, cond_true, secondRecipes, evalRecipe, addTally_tally,
    tally_length]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (hammingReserve p k + m + j.val) * G
      = (2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val
  rw [pow_add, pow_add]
  ring

theorem eval_second_post (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.1
      = postCountSecond p k f m S j := by
  simp only [pullRecipe, cond_true, secondRecipes, evalRecipe, addTally_tally,
    subTally_tally, tailExp, tally_length]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (m - 1 - j.val + hammingReserve p k) * S
      = (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ hammingReserve p k * S)
  rw [pow_add]
  ring

theorem eval_second_stride (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.2
      = strideSecond (f := f) (G := G) (p := p) (k := k) j a := by
  simp only [pullRecipe, cond_true, secondRecipes, evalRecipe, addTally_tally,
    subTally_tally, restExp, tally_length]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  show (2 ^ f) ^ (m + (hammingReserve p k - 1 - (axisIndex p k a).val) + j.val) * G
      = G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val
  rw [pow_add, pow_add]
  ring

/-- Combined exactness for the first pull on the actual axis/width. -/
theorem pullRecipe_exact_first (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).1
      = prePull p k f j
    ∧ evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.1
      = postPull p k f m G S j
    ∧ evalRecipe f G S
        (pullRecipe (false, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.2
      = stridePull (f := f) (p := p) (k := k) j a :=
  ⟨eval_first_pre a j, eval_first_post a j, eval_first_stride a j⟩

/-- Combined exactness for the second pull on the actual axis/width. -/
theorem pullRecipe_exact_second (a : AstraPivot.Axis p k) (j : Fin m) :
    evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).1
      = preCountSecond p k f m G j
    ∧ evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.1
      = postCountSecond p k f m S j
    ∧ evalRecipe f G S
        (pullRecipe (true, tally (hammingReserve p k), tally m,
          tally (axisIndex p k a).val, tally j.val)).2.2
      = strideSecond (f := f) (G := G) (p := p) (k := k) j a :=
  ⟨eval_second_pre a j, eval_second_post a j, eval_second_stride a j⟩

#print axioms pullRecipe_poly
#print axioms eval_first_pre
#print axioms eval_first_post
#print axioms eval_first_stride
#print axioms eval_second_pre
#print axioms eval_second_post
#print axioms eval_second_stride
#print axioms pullRecipe_exact_first
#print axioms pullRecipe_exact_second

end
end AdaptiveTape.StrokeMinor.PullRecipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
