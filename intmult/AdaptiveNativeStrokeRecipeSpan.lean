/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSignRecipe
import AdaptiveNativeStrokeFeedRecipe
import AdaptiveNativeStrokePullRecipe
import AdaptiveNativeStrokePostRecipe

/-! # Exponent span bounds for canonical stroke recipes (slim40, span)

For the canonical `Poly` stroke recipes (`StrokeSignRecipe.signPre`/
`signPost`, `StrokeFeedRecipe.feedRecipe`, `StrokePullRecipe.pullRecipe`,
and the already-solved `StrokePostRecipe.rightExponent`), every output
exponent tally length is bounded by `2 * width + 2 * m` on the *actual*
inputs: `width = hammingReserve p k`, index tallies from the actual
`axisIndex p k a` (source axes included) and `j.val` for `j : Fin m`.
Only exponent (tally length) arithmetic is used — no physical dimensions.

All parameters `p k m` and indices vary; nothing is hardcoded. No new
dependencies beyond the four canonical recipe modules, no downstream
imports, no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.RecipeSpan40

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativePrice

noncomputable section

variable {p k m : ℕ}

/-! ## Sign recipes -/

/-- `signPre` exponent length `≤ 2*width + 2*m` on the actual axis. -/
theorem signPre_length_le_actual (b : Bool) (a : AdaptiveTape.AstraPivot.Axis p k) :
    (AdaptiveTape.StrokeMinor.SignRecipe.signPre
      (b, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val)).1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  cases b <;>
    simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.SignRecipe.signPre, addTally_tally, tally_length] <;>
    omega

/-- `signPost` exponent length `≤ 2*width + 2*m` on the actual axis. -/
theorem signPost_length_le_actual (b : Bool) (a : AdaptiveTape.AstraPivot.Axis p k) :
    (AdaptiveTape.StrokeMinor.SignRecipe.signPost
      (b, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val)).1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  cases b <;>
    simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.SignRecipe.signPost,
      AdaptiveTape.StrokeMinor.SignRecipe.restTally, addTally_tally, subTally_tally,
      tally_length] <;>
    omega

/-! ## Feed recipe -/

/-- Axis-source feed exponent length `≤ 2*width + 2*m` on actual axes. -/
theorem feedAxis_length_le_actual (a b : AdaptiveTape.AstraPivot.Axis p k) :
    (AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe
      (false, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally (AdaptiveTape.AstraPivot.axisIndex p k b).val)).1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hb := (AdaptiveTape.AstraPivot.axisIndex p k b).isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe,
    AdaptiveTape.StrokeMinor.FeedRecipe.axisRecipe,
    AdaptiveTape.StrokeMinor.FeedRecipe.restExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-- Pair-source feed exponent length `≤ 2*width + 2*m` on actual axis and `j`. -/
theorem feedPair_length_le_actual (a : AdaptiveTape.AstraPivot.Axis p k) (j : Fin m) :
    (AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe
      (true, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe,
    AdaptiveTape.StrokeMinor.FeedRecipe.pairRecipe,
    AdaptiveTape.StrokeMinor.FeedRecipe.tailExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-! ## Pull recipes (all six outputs) -/

variable (a : AdaptiveTape.AstraPivot.Axis p k) (j : Fin m)

/-- First pull `pre` exponent length bound. -/
theorem pullFirstPre_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (false, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).1.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.firstRecipes, addTally_tally, tally_length]
  omega

/-- First pull `post` exponent length bound. -/
theorem pullFirstPost_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (false, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.1.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.firstRecipes,
    AdaptiveTape.StrokeMinor.PullRecipe.tailExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-- First pull `stride` exponent length bound. -/
theorem pullFirstStride_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (false, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.2.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.firstRecipes,
    AdaptiveTape.StrokeMinor.PullRecipe.restExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-- Second pull `pre` exponent length bound. -/
theorem pullSecondPre_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (true, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).1.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.secondRecipes, addTally_tally, tally_length]
  omega

/-- Second pull `post` exponent length bound. -/
theorem pullSecondPost_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (true, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.1.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.secondRecipes,
    AdaptiveTape.StrokeMinor.PullRecipe.tailExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-- Second pull `stride` exponent length bound. -/
theorem pullSecondStride_length_le_actual :
    (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (true, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.2.1.length
      ≤ 2 * hammingReserve p k + 2 * m := by
  have ha := (AdaptiveTape.AstraPivot.axisIndex p k a).isLt
  have hj := j.isLt
  simp only [cond_false, cond_true, AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe,
    AdaptiveTape.StrokeMinor.PullRecipe.secondRecipes,
    AdaptiveTape.StrokeMinor.PullRecipe.restExp, addTally_tally, subTally_tally,
    tally_length]
  omega

/-! ## Post recipe (already solved; restated for the unified bound) -/

/-- Post-right exponent length bound, restated from the canonical post file. -/
theorem postRight_length_le_actual (a : AdaptiveTape.AstraPivot.Axis p k) (j : Fin m) :
    (AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe.rightExponent
      (tally m, tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).length
      ≤ 2 * hammingReserve p k + 2 * m :=
  AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe.rightExponent_length_le_actual j a

/-! ## Combined span bound -/

/-- **Unified span bound**: on the actual axis inputs and `j : Fin m`, every
output exponent length of the canonical sign (both `b`), feed (axis and pair
sources), pull (both sides, all three components), and post-right recipes is
at most `2 * hammingReserve p k + 2 * m`. -/
theorem recipeSpan_bound (b second : Bool) (a bAxis : AdaptiveTape.AstraPivot.Axis p k)
    (j : Fin m) :
    (AdaptiveTape.StrokeMinor.SignRecipe.signPre
      (b, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val)).1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.SignRecipe.signPost
      (b, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val)).1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe
      (false, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally (AdaptiveTape.AstraPivot.axisIndex p k bAxis).val)).1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.FeedRecipe.feedRecipe
      (true, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (second, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).1.1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (second, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.1.1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.PullRecipe.pullRecipe
      (second, tally (hammingReserve p k), tally m,
        tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).2.2.1.length
        ≤ 2 * hammingReserve p k + 2 * m
    ∧ (AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe.rightExponent
      (tally m, tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).length
        ≤ 2 * hammingReserve p k + 2 * m := by
  refine ⟨signPre_length_le_actual b a, signPost_length_le_actual b a,
    feedAxis_length_le_actual a bAxis, feedPair_length_le_actual a j, ?_, ?_, ?_,
    postRight_length_le_actual a j⟩
  · cases second
    · exact pullFirstPre_length_le_actual a j
    · exact pullSecondPre_length_le_actual a j
  · cases second
    · exact pullFirstPost_length_le_actual a j
    · exact pullSecondPost_length_le_actual a j
  · cases second
    · exact pullFirstStride_length_le_actual a j
    · exact pullSecondStride_length_le_actual a j

#print axioms signPre_length_le_actual
#print axioms signPost_length_le_actual
#print axioms feedAxis_length_le_actual
#print axioms feedPair_length_le_actual
#print axioms pullFirstPre_length_le_actual
#print axioms pullFirstPost_length_le_actual
#print axioms pullFirstStride_length_le_actual
#print axioms pullSecondPre_length_le_actual
#print axioms pullSecondPost_length_le_actual
#print axioms pullSecondStride_length_le_actual
#print axioms postRight_length_le_actual
#print axioms recipeSpan_bound

end
end AdaptiveTape.StrokeMinor.RecipeSpan40
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
