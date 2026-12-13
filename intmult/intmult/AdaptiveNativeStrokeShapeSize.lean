/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShapeRead
import AdaptiveNativeStrokeRecipeSpan

/-! # Recipe-length bounds for `StrokeMinor.Shape.encode` (slim42, stride)

For an arbitrary `StrokeMicro.Scan p k f m` (all parameters varying; nothing
hardcoded), the three recipe exponents produced by `Shape.encode` (from
`AdaptiveNativeStrokeShapeRead`) each have tally length at most
`2 * hammingReserve p k + 2 * m`, by case analysis on the scan and the
canonical span bounds of `AdaptiveNativeStrokeRecipeSpan`
(`RecipeSpan40`).  From any pointwise bound of that shape we also get
`Dom R` of each exponent length from `Dom R` of the width function and of
the `m` function.  No packet/downstream imports. -/

namespace AdaptiveTape.StrokeMinor.ShapeSize42

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint.StrokeMicro
open AdaptiveTape.StrokeMinor
open AdaptiveTape.StrokeMinor.Shape
open AdaptiveTape.StrokeMinor.SignRecipe
open AdaptiveTape.StrokeMinor.FeedRecipe
open AdaptiveTape.StrokeMinor.PullRecipe
open AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ}

/-! ## Exact triples of `Shape.encode` on each scan form
Unfolding `encode`/`shape` by `show` + only named component projections;
`rawScan` reduces definitionally on each constructor so `rfl`-level
computation `tag`s select the right arm. -/

private theorem eval_sign (b : Bool) (a : Axis p k) :
    (encode (.sign b a : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.sign b a : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.sign b a : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.signPre_length_le_actual b a,
   RecipeSpan40.signPost_length_le_actual b a, Nat.zero_le _⟩

private theorem eval_feed_inl (ba a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.feed (.inl ba) a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.feed (.inl ba) a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.feed (.inl ba) a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.signPre_length_le_actual true a,
   RecipeSpan40.signPost_length_le_actual true a,
   RecipeSpan40.feedAxis_length_le_actual a ba⟩

private theorem eval_feed_inr (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.feed (.inr j) a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.feed (.inr j) a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.feed (.inr j) a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.signPre_length_le_actual true a,
   RecipeSpan40.signPost_length_le_actual true a,
   RecipeSpan40.feedPair_length_le_actual a j⟩

private theorem eval_pull_false (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.pull false j a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.pull false j a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.pull false j a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.pullFirstPre_length_le_actual a j,
   RecipeSpan40.pullFirstPost_length_le_actual a j,
   RecipeSpan40.pullFirstStride_length_le_actual a j⟩

private theorem eval_pull_true (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.pull true j a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.pull true j a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.pull true j a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.pullSecondPre_length_le_actual a j,
   RecipeSpan40.pullSecondPost_length_le_actual a j,
   RecipeSpan40.pullSecondStride_length_le_actual a j⟩

private theorem eval_post_false (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.post false j a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.post false j a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.post false j a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.signPre_length_le_actual true a,
   RecipeSpan40.signPost_length_le_actual true a,
   RecipeSpan40.feedPair_length_le_actual a j⟩

private theorem eval_post_true (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    (encode (.post true j a c : Scan p k f m)).2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.post true j a c : Scan p k f m)).2.2.2.1.1.length ≤
        2 * hammingReserve p k + 2 * m ∧
    (encode (.post true j a c : Scan p k f m)).2.2.2.2.1.length ≤
        2 * hammingReserve p k + 2 * m :=
  ⟨RecipeSpan40.signPre_length_le_actual true a,
   RecipeSpan40.signPost_length_le_actual true a,
   RecipeSpan40.postRight_length_le_actual a j⟩

/-! ## Length bound for every scan -/

/-- **All three `Shape.encode` recipe lengths are `≤ 2*width + 2*m`** for an
arbitrary `StrokeMicro.Scan p k f m`, where `width = hammingReserve p k`. -/
theorem encode_recipe_lengths_le (s : Scan p k f m) :
    (encode s).2.2.1.1.length ≤ 2 * hammingReserve p k + 2 * m ∧
    (encode s).2.2.2.1.1.length ≤ 2 * hammingReserve p k + 2 * m ∧
    (encode s).2.2.2.2.1.length ≤ 2 * hammingReserve p k + 2 * m := by
  cases s with
  | sign b a => exact eval_sign b a
  | feed src a c =>
    cases src with
    | inl ba => exact eval_feed_inl ba a c
    | inr j => exact eval_feed_inr j a c
  | pull b j a c =>
    cases b with
    | false => exact eval_pull_false j a c
    | true => exact eval_pull_true j a c
  | post b j a c =>
    cases b with
    | false => exact eval_post_false j a c
    | true => exact eval_post_true j a c

/-! ## `Dom R` consequences -/

/-- Generic: a function pointwise `≤ 2*W + 2*M` is `Dom R` whenever `W` and
`M` are `Dom R`. -/
theorem dom_of_width_m_bound {I : Type*} {R W M L : I → ℕ}
    (hW : Dom R W) (hM : Dom R M) (h : ∀ i, L i ≤ 2 * W i + 2 * M i) :
    Dom R L :=
  (((Dom.const R 2).mul hW).add ((Dom.const R 2).mul hM)).mono h

/-- **`Dom R` of each `Shape.encode` exponent length**, for arbitrary scans
indexed by `s`, from `Dom R` of the (constant) width and `m` functions. -/
theorem encode_recipe_lengths_dom {R : Scan p k f m → ℕ}
    (hW : Dom R (fun _ => hammingReserve p k)) (hM : Dom R (fun _ => m)) :
    Dom R (fun s => (encode s).2.2.1.1.length) ∧
    Dom R (fun s => (encode s).2.2.2.1.1.length) ∧
    Dom R (fun s => (encode s).2.2.2.2.1.length) :=
  ⟨dom_of_width_m_bound hW hM (fun s => (encode_recipe_lengths_le s).1),
   dom_of_width_m_bound hW hM (fun s => (encode_recipe_lengths_le s).2.1),
   dom_of_width_m_bound hW hM (fun s => (encode_recipe_lengths_le s).2.2)⟩

/-- Indexed-family form: for any index type, rank function `R`, and
width/`m` functions `W, M` that are `Dom R`, every exponent-length family
pointwise bounded as above is `Dom R`. -/
theorem dom_exponents_of_width_m {I : Type*} {R W M L₁ L₂ L₃ : I → ℕ}
    (hW : Dom R W) (hM : Dom R M)
    (h₁ : ∀ i, L₁ i ≤ 2 * W i + 2 * M i)
    (h₂ : ∀ i, L₂ i ≤ 2 * W i + 2 * M i)
    (h₃ : ∀ i, L₃ i ≤ 2 * W i + 2 * M i) :
    Dom R L₁ ∧ Dom R L₂ ∧ Dom R L₃ :=
  ⟨dom_of_width_m_bound hW hM h₁, dom_of_width_m_bound hW hM h₂,
   dom_of_width_m_bound hW hM h₃⟩

#print axioms eval_sign
#print axioms eval_feed_inl
#print axioms eval_feed_inr
#print axioms eval_pull_false
#print axioms eval_pull_true
#print axioms eval_post_false
#print axioms eval_post_true
#print axioms encode_recipe_lengths_le
#print axioms dom_of_width_m_bound
#print axioms encode_recipe_lengths_dom
#print axioms dom_exponents_of_width_m

end
end AdaptiveTape.StrokeMinor.ShapeSize42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
