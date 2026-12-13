/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElemPredict

/-!
# Native gate query: the affine indicator query `(1 - X) / 2`

Chapters 03–04 (`03-native-predictor-repair.md` §2, `04-native-frame-rates.md`):
on a simultaneous eigenspace the shifted sign at query `i+1` is
`X_{i+1} = (-1)^{sign i}`, and the indicator entering the predictor is
`Y_i = (1 - X_{i+1}) / 2 ∈ {0, 1}`.  The existing `predictor_eval`
(`AdaptiveNativeElemPredict`) evaluates the predictor under the *integer*
indicator query `y` with `y (i+1) = (sign i).val`.  This file bridges the
two: under the affine query `j ↦ (1 - x j) / 2` in any field of
characteristic `≠ 2`, the predictor takes exactly the same integer value
`binaryPredictorValue …`.

The proof has two parts:

1. An evaluation-congruence lemma: `eval` of a formula only depends on the
   query values at *positive* indices occurring in its leaves (query `0` is
   the constant term), and every positive query occurring in
   `predictor β start g` is `i + 1` for some `i : Fin m`.  This is proved by
   tracking leaf indices through `indicator`/`elem`/`window`/`collect`/
   `scale`/`renumber`.
2. The pointwise identity `(1 - (-1)^{(sign i).val}) / 2 = ((sign i).val : K)`
   (case split on `(sign i).val ∈ {0, 1}`), applied to the integer query
   `indicatorInt sign`, which is `0` at `0`, `(sign i).val` at `i + 1`, and
   `0` at every other index.

As a corollary we also give the "exact on all `j`" variant: define the sign
function `x` itself from `sign` extended by `0` via `indicatorInt`; then the
affine query agrees with the integer query at *every* index, with no
hypothesis on `x`.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path.Formula OAI.LinearAlgebra.FiniteFourier


noncomputable section

variable {m : ℕ}

/-- The meaningful affine query: `j ↦ (1 - x j) / 2`.  At a shifted sign
`x (i+1) = (-1)^{sign i}` this is the indicator `1` iff `sign i = 1`. -/
def affineQuery {K : Type*} [Field K] (x : ℕ → K) : ℕ → K :=
  fun j => (1 - x j) / 2

theorem affineQuery_apply {K : Type*} [Field K] (x : ℕ → K) (j : ℕ) :
    affineQuery x j = (1 - x j) / 2 := rfl

/-- The integer indicator query attached to a sign tuple: `0` at `0`,
`(sign i).val` at `i.val + 1`, and `0` at every other index (so it is
defined on all of `ℕ`, extended by `0`). -/
def indicatorInt (sign : Fin m → ZMod 2) : ℕ → ℤ
  | 0 => 0
  | (i + 1) => if h : i < m then ((sign ⟨i, h⟩).val : ℤ) else 0

theorem indicatorInt_pos (sign : Fin m → ZMod 2) (i : Fin m) :
    indicatorInt sign (i.val + 1) = ((sign i).val : ℤ) := by
  simp only [indicatorInt, dif_pos i.isLt]

/-- Leaf query indices occurring in a formula (query `0` is the constant
term, but it is recorded too). -/
def queryIndices : AdaptiveTape.NativePairLoop.Path.Formula → List ℕ
  | .leaf cs => cs.map Prod.fst
  | .prod u v => queryIndices u ++ queryIndices v
  | .sum _ _ u v => queryIndices u ++ queryIndices v

/-- `eval` depends only on the query values at positive occurring indices:
changing the query map at `0`, or at indices not occurring in the formula,
does not change its value. -/
theorem eval_congr_queries {K : Type*} [CommRing K] {x y : ℕ → K} {f : AdaptiveTape.NativePairLoop.Path.Formula}
    (h : ∀ q ∈ queryIndices f, q ≠ 0 → x q = y q) :
    eval x f = eval y f := by
  induction f with
  | leaf cs =>
    have hlist : ∀ cs : List (ℕ × ℤ),
        (∀ p ∈ cs, p.1 ≠ 0 → x p.1 = y p.1) →
        (cs.map fun p => (p.2 : K) * termVal x p.1).sum =
          (cs.map fun p => (p.2 : K) * termVal y p.1).sum := by
      intro cs hp
      induction cs with
      | nil => simp
      | cons p cs ih =>
        have hp0 : p.1 ≠ 0 → x p.1 = y p.1 :=
          fun h0 => hp p (by simp) h0
        have hcs : ∀ q ∈ cs, q.1 ≠ 0 → x q.1 = y q.1 :=
          fun q hq h0 => hp q (List.mem_cons_of_mem p hq) h0
        simp only [List.map_cons, List.sum_cons, ih hcs]
        by_cases h0 : p.1 = 0
        · simp [termVal, h0]
        · simp [termVal, h0, hp0 h0]
    apply hlist
    intro p hp h0
    have hmem : p.1 ∈ queryIndices (.leaf cs) := by
      simp only [queryIndices, List.mem_map]
      exact ⟨p, hp, rfl⟩
    exact h p.1 hmem h0
  | prod u v hu hv =>
    have hmem : ∀ q ∈ queryIndices u ++ queryIndices v, q ≠ 0 → x q = y q := h
    simp only [eval]
    rw [hu (fun q hq h0 => hmem q (List.mem_append_left _ hq) h0),
      hv (fun q hq h0 => hmem q (List.mem_append_right _ hq) h0)]
  | sum id b u v hu hv =>
    have hmem : ∀ q ∈ queryIndices u ++ queryIndices v, q ≠ 0 → x q = y q := h
    simp only [eval]
    rw [hu (fun q hq h0 => hmem q (List.mem_append_left _ hq) h0),
      hv (fun q hq h0 => hmem q (List.mem_append_right _ hq) h0)]

theorem queryIndices_scale (c : ℤ) : ∀ f : AdaptiveTape.NativePairLoop.Path.Formula,
    queryIndices (scale c f) = queryIndices f := by
  intro f
  induction f with
  | leaf cs => simp [scale, queryIndices, List.map_map]
  | prod u v hu hv => simp [scale, queryIndices, hu, hv]
  | sum id b u v hu hv => simp [scale, queryIndices, hu, hv]

theorem queryIndices_renumber (k : ℕ) : ∀ f : AdaptiveTape.NativePairLoop.Path.Formula,
    queryIndices (renumber k f) = queryIndices f := by
  intro f
  induction f generalizing k with
  | leaf cs => rfl
  | prod u v hu hv => simp [renumber, queryIndices, hu, hv]
  | sum id b u v hu hv => simp [renumber, queryIndices, hu, hv]

theorem mem_queryIndices_collect {q : ℕ} :
    ∀ l : List AdaptiveTape.NativePairLoop.Path.Formula, q ∈ queryIndices (collect l) ↔
      ∃ f ∈ l, q ∈ queryIndices f := by
  intro l
  induction l with
  | nil => simp [collect, queryIndices]
  | cons f l ih =>
    have hstep : collect (f :: l) = join f (collect l) := rfl
    rw [hstep]
    simp only [join, queryIndices, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨g, hg, hq⟩)
      · exact ⟨f, Or.inl rfl, h⟩
      · exact ⟨g, Or.inr hg, hq⟩
    · rintro ⟨g, (rfl | hg), hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨g, hg, hq⟩

theorem mem_queryIndices_piece {q i j : ℕ} {u v : AdaptiveTape.NativePairLoop.Path.Formula}
    (h : q ∈ queryIndices (piece i j u v)) :
    q ∈ queryIndices u ∨ q ∈ queryIndices v := by
  unfold piece at h
  split_ifs at h with h0 h1
  · exact Or.inr h
  · exact Or.inl h
  · simp only [queryIndices, List.mem_append] at h
    exact h

/-- Every query index occurring in `elem n a i` is `0` or an index occurring
in one of the input formulas `a`. -/
theorem mem_queryIndices_elem {q : ℕ} :
    ∀ (n : ℕ) (a : List AdaptiveTape.NativePairLoop.Path.Formula) (i : ℕ), q ∈ queryIndices (elem n a i) →
      q = 0 ∨ ∃ f ∈ a, q ∈ queryIndices f := by
  intro n
  induction n with
  | zero =>
    intro a i hq
    by_cases hi0 : i = 0
    · subst hi0
      left
      simp only [elem, ite_true, queryIndices, List.map_cons, List.map_nil,
        List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hq
      exact hq
    · by_cases hi1 : i = 1
      · subst hi1
        cases a with
        | nil => simp [elem, hi0, queryIndices] at hq
        | cons f t =>
          right
          refine ⟨f, by simp, ?_⟩
          simpa [elem, hi0, queryIndices] using hq
      · simp [elem, hi0, hi1, queryIndices] at hq
  | succ n ih =>
    intro a i hq
    by_cases hi0 : i = 0
    · subst hi0
      left
      simp only [elem, ite_true, queryIndices, List.map_cons, List.map_nil,
        List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hq
      exact hq
    · have helem : elem (n + 1) a i =
          collect ((List.range (i + 1)).map fun j =>
            piece j (i - j) (elem n (a.take (a.length / 2)) j)
              (elem n (a.drop (a.length / 2)) (i - j))) := by
        simp only [elem, hi0, ite_false]
      rw [helem] at hq
      obtain ⟨gform, hgform, hqF⟩ := (mem_queryIndices_collect _).mp hq
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hgform
      rcases mem_queryIndices_piece hqF with hup | hvp
      · have hIHup := ih (a.take (a.length / 2)) j hup
        rcases hIHup with h0 | ⟨f, hf, hqf⟩
        · exact Or.inl h0
        · exact Or.inr ⟨f, List.mem_of_mem_take hf, hqf⟩
      · have hIHvp := ih (a.drop (a.length / 2)) (i - j) hvp
        rcases hIHvp with h0 | ⟨f, hf, hqf⟩
        · exact Or.inl h0
        · exact Or.inr ⟨f, List.mem_of_mem_drop hf, hqf⟩

/-- Every query index occurring in `window a n phase start g` is `0` or an
index occurring in one of the input formulas `a`. -/
theorem mem_queryIndices_window {q : ℕ} (a : List AdaptiveTape.NativePairLoop.Path.Formula) (n : ℕ)
    (phase : ZMod 2) (start : ℤ) (g : ℕ)
    (hq : q ∈ queryIndices (window a n phase start g)) :
    q = 0 ∨ ∃ f ∈ a, q ∈ queryIndices f := by
  unfold window at hq
  rw [queryIndices_scale] at hq
  obtain ⟨gform, hgform, hqF⟩ := (mem_queryIndices_collect _).mp hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hgform
  rw [queryIndices_scale] at hqF
  obtain ⟨G, hG, hqG⟩ := (mem_queryIndices_collect _).mp hqF
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
  rw [queryIndices_scale] at hqG
  exact mem_queryIndices_elem n a j hqG

theorem mem_queryIndices_indicator {q j : ℕ} {b : ZMod 2}
    (hq : q ∈ queryIndices (indicator j b)) : q = 0 ∨ q = j + 1 := by
  by_cases hb : b = 0 <;> simp [indicator, hb, queryIndices] at hq ⊢ <;> tauto

/-- Every positive query index occurring in `predictor β start g` is
`i.val + 1` for some `i : Fin m`. -/
theorem mem_queryIndices_predictor {q : ℕ} {β : Fin m → ZMod 2} {start : ℤ}
    {g : ℕ} (hq : q ∈ queryIndices (predictor β start g)) :
    q = 0 ∨ ∃ i : Fin m, q = i.val + 1 := by
  unfold predictor at hq
  rw [queryIndices_renumber] at hq
  rcases mem_queryIndices_window _ _ _ _ _ hq with h0 | ⟨f, hf, hqf⟩
  · exact Or.inl h0
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    rcases mem_queryIndices_indicator hqf with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ⟨i, h1⟩

/-- The affine indicator value at a shifted sign: `(1 - (-1)^{s.val}) / 2`
is `0` if `s = 0` and `1` if `s = 1`, i.e. it equals `(s.val : K)`. -/
theorem affine_sign_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : ZMod 2) :
    (1 - (-1 : K) ^ s.val) / 2 = (s.val : K) := by
  have hlt : s.val < 2 := s.val_lt
  have hcases : s.val = 0 ∨ s.val = 1 := by omega
  rcases hcases with h | h
  · rw [h]; simp
  · rw [h]
    simp only [pow_one, Nat.cast_one]
    have htwo : (1 : K) - (-1) = 2 := by ring
    rw [htwo]
    exact div_self h2

/-- At query `i + 1`, the affine query applied to shifted signs is the
indicator `(sign i).val`. -/
theorem affineQuery_indicator {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (sign : Fin m → ZMod 2) (x : ℕ → K)
    (hx : ∀ i : Fin m, x (i.val + 1) = (-1 : K) ^ (sign i).val) (i : Fin m) :
    affineQuery x (i.val + 1) = ((sign i).val : K) := by
  rw [affineQuery_apply, hx i]
  exact affine_sign_eq h2 (sign i)

/-- Main gate-query theorem: the predictor evaluated under the affine query
`j ↦ (1 - x j) / 2` at shifted signs equals the integer
`binaryPredictorValue`.  Proved by evaluation congruence on positive
queries (`eval_congr_queries` + `mem_queryIndices_predictor`) reducing to
`predictor_eval` at the integral indicator query `indicatorInt sign`. -/
theorem predictor_eval_affine {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (sign β : Fin m → ZMod 2) (x : ℕ → K)
    (hx : ∀ i : Fin m, x (i.val + 1) = (-1 : K) ^ (sign i).val)
    (start : ℤ) (g : ℕ) :
    eval (affineQuery x) (predictor β start g) =
      (binaryPredictorValue ((start : ZMod 2) - ∑ j, β j)
        (shiftedCount sign β) start g : K) := by
  have hcongr : eval (affineQuery x) (predictor β start g) =
      eval (fun j => ((indicatorInt sign j : ℤ) : K)) (predictor β start g) := by
    apply eval_congr_queries
    intro q hq hq0
    rcases mem_queryIndices_predictor hq with h0 | ⟨i, rfl⟩
    · exact absurd h0 hq0
    · rw [affineQuery_indicator h2 sign x hx i, indicatorInt_pos]
      simp
  rw [hcongr]
  exact predictor_eval sign β (indicatorInt sign)
    (fun i => indicatorInt_pos sign i) start g

/-- The sign function in `K` built from `sign` extended by `0` (via
`indicatorInt`): `x j = 1 - 2 * (indicatorInt sign j : K)`, which is
`(-1)^{sign i}` at `j = i + 1`. -/
def signField {K : Type*} [Field K] (sign : Fin m → ZMod 2) : ℕ → K :=
  fun j => 1 - 2 * ((indicatorInt sign j : ℤ) : K)

theorem signField_pos {K : Type*} [Field K] (sign : Fin m → ZMod 2) (i : Fin m) :
    signField sign (i.val + 1) = (-1 : K) ^ (sign i).val := by
  have hlt : (sign i).val < 2 := (sign i).val_lt
  have hcases : (sign i).val = 0 ∨ (sign i).val = 1 := by omega
  unfold signField
  rw [indicatorInt_pos]
  rcases hcases with h | h <;> rw [h] <;> simp <;> ring

/-- Exact-on-all-`j` variant: with `x = signField sign` the affine query
agrees with the integral indicator query at *every* index, so no
congruence/extensionality step is needed at all. -/
theorem affineQuery_signField_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (sign : Fin m → ZMod 2) (j : ℕ) :
    affineQuery (signField sign) j = ((indicatorInt sign j : ℤ) : K) := by
  unfold affineQuery signField
  set y : K := ((indicatorInt sign j : ℤ) : K) with hy
  have h : (1 : K) - (1 - 2 * y) = 2 * y := by ring
  rw [h]
  exact mul_div_cancel_left₀ y h2

/-- Corollary with no hypothesis on `x`: for the canonical sign function
`signField sign`, the affine-query predictor value is
`binaryPredictorValue`. -/
theorem predictor_eval_affine_signField {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (sign β : Fin m → ZMod 2) (start : ℤ) (g : ℕ) :
    eval (affineQuery (signField sign)) (predictor β start g) =
      (binaryPredictorValue ((start : ZMod 2) - ∑ j, β j)
        (shiftedCount sign β) start g : K) :=
  predictor_eval_affine h2 sign β (signField sign)
    (fun i => signField_pos sign i) start g

#print axioms affineQuery_signField_eq
#print axioms predictor_eval_affine
#print axioms predictor_eval_affine_signField
#print axioms affineQuery_indicator

end

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
