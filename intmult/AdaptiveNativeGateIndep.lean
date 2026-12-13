/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary
import AdaptiveNativeLargeRadix
import AdaptiveNativeElemPredict

/-!
# Independence of `largeRadixProd` for the predictor from `β` and `start`

The minted shape needs to be chosen once, before the sign vector `β` and the
window start are supplied.  This file proves that the large-radix product

`largeRadixProd phase (predictor β start g)`

does not depend on `β` or on `start` (for fixed `m`, `g` and `phase`).

The route follows the task specification.  Introduce the relation
`SameShape` on formulas: the same tree constructor at every node, the same
radix `b` at every sum node, but arbitrary leaf coefficients and arbitrary
sum-node ids.  `largeRadixProd` only reads sum-node radices, so it is
constant on `SameShape` classes.  The relation is preserved by `renumber`
(sum ids are irrelevant), by `scale` (leaf coefficients are irrelevant),
by `collect`/`join` when the inputs are pairwise shape-related, by `elem`
(the balanced coefficient extraction of `AdaptiveNativeElementary`, whose
only coefficient-sensitive parts are leaves and whose split points depend
only on list lengths), and finally by `window` and `predictor`:
`indicators β` and `indicators β'` are pairwise leaves, the window scales
are coefficient changes, and the final `renumber 0` changes only ids.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path

/-- Same tree shape, ignoring leaf coefficients and sum-node ids, but
keeping every sum radix. -/
inductive SameShape : Formula → Formula → Prop
  | leaf (cs cs' : List (ℕ × ℤ)) : SameShape (.leaf cs) (.leaf cs')
  | prod {u v u' v' : Formula} :
      SameShape u u' → SameShape v v' → SameShape (.prod u v) (.prod u' v')
  | sum {b : ℕ} {u v u' v' : Formula} (id id' : ℕ) :
      SameShape u u' → SameShape v v' →
      SameShape (.sum id b u v) (.sum id' b u' v')

theorem sameShape_refl (f : Formula) : SameShape f f := by
  induction f with
  | leaf cs => exact .leaf cs cs
  | prod u v hu hv => exact .prod hu hv
  | sum id b u v hu hv => exact .sum id id hu hv

theorem sameShape_symm {f f' : Formula} (h : SameShape f f') : SameShape f' f := by
  induction h with
  | leaf cs cs' => exact .leaf cs' cs
  | prod _ _ hu hv => exact .prod hu hv
  | sum id id' _ _ hu hv => exact .sum id' id hu hv

theorem sameShape_stageLen_eq {f f' : Formula} (h : SameShape f f') :
    f.stageLen = f'.stageLen := by
  induction h with
  | leaf cs cs' => rfl
  | prod _ _ hu hv => simp [Formula.stageLen, hu, hv]
  | sum id id' _ _ _ _ => rfl

/-- `largeRadixProd` reads only the tree shape and the sum radices. -/
theorem largeRadixProd_eq_of_sameShape {phaseRadix : ℕ → ℕ} {f f' : Formula}
    (h : SameShape f f') :
    largeRadixProd phaseRadix f = largeRadixProd phaseRadix f' := by
  induction h with
  | leaf cs cs' => rfl
  | prod _ _ hu hv => simp [largeRadixProd, hu, hv]
  | sum id id' _ _ hu hv => simp [largeRadixProd, hu, hv]

/-- Renumbering changes only sum ids, hence preserves shape. -/
theorem sameShape_renumber_renumber (k k' : ℕ) (f f' : Formula)
    (h : SameShape f f') :
    SameShape (Formula.renumber k f) (Formula.renumber k' f') := by
  induction h generalizing k k' with
  | leaf cs cs' => exact .leaf cs cs'
  | prod _ _ hu hv =>
    simp only [Formula.renumber]
    exact .prod (hu k k') (hv (k + _) (k' + _))
  | sum id id' _ _ hu hv =>
    simp only [Formula.renumber]
    exact .sum k k' (hu (k + 1) (k' + 1)) (hv _ _)

/-- Scaling changes only leaf coefficients, hence preserves shape. -/
theorem sameShape_scale_self (c : ℤ) {f f' : Formula}
    (h : SameShape f f') :
    SameShape (Formula.scale c f) f' := by
  induction f generalizing f' with
  | leaf cs =>
    cases h
    exact .leaf _ _
  | prod u v ihu ihv =>
    cases h with
    | @prod u2 v2 u3 v3 hu hv =>
      simp only [Formula.scale]
      exact .prod (ihu hu) hv
  | sum id b u v ihu ihv =>
    cases h with
    | @sum b2 u2 v2 u3 v3 id1 id2 hu hv =>
      simp only [Formula.scale]
      exact .sum id id2 (ihu hu) (ihv hv)

theorem sameShape_scale_scale (c c' : ℤ) {f f' : Formula}
    (h : SameShape f f') :
    SameShape (Formula.scale c f) (Formula.scale c' f') :=
  sameShape_scale_self c (sameShape_symm (sameShape_scale_self c' (sameShape_symm h)))

theorem forall₂_map_of {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → γ} {g : β → δ}
    (hf : ∀ a b, R a b → S (f a) (g b)) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hf _ _ hab) ih

theorem forall₂_map_same {α : Type*} {R : Formula → Formula → Prop}
    {F G : α → Formula} {l : List α}
    (h : ∀ a ∈ l, R (F a) (G a)) :
    List.Forall₂ R (l.map F) (l.map G) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- `join` preserves pairwise shape; its radix is determined by the
stage lengths of the two sides. -/
theorem sameShape_join_join {u v u' v' : Formula}
    (hu : SameShape u u') (hv : SameShape v v') :
    SameShape (Formula.join u v) (Formula.join u' v') := by
  unfold Formula.join
  rw [sameShape_stageLen_eq hu, sameShape_stageLen_eq hv]
  exact .sum 0 0 hu hv

/-- `collect` preserves pairwise shape. -/
theorem sameShape_collect_collect {l l' : List Formula}
    (h : List.Forall₂ SameShape l l') :
    SameShape (Formula.collect l) (Formula.collect l') := by
  induction h with
  | nil => exact .leaf [] []
  | cons hab _ ih =>
    exact sameShape_join_join hab ih

theorem sameShape_piece_piece {i j : ℕ} {u v u' v' : Formula}
    (hu : SameShape u u') (hv : SameShape v v') :
    SameShape (Formula.piece i j u v) (Formula.piece i j u' v') := by
  unfold Formula.piece
  by_cases hi : i = 0
  · simp [hi]; exact hv
  · by_cases hj : j = 0
    · simp [hi, hj]; exact hu
    · simp [hi, hj]; exact .prod hu hv

theorem sameShape_headD_headD {a a' : List Formula}
    (h : List.Forall₂ SameShape a a') :
    SameShape (a.head?.getD (.leaf [])) (a'.head?.getD (.leaf [])) := by
  cases a with
  | nil =>
    cases h with
    | nil => exact .leaf [] []
  | cons b a =>
    cases h with
    | cons hab _ => exact hab

/-- The balanced elementary-symmetric extraction `elem` has shape
independent of the entries of `a`, as long as `a` and `a'` are pairwise
shape-related (in particular they have the same length, so the balanced
split points agree). -/
theorem sameShape_elem_elem (n : ℕ) {a a' : List Formula}
    (h : List.Forall₂ SameShape a a') (i : ℕ) :
    SameShape (Formula.elem n a i) (Formula.elem n a' i) := by
  induction n generalizing i a a' with
  | zero =>
    unfold Formula.elem
    by_cases hi0 : i = 0
    · simp [hi0]; exact .leaf _ _
    · by_cases hi1 : i = 1
      · simp [hi1]; exact sameShape_headD_headD h
      · simp [hi0, hi1]; exact .leaf _ _
  | succ n ih =>
    unfold Formula.elem
    by_cases hi0 : i = 0
    · simp [hi0]; exact .leaf _ _
    · simp only [hi0, ↓reduceIte]
      have hlen : a.length = a'.length := h.length_eq
      have htake : List.Forall₂ SameShape (List.take (a.length / 2) a)
          (List.take (a'.length / 2) a') := by
        rw [← hlen]
        exact List.forall₂_take (a.length / 2) h
      have hdrop : List.Forall₂ SameShape (List.drop (a.length / 2) a)
          (List.drop (a'.length / 2) a') := by
        rw [← hlen]
        exact List.forall₂_drop (a.length / 2) h
      apply sameShape_collect_collect
      apply forall₂_map_same
      intro j _
      exact sameShape_piece_piece (ih htake j) (ih hdrop (i - j))

/-- The `window` formula has shape independent of the phase, of `start`,
and of the entries of `a` (pairwise), for fixed `n` and `g`. -/
theorem sameShape_window_window {n g : ℕ} {a a' : List Formula}
    (h : List.Forall₂ SameShape a a') (phase phase' : ZMod 2) (start start' : ℤ) :
    SameShape (Formula.window a n phase start g)
      (Formula.window a' n phase' start' g) := by
  unfold Formula.window
  apply sameShape_scale_scale
  apply sameShape_collect_collect
  apply forall₂_map_same
  intro i _
  apply sameShape_scale_scale
  apply sameShape_collect_collect
  apply forall₂_map_same
  intro j _
  apply sameShape_scale_scale
  exact sameShape_elem_elem n h j

/-- Every indicator is a leaf, whatever the sign bit is. -/
theorem sameShape_indicator_indicator (j : ℕ) (b b' : ZMod 2) :
    SameShape (Formula.indicator j b) (Formula.indicator j b') := by
  unfold Formula.indicator
  split <;> split <;> exact .leaf _ _

theorem sameShape_indicators_indicators {m : ℕ}
    (β β' : Fin m → ZMod 2) :
    List.Forall₂ SameShape (Formula.indicators β) (Formula.indicators β') := by
  unfold Formula.indicators
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  apply forall₂_map_same
  intro idx _
  exact sameShape_indicator_indicator idx.val (β idx) (β' idx)

/-- The predictor formula itself has shape independent of `β` and of
`start`. -/
theorem sameShape_predictor_predictor {m : ℕ}
    (β β' : Fin m → ZMod 2) (start start' : ℤ) (g : ℕ) :
    SameShape (Formula.predictor β start g) (Formula.predictor β' start' g) := by
  unfold Formula.predictor
  apply sameShape_renumber_renumber
  exact sameShape_window_window
    (sameShape_indicators_indicators β β') _ _ start start'

/-- Main independence theorem: for a fixed phase-radix function, the
large-radix product of the predictor formula does not depend on the sign
vector `β` or on the window start (same `m` and `g`). -/
theorem largeRadixProd_predictor_indep {m : ℕ} (phaseRadix : ℕ → ℕ)
    (β β' : Fin m → ZMod 2) (start start' : ℤ) (g : ℕ) :
    largeRadixProd phaseRadix (Formula.predictor β start g) =
      largeRadixProd phaseRadix (Formula.predictor β' start' g) :=
  largeRadixProd_eq_of_sameShape
    (sameShape_predictor_predictor β β' start start' g)

/-- Independence of `β` alone. -/
theorem largeRadixProd_predictor_beta_indep {m : ℕ} (phaseRadix : ℕ → ℕ)
    (β β' : Fin m → ZMod 2) (start : ℤ) (g : ℕ) :
    largeRadixProd phaseRadix (Formula.predictor β start g) =
      largeRadixProd phaseRadix (Formula.predictor β' start g) :=
  largeRadixProd_predictor_indep phaseRadix β β' start start g

/-- Independence of `start` alone. -/
theorem largeRadixProd_predictor_start_indep {m : ℕ} (phaseRadix : ℕ → ℕ)
    (β : Fin m → ZMod 2) (start start' : ℤ) (g : ℕ) :
    largeRadixProd phaseRadix (Formula.predictor β start g) =
      largeRadixProd phaseRadix (Formula.predictor β start' g) :=
  largeRadixProd_predictor_indep phaseRadix β β start start' g

#print axioms largeRadixProd_eq_of_sameShape
#print axioms sameShape_renumber_renumber
#print axioms sameShape_scale_scale
#print axioms sameShape_collect_collect
#print axioms sameShape_elem_elem
#print axioms sameShape_window_window
#print axioms sameShape_predictor_predictor
#print axioms largeRadixProd_predictor_indep
#print axioms largeRadixProd_predictor_beta_indep
#print axioms largeRadixProd_predictor_start_indep

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
