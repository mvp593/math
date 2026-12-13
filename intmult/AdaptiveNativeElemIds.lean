/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula

open OAI.LinearAlgebra.FiniteFourier

/-!
Renumbering invariance of evaluation, specialised to `window`.

The generic `treeSize`, `grade`, `stageLen` and `valid` invariance of
`renumber` already exist in `AdaptiveNativePencilLayout` (imported
transitively through `AdaptiveNativeElementary`):
`treeSize_renumber`, `grade_renumber`, `stageLen_renumber`, `valid_renumber`.
They are reused, not duplicated.  What is new here is `eval_renumber`
(evaluation ignores sum-node ids) and its specialisation, together with
the other invariants, to the `window` formula of `AdaptiveNativeElementary`.
-/

/-- Evaluation in any commutative ring is unchanged by renumbering sum-node
ids: `eval` never inspects an id. -/
theorem eval_renumber {K : Type*} [CommRing K] (x : ℕ → K) (k : ℕ) (f : Formula) :
    eval x (renumber k f) = eval x f := by
  induction f generalizing k with
  | leaf cs => rfl
  | prod u v hu hv => simp [renumber, eval, hu, hv]
  | sum id b u v hu hv => simp [renumber, eval, hu, hv]

/-- Specialisation to the predictor `window` formula: renumbering does not
change its value under any query map in any commutative ring. -/
theorem eval_window_renumber {K : Type*} [CommRing K] (x : ℕ → K) (k : ℕ)
    (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g : ℕ) :
    eval x (renumber k (window a n phase start g)) =
      eval x (window a n phase start g) :=
  eval_renumber x k _

/-- Tree size of the renumbered window (reuses `treeSize_renumber`). -/
theorem treeSize_window_renumber (k : ℕ) (a : List Formula) (n : ℕ)
    (phase : ZMod 2) (start : ℤ) (g : ℕ) :
    (renumber k (window a n phase start g)).treeSize =
      (window a n phase start g).treeSize :=
  treeSize_renumber k _

/-- Grade of the renumbered window (reuses `grade_renumber`). -/
theorem grade_window_renumber (k : ℕ) (a : List Formula) (n : ℕ)
    (phase : ZMod 2) (start : ℤ) (g : ℕ) :
    (renumber k (window a n phase start g)).grade =
      (window a n phase start g).grade :=
  grade_renumber k _

/-- Stage length of the renumbered window (reuses `stageLen_renumber`). -/
theorem stageLen_window_renumber (k : ℕ) (a : List Formula) (n : ℕ)
    (phase : ZMod 2) (start : ℤ) (g : ℕ) :
    (renumber k (window a n phase start g)).stageLen =
      (window a n phase start g).stageLen :=
  stageLen_renumber k _

/-- Validity of the renumbered window (reuses `valid_renumber`). -/
theorem valid_window_renumber (k : ℕ) (a : List Formula) (n : ℕ)
    (phase : ZMod 2) (start : ℤ) (g : ℕ) :
    (window a n phase start g).valid →
      (renumber k (window a n phase start g)).valid :=
  valid_renumber k _

/-- Combined renumbering invariance for the window formula. -/
theorem window_renumber_preserves {K : Type*} [CommRing K] (x : ℕ → K) (k : ℕ)
    (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g : ℕ)
    (hvalid : (window a n phase start g).valid) :
    eval x (renumber k (window a n phase start g)) =
        eval x (window a n phase start g) ∧
      (renumber k (window a n phase start g)).treeSize =
        (window a n phase start g).treeSize ∧
      (renumber k (window a n phase start g)).grade =
        (window a n phase start g).grade ∧
      (renumber k (window a n phase start g)).stageLen =
        (window a n phase start g).stageLen ∧
      (renumber k (window a n phase start g)).valid :=
  ⟨eval_window_renumber x k a n phase start g,
    treeSize_window_renumber k a n phase start g,
    grade_window_renumber k a n phase start g,
    stageLen_window_renumber k a n phase start g,
    valid_window_renumber k a n phase start g hvalid⟩

#print axioms eval_renumber
#print axioms eval_window_renumber
#print axioms treeSize_window_renumber
#print axioms grade_window_renumber
#print axioms stageLen_window_renumber
#print axioms valid_window_renumber
#print axioms window_renumber_preserves

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
