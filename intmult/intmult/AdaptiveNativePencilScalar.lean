/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree

namespace AdaptiveTape.NativePairLoop.Path

namespace Formula

/-- Value of one leaf entry under a query map `x : ℕ → K`: query `0` is the
constant (identity) term, as in the padding clause `[.coeff 0 1]`; every other
query `q` contributes `x q`. -/
def termVal {K : Type*} [CommRing K] (x : ℕ → K) (q : ℕ) : K :=
  if q = 0 then 1 else x q

/-- Evaluate a formula in a commutative ring under a query map `x : ℕ → K`.
Leaves sum their (constant or query) terms, products multiply, sums add. -/
def eval {K : Type*} [CommRing K] (x : ℕ → K) : Formula → K
  | .leaf cs => (cs.map fun p => (p.2 : K) * termVal x p.1).sum
  | .prod u v => eval x u * eval x v
  | .sum _ _ u v => eval x u + eval x v

/-- Distribute a known integer scalar `c` through a formula, pushing it to
one leaf of each positive-grade term: a product scales only its left factor
(recursively, ending in a single leaf), a sum scales both summands, and a
leaf multiplies every coefficient by `c` (list length unchanged). -/
def scale (c : ℤ) : Formula → Formula
  | .leaf cs => .leaf (cs.map fun p => (p.1, c * p.2))
  | .prod u v => .prod (scale c u) v
  | .sum id b u v => .sum id b (scale c u) (scale c v)

theorem grade_pos (f : Formula) : 0 < f.grade := by
  induction f with
  | leaf _ => simp [grade]
  | prod u v hu hv => simp [grade, hu]
  | sum _ _ u v hu hv => simp [grade, hu]

theorem stageLen_scale (c : ℤ) (f : Formula) : (scale c f).stageLen = f.stageLen := by
  induction f with
  | leaf _ => rfl
  | prod u v hu hv => simp [scale, stageLen, hu]
  | sum _ b u v hu hv => simp [scale, stageLen, hu, hv]

theorem treeSize_scale (c : ℤ) (f : Formula) : (scale c f).treeSize = f.treeSize := by
  induction f with
  | leaf cs => simp [scale, treeSize]
  | prod u v hu hv => simp [scale, treeSize, hu]
  | sum _ _ u v hu hv => simp [scale, treeSize, hu, hv]

theorem grade_scale (c : ℤ) (f : Formula) : (scale c f).grade = f.grade := by
  induction f with
  | leaf _ => rfl
  | prod u v hu hv => simp [scale, grade, hu]
  | sum _ _ u v hu hv => simp [scale, grade, hu, hv]

theorem valid_scale (c : ℤ) (f : Formula) : f.valid → (scale c f).valid := by
  induction f with
  | leaf _ => intro _; trivial
  | prod u v hu hv =>
    intro h
    simp only [scale, valid] at h ⊢
    exact ⟨hu h.1, h.2⟩
  | sum id b u v hu hv =>
    intro h
    simp only [valid] at h
    have h' : (scale c (.sum id b u v)).valid := by
      simp only [scale, valid, stageLen_scale]
      exact ⟨hu h.1, hv h.2.1, h.2.2⟩
    exact h'

theorem leaf_eval_scale {K : Type*} [CommRing K] (x : ℕ → K) (c : ℤ) :
    ∀ cs : List (ℕ × ℤ),
      ((cs.map fun p => (p.1, c * p.2)).map fun p => (p.2 : K) * termVal x p.1).sum
        = (c : K) * (cs.map fun p => (p.2 : K) * termVal x p.1).sum := by
  intro cs
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.cast_mul]
    ring

theorem eval_scale {K : Type*} [CommRing K] (x : ℕ → K) (c : ℤ) (f : Formula) :
    eval x (scale c f) = (c : K) * eval x f := by
  induction f with
  | leaf cs => exact leaf_eval_scale x c cs
  | prod u v hu hv =>
    simp only [scale, eval, hu]
    ring
  | sum _ _ u v hu hv =>
    simp only [scale, eval, hu, hv]
    ring

/-- Combined statement: scaling by a known integer preserves validity,
stage length and tree size of every formula (in particular each
positive-grade term, whose grade is also preserved and is positive), and
evaluates as the scaled expression in any commutative ring under any
query map `ℕ → K`. -/
theorem scale_preserves_and_eval {K : Type*} [CommRing K] (x : ℕ → K) (c : ℤ)
    (f : Formula) (hf : f.valid) :
    (scale c f).valid ∧ (scale c f).stageLen = f.stageLen ∧
      (scale c f).treeSize = f.treeSize ∧ (scale c f).grade = f.grade ∧
      0 < f.grade ∧ eval x (scale c f) = (c : K) * eval x f :=
  ⟨valid_scale c f hf, stageLen_scale c f, treeSize_scale c f, grade_scale c f,
    grade_pos f, eval_scale x c f⟩

end Formula

#print axioms Formula.eval_scale
#print axioms Formula.scale_preserves_and_eval
#print axioms Formula.valid_scale

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
