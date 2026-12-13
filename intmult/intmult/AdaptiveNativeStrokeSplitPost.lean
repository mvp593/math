/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePostLeft
import AdaptiveNativeStrokePostRight

/-! Per-axis split of a targeted `Gate.post`.

For any linear `g : Pair (2^f) →ₗ[ZMod (2^f)] Reserve p k (2^f)`, any
`j : Fin m` and any axis `a`, the post gate whose hom is `g` projected
onto the single axis `a` has the same step as the composition (in either
order) of `StrokePostLeft.gatePostLeft j a cL` and
`StrokePostRight.gateRight j a cR`, where `cL = g (1,0) a` and
`cR = g (0,1) a` are the coefficients of `g` at the two unit vectors of
`Pair`.  The undo gates similarly split, and every gate here (and its
undo) is call-free, for use with a `Slice.free`-style hypothesis.
All of `p k f m`, `j`, `a` and `g` vary; nothing is hardcoded. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSplitPost
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokePostLeft
open AdaptiveTape.NativeSite.AstraMint.StrokePostRight
open AstraPivot
noncomputable section
variable {p k f m : ℕ}
variable (g : Pair (2 ^ f) →ₗ[ZMod (2 ^ f)] Reserve p k (2 ^ f))
variable (a : AstraPivot.Axis p k)

/-- Left coefficient of `g` at axis `a`: `g` at the first unit vector. -/
def coeffL : ZMod (2 ^ f) := g (1, 0) a

/-- Right coefficient of `g` at axis `a`: `g` at the second unit vector. -/
def coeffR : ZMod (2 ^ f) := g (0, 1) a

/-- Axis-`a` projection of `g`, as an additive hom `Pair →+ Reserve`:
`z ↦ (g z a) • spike a`. -/
def homAxis : Pair (2 ^ f) →+ Reserve p k (2 ^ f) where
  toFun z := (g z a) • spike a
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [map_add, Pi.add_apply, add_smul]

theorem homAxis_apply (z : Pair (2 ^ f)) :
    homAxis g a z = (g z a) • spike a := rfl

/-- Decomposition of `g z a` along the two unit vectors of `Pair`. -/
theorem coeff_decomp (z : Pair (2 ^ f)) :
    g z a = z.1 * coeffL g a + z.2 * coeffR g a := by
  have hz : z = z.1 • ((1, 0) : Pair (2 ^ f)) + z.2 • ((0, 1) : Pair (2 ^ f)) := by
    ext <;> simp
  rw [hz, map_add, map_smul, map_smul]
  simp [coeffL, coeffR, smul_eq_mul]

/-- The projected hom is the sum of the two scalar homs of PostLeft and
PostRight, with coefficients evaluated at the unit vectors. -/
theorem homAxis_eq (z : Pair (2 ^ f)) :
    homAxis g a z =
      scalarFirst a (coeffL g a) z + homRight a (coeffR g a) z := by
  rw [homAxis_apply, coeff_decomp, scalarFirst_apply, homRight_apply, add_smul]
  rw [mul_comm z.1 (coeffL g a), mul_comm z.2 (coeffR g a)]

/-- The per-axis targeted post gate for `g` at pair `j`, axis `a`. -/
def targetedGate (j : Fin m) : Gate p k (2 ^ f) m :=
  .post j (homAxis g a)

theorem targetedGate_free (j : Fin m) : (targetedGate g a j).calls = [] := rfl

theorem targetedGate_undo_free (j : Fin m) :
    (targetedGate g a j).undo.calls = [] := by
  rw [Gate.calls_undo, targetedGate_free]

/-- Trace of the targeted gate is empty (the `Slice.free` side condition). -/
theorem targetedGate_trace (j : Fin m) :
    Gate.trace [targetedGate g a j] = [] := rfl

theorem targetedGate_step (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).step x =
      (x.1, x.2.1, Function.update x.2.2 a (x.2.2 a + g (x.2.1 j) a)) := by
  simp only [targetedGate, Gate.step, homAxis_apply, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Pi.add_apply, spike, e]

/-- The targeted post step equals the composition, left then right, of
`gatePostLeft` and `gateRight` at the unit-vector coefficients.
(The gates preserve the source pair, so the order is immaterial.) -/
theorem targetedGate_step_eq_run (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).step x =
      Gate.run [gatePostLeft j a (coeffL g a), gateRight j a (coeffR g a)] x := by
  rw [targetedGate_step, Gate.run]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [gatePostLeft_step, gateRight_step]
  rw [coeff_decomp]
  simp only [Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Function.update, e, Pi.add_apply] <;> ring

/-- Same split in the opposite order: right then left. -/
theorem targetedGate_step_eq_run' (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).step x =
      Gate.run [gateRight j a (coeffR g a), gatePostLeft j a (coeffL g a)] x := by
  rw [targetedGate_step, Gate.run]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [gatePostLeft_step, gateRight_step]
  rw [coeff_decomp]
  simp only [Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Function.update, e, Pi.add_apply] <;> ring

/-- `undo` of a left post gate is the left post gate at the negated
coefficient. -/
theorem gatePostLeft_undo (j : Fin m) (c : ZMod (2 ^ f)) :
    (gatePostLeft j a c).undo = gatePostLeft j a (-c) := by
  show Gate.post j (-(scalarFirst a c)) = Gate.post j (scalarFirst a (-c))
  congr 1
  ext z
  simp [scalarFirst_apply, neg_mul, neg_smul]

/-- `undo` of a right post gate is the right post gate at the negated
coefficient. -/
theorem gateRight_undo (j : Fin m) (c : ZMod (2 ^ f)) :
    (gateRight j a c).undo = gateRight j a (-c) := by
  show Gate.post j (-(homRight a c)) = Gate.post j (homRight a (-c))
  congr 1
  ext z
  simp [homRight_apply, neg_mul, neg_smul]

/-- Undo of the targeted post gate, as a gate, is the targeted post gate
for the negated projected hom. -/
theorem targetedGate_undo (j : Fin m) :
    (targetedGate g a j).undo = Gate.post j (-(homAxis g a)) := rfl

theorem targetedGate_undo_step (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).undo.step x =
      (x.1, x.2.1, Function.update x.2.2 a (x.2.2 a - g (x.2.1 j) a)) := by
  simp only [targetedGate_undo, Gate.step, AddMonoidHom.neg_apply, homAxis_apply,
    Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Pi.add_apply, Pi.neg_apply, spike, e] <;> ring

/-- Equality for undo: the undo step of the targeted post gate equals
the composition of the undos of its left and right scalar splits
(equivalently, the negated-coefficient left and right gates).  This is
the form usable where a `Slice.free`-style hypothesis needs the undo
gate to be call-free with the split step. -/
theorem targetedGate_undo_step_eq_run (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).undo.step x =
      Gate.run [(gatePostLeft j a (coeffL g a)).undo,
        (gateRight j a (coeffR g a)).undo] x := by
  rw [gatePostLeft_undo, gateRight_undo, targetedGate_undo_step, Gate.run]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [gatePostLeft_step, gateRight_step]
  have hneg : g (x.2.1 j) a =
      (x.2.1 j).1 * coeffL g a + (x.2.1 j).2 * coeffR g a := coeff_decomp g a (x.2.1 j)
  rw [hneg]
  simp only [Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Function.update, e, Pi.add_apply] <;> ring

/-- The undo gates of the split are call-free. -/
theorem split_undo_free (j : Fin m) :
    (gatePostLeft j a (coeffL g a)).undo.calls = [] ∧
      (gateRight j a (coeffR g a)).undo.calls = [] := by
  rw [gatePostLeft_undo, gateRight_undo]
  exact ⟨rfl, rfl⟩

/-- Undo inverts the targeted post step, via the split (either order). -/
theorem targetedGate_undo_run_left (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (targetedGate g a j).undo.step ((targetedGate g a j).step x) = x :=
  Gate.step_undo _ _

#print axioms coeff_decomp
#print axioms homAxis_eq
#print axioms targetedGate_step_eq_run
#print axioms targetedGate_step_eq_run'
#print axioms targetedGate_undo_step_eq_run
#print axioms targetedGate_free
#print axioms targetedGate_undo_free
end
end AdaptiveTape.NativeSite.AstraMint.StrokeSplitPost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
