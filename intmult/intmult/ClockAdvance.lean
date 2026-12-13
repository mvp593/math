/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ClockBinomial
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.ZMod.Basic

/-! The two sum-clock advances as operators on the row layout. -/

namespace AdaptiveTape

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : ℕ}

abbrev ClockRows (b : ℕ) (M : Type*) := ZMod b → ZMod b → M

def leftAdvance (stages : ZMod b → Module.End R M) :
    Module.End R (ClockRows b M) where
  toFun x i j := stages (i - 1) (x (i - 1) j)
  map_add' x y := by
    funext i j
    exact map_add _ _ _
  map_smul' a x := by
    funext i j
    exact map_smul _ _ _

def rightAdvance (q : R) (stages : ZMod b → Module.End R M) :
    Module.End R (ClockRows b M) where
  toFun x i j := q ^ i.val • stages (j - 1) (x i (j - 1))
  map_add' x y := by
    funext i j
    change q ^ i.val • stages (j - 1) (x i (j - 1) + y i (j - 1)) = _
    rw [map_add, smul_add]
    rfl
  map_smul' a x := by
    funext i j
    change q ^ i.val • stages (j - 1) (a • x i (j - 1)) = _
    rw [map_smul, smul_comm (q ^ i.val) a]
    rfl

/-- The chronological product of `d` stages ending at selector `i`. -/
def cyclicProduct (stages : ZMod b → Module.End R M) : ℕ → ZMod b → Module.End R M
  | 0, _ => 1
  | d + 1, i => stages (i - 1) * cyclicProduct stages d (i - 1)

theorem leftAdvance_pow_apply (L : ZMod b → Module.End R M) (d : ℕ)
    (x : ClockRows b M) (i j : ZMod b) :
    (leftAdvance L ^ d) x i j = cyclicProduct L d i (x (i - d) j) := by
  induction d generalizing i with
  | zero => simp [cyclicProduct, Module.End.one_apply]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    change L (i - 1) ((leftAdvance L ^ d) x (i - 1) j) = _
    rw [ih, cyclicProduct, Module.End.mul_apply, Nat.cast_succ, sub_sub, add_comm 1 (d : ZMod b)]

theorem rightAdvance_one_pow_apply (V : ZMod b → Module.End R M) (d : ℕ)
    (x : ClockRows b M) (i j : ZMod b) :
    (rightAdvance 1 V ^ d) x i j = cyclicProduct V d j (x i (j - d)) := by
  induction d generalizing j with
  | zero => simp [cyclicProduct, Module.End.one_apply]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (1 : R) ^ i.val • V (j - 1) ((rightAdvance 1 V ^ d) x i (j - 1)) = _
    rw [one_pow, one_smul, ih, cyclicProduct, Module.End.mul_apply, Nat.cast_succ,
      sub_sub, add_comm 1 (d : ZMod b)]

/-- The row operators obey the phase commutation rule even across the
boundary of the left selector. The child stages commute across their
independent row registers. -/
theorem advances_phase [NeZero b] (q : R) (root : q ^ b = 1)
    (L V : ZMod b → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i)) :
    rightAdvance q V * leftAdvance L = q • (leftAdvance L * rightAdvance q V) := by
  apply LinearMap.ext
  intro x
  funext i j
  change q ^ i.val • V (j - 1) (L (i - 1) (x (i - 1) (j - 1))) =
    q • L (i - 1) (q ^ (i - 1).val • V (j - 1) (x (i - 1) (j - 1)))
  have hmix := LinearMap.congr_fun (hcomm (i - 1) (j - 1)).eq (x (i - 1) (j - 1))
  rw [Module.End.mul_apply, Module.End.mul_apply] at hmix
  have hcycle : q ^ i.val = q ^ (i - 1).val * q := by
    have hindex : i.val = ((i - 1).val + 1) % b := by
      conv_lhs => rw [← sub_add_cancel i (1 : ZMod b), ZMod.val_add, ZMod.val_one_eq_one_mod,
        Nat.add_mod_mod]
    rw [hindex, cyclicPhase_succ (ZMod.val_lt _) root]
  rw [hmix, map_smul, smul_smul, hcycle, mul_comm q]

/-- Only the phase of the unchanged left selector is accumulated during
iterations of the right advance. -/
theorem rightAdvance_pow_apply (q : R) (V : ZMod b → Module.End R M) (d : ℕ)
    (x : ClockRows b M) (i j : ZMod b) :
    (rightAdvance q V ^ d) x i j =
      (q ^ i.val) ^ d • (rightAdvance 1 V ^ d) x i j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' (rightAdvance q V), pow_succ' (rightAdvance 1 V)]
    change q ^ i.val • V (j - 1) ((rightAdvance q V ^ d) x i (j - 1)) =
      (q ^ i.val) ^ (d + 1) • (1 : R) ^ i.val •
        V (j - 1) ((rightAdvance 1 V ^ d) x i (j - 1))
    rw [ih, map_smul, smul_smul, ← pow_succ', one_pow, one_smul]

theorem rightAdvance_full_cycle (q : R) (root : q ^ b = 1)
    (V : ZMod b → Module.End R M) :
    rightAdvance q V ^ b = rightAdvance 1 V ^ b := by
  apply LinearMap.ext
  intro x
  funext i j
  rw [rightAdvance_pow_apply, ← pow_mul, mul_comm i.val b, pow_mul, root, one_pow, one_smul]

/-- A full sum-clock cycle is the sum of the two unphased child cycles. -/
theorem sumAdvance_full_cycle {h p : ℕ} (e : ℕ) (q : R) (hp : 0 < h)
    [NeZero (h * p ^ e)] [ExpChar (Module.End R (ClockRows (h * p ^ e) M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod (h * p ^ e) → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i)) :
    (leftAdvance L + rightAdvance q V) ^ (h * p ^ e) =
      leftAdvance L ^ (h * p ^ e) + rightAdvance 1 V ^ (h * p ^ e) := by
  have cycle_root : q ^ (h * p ^ e) = 1 := by rw [pow_mul, root, one_pow]
  rw [add_pow_of_phase_char e hp root primitive (advances_phase q cycle_root L V hcomm),
    rightAdvance_full_cycle q cycle_root]

/-- If both padded child clocks act by scalars from every cyclic start,
the sum clock acts by the sum of those scalars from every row. -/
theorem sumAdvance_of_scalar_cycles {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    [NeZero (h * p ^ e)] [ExpChar (Module.End R (ClockRows (h * p ^ e) M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod (h * p ^ e) → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i))
    (left : ∀ i, cyclicProduct L (h * p ^ e) i = a • 1)
    (right : ∀ j, cyclicProduct V (h * p ^ e) j = c • 1) :
    (leftAdvance L + rightAdvance q V) ^ (h * p ^ e) = (a + c) • 1 := by
  rw [sumAdvance_full_cycle e q hp root primitive L V hcomm, add_smul]
  apply congrArg₂ (· + ·)
  · apply LinearMap.ext
    intro x
    funext i j
    simp only [leftAdvance_pow_apply, left, ZMod.natCast_self, sub_zero, LinearMap.smul_apply,
      Module.End.one_apply, Pi.smul_apply]
  · apply LinearMap.ext
    intro x
    funext i j
    simp only [rightAdvance_one_pow_apply, right, ZMod.natCast_self, sub_zero, LinearMap.smul_apply,
      Module.End.one_apply, Pi.smul_apply]

end

end AdaptiveTape

#print axioms AdaptiveTape.sumAdvance_of_scalar_cycles
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
