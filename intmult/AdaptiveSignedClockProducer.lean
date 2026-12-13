/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ClockAdvance
import Batching

namespace AdaptiveTape

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : ℕ}

/-- A weighted clock tick. Each incoming selector edge acts on its own source
row; the phase is attached to the unchanged left selector of the right edge. -/
def signedClockTick (q a c : R) (L V : ZMod b → Module.End R M) :
    Module.End R (ClockRows b M) :=
  a • leftAdvance L + c • rightAdvance q V

theorem signedClockTick_apply (q a c : R) (L V : ZMod b → Module.End R M)
    (x : ClockRows b M) (i j : ZMod b) :
    signedClockTick q a c L V x i j =
      a • L (i - 1) (x (i - 1) j) + (c * q ^ i.val) • V (j - 1) (x i (j - 1)) := by
  change a • L (i - 1) (x (i - 1) j) + c • (q ^ i.val • V (j - 1) (x i (j - 1))) = _
  rw [smul_smul]

/-- Generate the state at any clock depth, starting from independent input
rows rather than assuming a diagonal or already repaired bank. -/
def signedClockProduce (q a c : R) (L V : ZMod b → Module.End R M)
    (x : ClockRows b M) : ℕ → ClockRows b M
  | 0 => x
  | d + 1 => signedClockTick q a c L V (signedClockProduce q a c L V x d)

theorem signedClockProduce_eq_pow (q a c : R) (L V : ZMod b → Module.End R M)
    (x : ClockRows b M) (d : ℕ) :
    signedClockProduce q a c L V x d = (signedClockTick q a c L V ^ d) x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [signedClockProduce, ih, pow_succ', Module.End.mul_apply]

/-- The signed weights are raised to the entire clock grade, not applied
once after the unweighted cycle. This works for `c = -1` and for zero weights. -/
theorem signedClockTick_full_cycle {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    [NeZero (h * p ^ e)] [ExpChar (Module.End R (ClockRows (h * p ^ e) M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod (h * p ^ e) → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i)) :
    signedClockTick q a c L V ^ (h * p ^ e) =
      a ^ (h * p ^ e) • leftAdvance L ^ (h * p ^ e) +
      c ^ (h * p ^ e) • rightAdvance 1 V ^ (h * p ^ e) := by
  have cycle_root : q ^ (h * p ^ e) = 1 := by rw [pow_mul, root, one_pow]
  have phase : (c • rightAdvance q V) * (a • leftAdvance L) =
      q • ((a • leftAdvance L) * (c • rightAdvance q V)) := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      advances_phase q cycle_root L V hcomm, smul_smul]
    congr 1
    ring
  rw [signedClockTick, add_pow_of_phase_char e hp root primitive phase,
    smul_pow, smul_pow, rightAdvance_full_cycle q cycle_root]

/-- Exact signed row values handed to the next algebraic stage. Both child
cycles return to the original selectors, so no cross-row equality is needed. -/
theorem signedClockProduce_full_cycle {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    [NeZero (h * p ^ e)] [ExpChar (Module.End R (ClockRows (h * p ^ e) M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod (h * p ^ e) → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i))
    (x : ClockRows (h * p ^ e) M) (i j : ZMod (h * p ^ e)) :
    signedClockProduce q a c L V x (h * p ^ e) i j =
      a ^ (h * p ^ e) • cyclicProduct L (h * p ^ e) i (x i j) +
      c ^ (h * p ^ e) • cyclicProduct V (h * p ^ e) j (x i j) := by
  rw [signedClockProduce_eq_pow, signedClockTick_full_cycle e q a c hp root primitive L V hcomm]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    leftAdvance_pow_apply, rightAdvance_one_pow_apply, ZMod.natCast_self, sub_zero]

/-- Two clock selectors are the row coordinate within a batch label, with
right selector varying fastest. A padded input row starts at zero; the
clock may move values into it, so output padding is not assumed to stay zero. -/
def fragmentClockRows (read : ℕ → M) (width labels suffix pre batch label offset : ℕ) :
    ClockRows b M :=
  fun i j =>
    let row := i.val * b + j.val
    if batch * (labels * (b * b)) + label * (b * b) + row < width then
      read (fragmentAddress width labels (b * b) suffix pre batch label row offset)
    else 0

/-- Production-layout seam: on every arbitrary flat record stream, a full
signed clock grade produces exactly the weighted child cycles of the
corresponding record, with no contribution from other source addresses. -/
theorem fragmentClockProduce_full_cycle {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    [NeZero (h * p ^ e)] [ExpChar (Module.End R (ClockRows (h * p ^ e) M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod (h * p ^ e) → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i))
    (read : ℕ → M) (width labels suffix pre batch label offset : ℕ)
    (i j : ZMod (h * p ^ e))
    (present : batch * (labels * ((h * p ^ e) * (h * p ^ e))) +
      label * ((h * p ^ e) * (h * p ^ e)) + (i.val * (h * p ^ e) + j.val) < width) :
    let address := fragmentAddress width labels ((h * p ^ e) * (h * p ^ e)) suffix
      pre batch label (i.val * (h * p ^ e) + j.val) offset
    signedClockProduce q a c L V (fragmentClockRows read width labels suffix pre batch label offset)
        (h * p ^ e) i j =
      a ^ (h * p ^ e) • cyclicProduct L (h * p ^ e) i (read address) +
      c ^ (h * p ^ e) • cyclicProduct V (h * p ^ e) j (read address) := by
  rw [signedClockProduce_full_cycle e q a c hp root primitive L V hcomm]
  simp only [fragmentClockRows, ite_eq_left present]

end

#print axioms fragmentClockProduce_full_cycle
#print axioms signedClockTick_apply
#print axioms signedClockProduce_eq_pow
#print axioms signedClockTick_full_cycle
#print axioms signedClockProduce_full_cycle

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
