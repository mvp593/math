/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPartialXorPlan
import OAI.Computability.NearSquareRoot.KernelPassFrequency

/-!
# The real spectral conversion behind one check role

`AdaptiveWalshRepairSampleRead.lean` hands the repair pencil a bank of live
sample fractions and selects the entries of the exceptional rows by
*position*: `walshRowSample` returns the fraction stored at the row word of
each exceptional row. A check of the repair pencil is not a stored record
though. In the normalized Walsh coordinates of `FULL-PROOF.md` Section 4 a
check at a fixed check role is the component of the scheduled record bank in
the normalized axis character of that role, so its value is an aggregate over
the whole address range of the bank:

`walshCheckSample X b row = ∑ x, ∏ t, ∏ c, pairEntry (row t c) (x t c) * X b x`.

This file formalizes that object and the pinned program that computes it. The
addressed row is the frequency address `row : Addr A h` of the check role (`A`
physical axes, two bits per axis, `h` paired address columns); `b` is the
numerical component (real or imaginary part) of one record.

Main results:

* `walshCheckSample_eq_prod` and `walshCheckSample_eq_signed` state the check
  value as the normalized signed sum of the actual records.
* `walshConversionPlan_applyAt` shows the pinned full conversion
  `KernelPass.Plan.convertBank` computes exactly this row out of the bank, with
  the pinned call count `n * A` (`walshConversionPlan_calls`).
* `walshCheckSample_zero_row` identifies the zero-frequency role with the mean
  of the bank, and `walshCheckSample_ne_record` shows that no positional read
  of the record at the addressed row gives the check value.
* `walshCheckSample_vandermonde` shows the conversion commutes with the
  Vandermonde accumulation that forms a check out of the shift slices.
* `walshCheckSample_adjoint` and `walshCheckSample_involutive` give the
  adjoint and the inverse of the same conversion, as used by the second
  (adjoint) pass of the layer.
* `walshPartialSlice` is the partial plan: only the active axes are converted
  and the residual coordinates index the slice, so a spectator coordinate
  (a clock or a shift coordinate) is left in place; `walshPartialSlice_calls`
  charges exactly one child per active axis.

Nothing here assumes the conversion result: every statement is an identity
about the pinned plan semantics and finite sums over the record bank.
-/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open KernelNormalization Matrix SynchronizedPair
open scoped BigOperators

variable {A h n : ℕ}

/-! ## The ±1 form of the pinned paired kernel

`KernelPass.pairEntry` is the normalized two-bit Walsh factor of the pinned
`KernelPass` plans: `1/2` on orthogonal two-bit letters and `-1/2` otherwise.
-/

/-- The sign carried by one pair of two-bit address letters. -/
def walshPairSign (u v : Fin 2 → ZMod 2) : ℚ :=
  if u 0 * v 0 + u 1 * v 1 = 0 then 1 else -1

theorem walshPairSign_comm (u v : Fin 2 → ZMod 2) :
    walshPairSign u v = walshPairSign v u := by
  unfold walshPairSign
  rw [mul_comm (v 0) (u 0), mul_comm (v 1) (u 1)]

/-- The pinned factor is one half times the sign. -/
theorem pairEntry_eq_half_mul (u v : Fin 2 → ZMod 2) :
    pairEntry u v = (1 / 2 : ℚ) * walshPairSign u v := by
  unfold pairEntry walshPairSign
  split_ifs <;> norm_num

/-- The pinned factor is symmetric in the two letters. -/
theorem pairEntry_comm (u v : Fin 2 → ZMod 2) : pairEntry u v = pairEntry v u := by
  unfold pairEntry
  rw [mul_comm (v 0) (u 0), mul_comm (v 1) (u 1)]

/-- The sign of a whole addressed pair of records. -/
def walshAddressSign (y x : Addr A h) : ℚ := ∏ t, ∏ c, walshPairSign (y t c) (x t c)

theorem walshAddressSign_comm (y x : Addr A h) :
    walshAddressSign y x = walshAddressSign x y := by
  unfold walshAddressSign
  exact Finset.prod_congr rfl fun t _ =>
    Finset.prod_congr rfl fun c _ => walshPairSign_comm _ _

/-- The pinned spectral matrix is the product of the paired factors. -/
theorem walshMatrix_eq_prod (y x : Addr A h) :
    walshMatrix A h y x = ∏ t, ∏ c, pairEntry (y t c) (x t c) := by
  simp [walshMatrix, columnWalsh, pairWalsh, SynchronizedPadding.tensorMatrix]

/-- A double product of the one-half normalization pulls out with total
exponent `A * h`. -/
theorem prod_pairEntry_eq (y x : Addr A h) :
    (∏ t, ∏ c, pairEntry (y t c) (x t c))
      = (1 / 2 : ℚ) ^ (A * h) * walshAddressSign y x := by
  have hinner (t : Fin h) : (∏ c, pairEntry (y t c) (x t c))
      = (1 / 2 : ℚ) ^ A * ∏ c, walshPairSign (y t c) (x t c) := by
    rw [Finset.prod_congr rfl fun c _ => pairEntry_eq_half_mul (y t c) (x t c),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_congr rfl fun t _ => hinner t, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, walshAddressSign]

/-! ## The check sample at an addressed row -/

/-- The check value the repair pencil needs at one addressed row of the live
record bank: the component in the normalized axis character of that role. -/
def walshCheckSample (X : Bank A h n) (b : Fin n) (row : Addr A h) : ℚ :=
  frequency X b row

theorem walshCheckSample_eq_frequency (X : Bank A h n) :
    walshCheckSample X = frequency X := rfl

theorem walshCheckSample_eq_sum (X : Bank A h n) (b : Fin n) (row : Addr A h) :
    walshCheckSample X b row = ∑ x, walshMatrix A h row x * X b x := by
  simp [walshCheckSample, frequency, Matrix.mulVec, dotProduct]

/-- The explicit aggregate over the whole record address range. -/
theorem walshCheckSample_eq_prod (X : Bank A h n) (b : Fin n) (row : Addr A h) :
    walshCheckSample X b row
      = ∑ x, (∏ t, ∏ c, pairEntry (row t c) (x t c)) * X b x := by
  rw [walshCheckSample_eq_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [walshMatrix_eq_prod]

/-- The same value as the normalized ±1 sum of the actual records. -/
theorem walshCheckSample_eq_signed (X : Bank A h n) (b : Fin n) (row : Addr A h) :
    walshCheckSample X b row
      = (1 / 2 : ℚ) ^ (A * h) * ∑ x, walshAddressSign row x * X b x := by
  rw [walshCheckSample_eq_prod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [prod_pairEntry_eq]; ring

/-- The zero-frequency role is the mean of the whole bank, so it is never a
read of one record. -/
theorem walshCheckSample_zero_row (X : Bank A h n) (b : Fin n) :
    walshCheckSample X b (0 : Addr A h)
      = (1 / 2 : ℚ) ^ (A * h) * ∑ x, X b x := by
  rw [walshCheckSample_eq_signed]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : walshAddressSign (0 : Addr A h) x = 1 := by
    simp [walshAddressSign, walshPairSign]
  rw [h1, one_mul]

/-! ## Linearity, so the conversion commutes with the check accumulation -/

theorem walshCheckSample_add (X Y : Bank A h n) (b : Fin n) (row : Addr A h) :
    walshCheckSample (fun b' x => X b' x + Y b' x) b row
      = walshCheckSample X b row + walshCheckSample Y b row := by
  simp only [walshCheckSample_eq_sum, mul_add, Finset.sum_add_distrib]

theorem walshCheckSample_smul (c : ℚ) (X : Bank A h n) (b : Fin n) (row : Addr A h) :
    walshCheckSample (fun b' x => c * X b' x) b row = c * walshCheckSample X b row := by
  simp only [walshCheckSample_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Adding shift slices with the Vandermonde weights and then converting is
the same as converting each slice and adding the weighted check values. -/
theorem walshCheckSample_vandermonde {ι : Type*} (s : Finset ι) (weight : ι → ℚ)
    (X : ι → Bank A h n) (b : Fin n) (row : Addr A h) :
    ∑ i ∈ s, weight i * walshCheckSample (X i) b row
      = walshCheckSample (fun b' x => ∑ i ∈ s, weight i * X i b' x) b row := by
  simp only [walshCheckSample_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-! ## The pinned plan computes the check value -/

/-- The pinned full conversion of a live bank, one independent row per
numerical component: one normalized child per axis and per component. -/
def walshConversionPlan (A n : ℕ) : Plan A n n := convertBank A n

/-- The conversion costs exactly one child call per axis and per component. -/
theorem walshConversionPlan_calls (A n : ℕ) : (walshConversionPlan A n).calls = n * A :=
  calls_convertBank A n

/-- The pinned plan's action on the live bank is the check-sample bank. -/
theorem walshConversionPlan_applyAt (X : Bank A h n) :
    (walshConversionPlan A n).applyAt h X = walshCheckSample X := by
  rw [walshConversionPlan, applyAt_convertBank, walshCheckSample_eq_frequency]

/-- Reading the component `b` at the addressed row of the check role. -/
theorem walshConversionPlan_row (X : Bank A h n) (b : Fin n) (row : Addr A h) :
    (walshConversionPlan A n).applyAt h X b row = walshCheckSample X b row := by
  rw [walshConversionPlan_applyAt]

/-- The spectral matrix of the conversion is symmetric. -/
theorem walshMatrix_transpose (A h : ℕ) : (walshMatrix A h)ᵀ = walshMatrix A h := by
  ext y x
  rw [Matrix.transpose_apply, walshMatrix_eq_prod, walshMatrix_eq_prod]
  exact Finset.prod_congr rfl fun t _ =>
    Finset.prod_congr rfl fun c _ => pairEntry_comm _ _

/-- Converting a bank row is the vector-matrix product of the same kernel. -/
theorem walshMatrix_mulVec_eq_vecMul (u : Addr A h → ℚ) :
    walshMatrix A h *ᵥ u = u ᵥ* walshMatrix A h := by
  rw [← Matrix.vecMul_transpose (walshMatrix A h) u, walshMatrix_transpose]

/-- The conversion is its own adjoint: the same plan serves for the second
(adjoint) pass of the layer at a selected check role. -/
theorem walshCheckSample_adjoint (v w : Addr A h → ℚ) :
    (∑ row, walshCheckSample (fun (_ : Fin 1) => v) (0 : Fin 1) row * w row)
      = ∑ x, v x * walshCheckSample (fun (_ : Fin 1) => w) (0 : Fin 1) x := by
  have hW := walshMatrix_mulVec_eq_vecMul (A := A) (h := h) v
  have key := Matrix.dotProduct_mulVec v (walshMatrix A h) w
  rw [← hW] at key
  show (walshMatrix A h *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (walshMatrix A h *ᵥ w)
  exact key.symm

/-- Plancherel: the converted bank carries the same pairing. -/
theorem walshCheckSample_plancherel (v w : Addr A h → ℚ) :
    (∑ row, walshCheckSample (fun (_ : Fin 1) => v) (0 : Fin 1) row *
        walshCheckSample (fun (_ : Fin 1) => w) (0 : Fin 1) row)
      = ∑ x, v x * w x := by
  have hW := walshMatrix_mulVec_eq_vecMul (A := A) (h := h) (walshMatrix A h *ᵥ v)
  have key := Matrix.dotProduct_mulVec (walshMatrix A h *ᵥ v) (walshMatrix A h) w
  rw [← hW] at key
  rw [Matrix.mulVec_mulVec, walshMatrix_mul_self, Matrix.one_mulVec] at key
  show (walshMatrix A h *ᵥ v) ⬝ᵥ (walshMatrix A h *ᵥ w) = v ⬝ᵥ w
  exact key

/-- Converting twice returns the live record bank: the same plan is the
inverse conversion at the check roles. -/
theorem walshCheckSample_involutive (X : Bank A h n) :
    walshCheckSample (walshCheckSample X) = X := by
  simp only [walshCheckSample_eq_frequency, frequency_frequency]

/-! ## A positional read is not the conversion

The exceptional-row read of `AdaptiveWalshRepairSampleRead` returns the stored
record at the address of the row. The check value at a role is the aggregate,
and the two differ already for a point-mass bank with one axis and one address
column.
-/

theorem walshCheckSample_ne_record :
    ∃ (X : Bank 1 1 1) (b : Fin 1) (row : Addr 1 1), walshCheckSample X b row ≠ X b row := by
  classical
  set zeroAddr : Addr 1 1 := fun _ _ _ => 0 with hz
  set row : Addr 1 1 := fun _ _ j => if j = 0 then 1 else 0 with hr
  refine ⟨fun _ x => if x = zeroAddr then 1 else 0, 0, row, ?_⟩
  have hrow : row ≠ zeroAddr := by
    intro e
    have h := congrFun (congrFun (congrFun e 0) 0) 0
    simp [hr, hz] at h
  have hsum : (∑ x, walshMatrix 1 1 row x * (if x = zeroAddr then (1 : ℚ) else 0))
      = walshMatrix 1 1 row zeroAddr := by
    rw [Finset.sum_eq_single zeroAddr]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hmem
      simp at hmem
  have hval : walshMatrix 1 1 row zeroAddr = 1 / 2 := by
    rw [walshMatrix_eq_prod]
    simp [hr, hz, pairEntry]
  have : walshCheckSample (fun _ x => if x = zeroAddr then 1 else 0) (0 : Fin 1) row = 1 / 2 := by
    rw [walshCheckSample_eq_sum, hsum, hval]
  have hzero : (fun _ x => if x = zeroAddr then (1 : ℚ) else 0) 0 row = 0 := by
    simp [hrow]
  intro hc
  rw [this, hzero] at hc
  norm_num at hc

/-! ## The partial plan: convert the active axes, leave the rest as slices

Section 4 applies the normalized axis transforms at *selected* check roles: a
spectator coordinate (a clock or a shift index) is not converted but indexes
the slice. `KernelPass.partialChart` is the pinned chart of that operation,
and its action is exactly the conversion of the active prefix inside one
residual slice.
-/

/-- The partial conversion acts slice by slice: only records whose residual
coordinates match the addressed row contribute, weighted by the normalized
character of the active coordinates. -/
theorem walshPartialSlice {k r : ℕ} (X : Bits (k + r) → ℂ) (row : Bits (k + r)) :
    (∑ x, partialChart (splitBits k r) (splitBits k r) row x * X x)
      = (w : ℂ) ^ k *
        ∑ x ∈ Finset.univ.filter
            (fun x => (splitBits k r row).2 = (splitBits k r x).2),
          character ((splitBits k r row).1 ⬝ᵥ (splitBits k r x).1) * X x := by
  have hpc : ∀ x, partialChart (splitBits k r) (splitBits k r) row x
      = if (splitBits k r row).2 = (splitBits k r x).2 then
          (w : ℂ) ^ k * character ((splitBits k r row).1 ⬝ᵥ (splitBits k r x).1) else 0 := by
    intro x
    simp only [KernelPass.partialChart]
    by_cases h : ((splitBits k r) row).2 = ((splitBits k r) x).2 <;> simp [h]
  have hterm : ∀ x, partialChart (splitBits k r) (splitBits k r) row x * X x
      = if (splitBits k r row).2 = (splitBits k r x).2 then
          (w : ℂ) ^ k *
            (character ((splitBits k r row).1 ⬝ᵥ (splitBits k r x).1) * X x)
        else 0 := by
    intro x
    rw [hpc x]
    by_cases hx : (splitBits k r row).2 = (splitBits k r x).2
    · simp [hx, mul_assoc]
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]

/-- The partial plan itself, in the pinned row-plan language: bounded
eliminations around one child call per active axis. -/
theorem walshPartialSlice_calls {A k r : ℕ} (hr : A = k + r)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × Bits r) :
    (walshPartialXorPlan hr ey ex).calls = k :=
  walshPartialXorPlan_calls hr ey ex

/-- And the partial plan really implements the pinned slice chart. -/
theorem walshPartialSlice_implements {A k r : ℕ} (hr : A = k + r)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × Bits r) :
    Implements (walshPartialXorPlan hr ey ex) (partialChart ey ex) :=
  walshPartialXorPlan_implements hr ey ex

end AdaptiveTape

#print axioms AdaptiveTape.pairEntry_eq_half_mul
#print axioms AdaptiveTape.walshAddressSign_comm
#print axioms AdaptiveTape.prod_pairEntry_eq
#print axioms AdaptiveTape.walshCheckSample_eq_signed
#print axioms AdaptiveTape.walshCheckSample_zero_row
#print axioms AdaptiveTape.walshCheckSample_vandermonde
#print axioms AdaptiveTape.walshConversionPlan_calls
#print axioms AdaptiveTape.walshConversionPlan_row
#print axioms AdaptiveTape.walshCheckSample_adjoint
#print axioms AdaptiveTape.walshCheckSample_plancherel
#print axioms AdaptiveTape.walshCheckSample_involutive
#print axioms AdaptiveTape.walshCheckSample_ne_record
#print axioms AdaptiveTape.walshPartialSlice
#print axioms AdaptiveTape.walshPartialSlice_calls
#print axioms AdaptiveTape.walshPartialSlice_implements
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
