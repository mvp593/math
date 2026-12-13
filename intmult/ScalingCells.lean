/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Scaling
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin

namespace AdaptiveTape

private def scaledAddress {modulus : ℕ} (multiplier : ℕ) (x : Fin modulus) : Fin modulus :=
  ⟨multiplier * x.val % modulus, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private theorem scaledAddress_injective {modulus multiplier : ℕ} (cop : modulus.Coprime multiplier) :
    Function.Injective (scaledAddress (modulus := modulus) multiplier) := by
  intro x y eq
  have modEq : multiplier * x.val ≡ multiplier * y.val [MOD modulus] := congrArg Fin.val eq
  have eq' := Nat.ModEq.cancel_left_of_coprime cop modEq
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using eq')

/-- The address permutation induced by a coprime multiplier. -/
noncomputable def scaledAddressEquiv {modulus multiplier : ℕ} (cop : modulus.Coprime multiplier) :
    Fin modulus ≃ Fin modulus :=
  Equiv.ofBijective _ ⟨scaledAddress_injective cop,
    Finite.surjective_of_injective (scaledAddress_injective cop)⟩

private def negResidue {a : ℕ} (x : Fin a) : Fin a :=
  if hx : x.val = 0 then x else ⟨a - x.val, by have := x.isLt; omega⟩

private theorem negResidue_involutive {a : ℕ} : Function.Involutive (negResidue (a := a)) := by
  intro x
  by_cases zero : x.val = 0
  · simp [negResidue, zero]
  · have pos : a - x.val ≠ 0 := by have := x.isLt; omega
    apply Fin.ext
    simp only [negResidue, zero, pos, dite_false]
    have := x.isLt
    omega

def runStart (M a q : ℕ) : ℕ := M * q / a + if M * q % a = 0 then 0 else 1

/-- Put each run in the row labelled by its first destination residue. -/
noncomputable def runRow {M a : ℕ} (cop : M.Coprime a) : Fin a ≃ Fin a :=
  (scaledAddressEquiv cop.symm).trans
    ⟨negResidue, negResidue, negResidue_involutive, negResidue_involutive⟩

def runResidue (M a q : ℕ) : ℕ :=
  if M * q % a = 0 then 0 else a - M * q % a

theorem runRow_val {M a : ℕ} (cop : M.Coprime a) (q : Fin a) :
    (runRow cop q).val = runResidue M a q.val := by
  change (negResidue (scaledAddress M q)).val = _
  by_cases zero : M * q.val % a = 0 <;> simp [negResidue, scaledAddress, runResidue, zero]

theorem runStart_eq {M a : ℕ} (cop : M.Coprime a) (q : Fin a) :
    a * runStart M a q.val = M * q.val + (runRow cop q).val := by
  have step := (firstOfRun (modulus := M) (run := q.val) (Nat.zero_lt_of_lt q.isLt)).1
  change a * runStart M a q.val = M * q.val + (if M * q.val % a = 0 then 0 else a - M * q.val % a) at step
  rw [step, runRow_val]
  rfl

/-- A residue row consists of this many live records followed by padding. -/
def runLength (M a r : ℕ) : ℕ := M / a + if r < M % a then 1 else 0

theorem runLength_le (M a r : ℕ) : runLength M a r ≤ M / a + 1 := by
  unfold runLength
  split <;> omega

theorem runLength_live {M a r k : ℕ} (positive : 0 < a) (row : r < a) :
    k < runLength M a r ↔ a * k + r < M := by
  rw [keepCell positive row]
  unfold runLength
  split <;> omega

@[simp] theorem runStart_zero (M a : ℕ) : runStart M a 0 = 0 := by
  simp [runStart]

@[simp] theorem runStart_last (M a : ℕ) (ha : 0 < a) : runStart M a a = M := by
  simp [runStart, Nat.mul_div_cancel _ ha]

/-- Cutting the next run by its occupancy length advances exactly to the next
arithmetic breakpoint, even when the current run is empty. -/
theorem runStart_add_length {M a : ℕ} (cop : M.Coprime a) (q : Fin a) :
    runStart M a q.val + runLength M a (runRow cop q).val = runStart M a (q.val + 1) := by
  have ha : 0 < a := Nat.zero_lt_of_lt q.isLt
  let r := runRow cop q
  let n := runStart M a q.val + runLength M a r.val
  let p := runStart M a (q.val + 1)
  let base := M * (q.val + 1)
  have next : base ≤ a * p ∧ a * p < base + a := by
    obtain ⟨eq, bounded⟩ := firstOfRun (modulus := M) (run := q.val + 1) ha
    change a * p = base + (if base % a = 0 then 0 else a - base % a) at eq
    change (if base % a = 0 then 0 else a - base % a) < a at bounded
    omega
  have here : base ≤ a * n ∧ a * n < base + a := by
    have eq : a * runStart M a q.val = M * q.val + r.val := runStart_eq cop q
    have split := Nat.div_add_mod M a
    have modLt := Nat.mod_lt M ha
    have rowLt := r.isLt
    dsimp only [n, base, runLength]
    simp only [Nat.mul_add, Nat.mul_one, eq]
    by_cases short : r.val < M % a
    · simp only [short, ite_true, Nat.mul_one]
      omega
    · simp only [short, ite_false]
      omega
  have step (x y : ℕ) (lt : x < y) : a * x + a ≤ a * y := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left a (Nat.succ_le_of_lt lt)
  change n = p
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with smaller | larger
  · have := step n p smaller
    omega
  · have := step p n larger
    omega

/-- Retain precisely the cells occupied after transposing the padded rows to slot order.
The proof in `keepCell` describes this guard by a full range and one partial slot. -/
abbrev ScalingCell (M a : ℕ) := {p : Fin a × ℕ // a * p.2 + p.1.val < M}

/-- After transposition and trimming, live coordinates are in consecutive destination
order. This equivalence sends a live row and slot to that destination position. -/
def scalingCellDest (M a : ℕ) (ha : 0 < a) : ScalingCell M a ≃ Fin M where
  toFun p := ⟨a * p.val.2 + p.val.1.val, p.property⟩
  invFun x := ⟨(⟨x.val % a, Nat.mod_lt _ ha⟩, x.val / a), by
    rw [Nat.div_add_mod]
    exact x.isLt⟩
  left_inv := by
    intro ⟨⟨r,s⟩, bound⟩
    apply Subtype.ext
    simp [Nat.mul_add_div ha, Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
  right_inv := fun x => Fin.ext (Nat.div_add_mod x.val a)

/-- Read a live cell from its position in the unpermuted source. Recover the run number
from the row tag, then add the offset of the cell within that run. -/
noncomputable def scalingCellSource {M a : ℕ} (cop : M.Coprime a) (p : ScalingCell M a) : Fin M :=
  let q := (runRow cop).symm p.val.1
  ⟨runStart M a q.val + p.val.2, by
    have hr : runRow cop q = p.val.1 := (runRow cop).apply_symm_apply _
    have hStart := runStart_eq cop q
    rw [hr] at hStart
    have hs : q.val + 1 ≤ a := q.isLt
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [Nat.mul_add, hStart]
    calc
      _ = M * q.val + (a * p.val.2 + p.val.1.val) := by ac_rfl
      _ < M * q.val + M := Nat.add_lt_add_left p.property _
      _ = M * (q.val + 1) := by rw [Nat.mul_succ]
      _ ≤ a * M := by rw [Nat.mul_comm a M]; exact Nat.mul_le_mul_left M hs⟩

/-- The sorted and transposed row layout, after dropping all dummy cells, reads exactly
the record prescribed by the modular multiplication permutation at every address. -/
theorem scaledAddress_source {M a : ℕ} (ha : 0 < a) (cop : M.Coprime a) (p : ScalingCell M a) :
    scaledAddressEquiv cop (scalingCellSource cop p) = scalingCellDest M a ha p := by
  let q := (runRow cop).symm p.val.1
  have hr : runRow cop q = p.val.1 := (runRow cop).apply_symm_apply _
  have hs := runStart_eq cop q
  rw [hr] at hs
  apply Fin.ext
  change a * (runStart M a q.val + p.val.2) % M = a * p.val.2 + p.val.1.val
  rw [Nat.mul_add, hs]
  rw [show M * q.val + p.val.1.val + a * p.val.2 = M * q.val + (a * p.val.2 + p.val.1.val) by ac_rfl]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.property]

/-- The inverse used when gathering a source run. It covers every source once, including
when the last slot is only partially occupied. -/
theorem scalingCellSource_eq {M a : ℕ} (ha : 0 < a) (cop : M.Coprime a) :
    scalingCellSource cop = ((scalingCellDest M a ha).trans (scaledAddressEquiv cop).symm : ScalingCell M a → Fin M) := by
  funext p
  apply (scaledAddressEquiv cop).injective
  rw [scaledAddress_source ha]
  exact ((scaledAddressEquiv cop).apply_symm_apply _).symm

end AdaptiveTape

#print axioms AdaptiveTape.scaledAddress_source
#print axioms AdaptiveTape.scalingCellSource_eq
#print axioms AdaptiveTape.runStart_add_length
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
