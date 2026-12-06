/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import IntegerFactoring.BinaryEncoding

namespace IntegerFactoring

open Computability Filter Turing

/-- The same encoding and machine model as the verified factoring challenges. -/
abbrev FactoringMachine :=
  TM2ComputableInTime encodeNat encodeNat Nat.minFac

/-- Proposed two-thirds target in the verified factoring machine model.
The quantifier order requires one deterministic machine for all inputs and all epsilons. -/
def TwoThirdsBound : Prop :=
  ∃ M : FactoringMachine, (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((2 : ℝ) / 3 + ε))

/-- Bundle a machine from a correctness proof with an input-dependent step count
and a uniform upper bound that only uses the input bit length. -/
def withLengthClock (M : TM2Computable encodeNat encodeNat Nat.minFac)
    (clock : ℕ → ℕ)
    (hle : ∀ n, (M.outputsFun n).steps ≤ clock (encodeNat n).length) :
    FactoringMachine where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := clock
  outputsFun n := ⟨M.outputsFun n, hle n⟩

/-- An extra constant in the exponent can be absorbed by increasing epsilon. -/
theorem twoThirds_of_scaled_clock (M : FactoringMachine) (hfin : ∀ k, Finite (M.tm.Γ k))
    (C : ℝ)
    (htime : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (M.time b : ℝ) ≤ (2 : ℝ) ^ (C * (b : ℝ) ^ ((2 : ℝ) / 3 + ε))) :
    TwoThirdsBound := by
  refine ⟨M, hfin, fun ε hε => ?_⟩
  have hhalf : 0 < ε / 2 := half_pos hε
  have htend : Tendsto (fun b : ℕ => (b : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp tendsto_natCast_atTop_atTop
  filter_upwards [htime (ε / 2) hhalf, htend.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1 : ℕ)] with b htimeb hC hb
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hb)
  refine htimeb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  calc
    C * (b : ℝ) ^ ((2 : ℝ) / 3 + ε / 2)
        ≤ (b : ℝ) ^ (ε / 2) * (b : ℝ) ^ ((2 : ℝ) / 3 + ε / 2) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hb'.le _)
    _ = (b : ℝ) ^ ((2 : ℝ) / 3 + ε) := by
      rw [← Real.rpow_add hb']
      congr 1
      ring

/-- The exact worst-case witness count on a given input length. This function is
metadata for the machine proof. The factoring machine does not evaluate it. -/
noncomputable def lengthClock (steps : ℕ → ℕ) (b : ℕ) : ℕ :=
  ((Finset.range (2 ^ b)).filter fun n => n.size = b).sup steps

theorem steps_le_lengthClock (steps : ℕ → ℕ) (n : ℕ) :
    steps n ≤ lengthClock steps (encodeNat n).length := by
  rw [encodeNat_length]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_size_self n), rfl⟩)

private theorem lengthClock_eventually_le (steps : ℕ → ℕ) (upper : ℕ → ℝ)
    (hnonneg : ∀ b, 0 ≤ upper b)
    (h : ∀ᶠ n : ℕ in atTop, (steps n : ℝ) ≤ upper n.size) :
    ∀ᶠ b : ℕ in atTop, (lengthClock steps b : ℝ) ≤ upper b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N.size + 1)] with b hb
  let inputs := (Finset.range (2 ^ b)).filter fun n => n.size = b
  change (fun t : ℕ => (t : ℝ)) (inputs.sup steps) ≤ upper b
  by_cases hinputs : inputs.Nonempty
  · obtain ⟨n, hn, hsteps⟩ := Finset.exists_mem_eq_sup inputs hinputs steps
    have hsize := (Finset.mem_filter.mp hn).2
    have hlarge : N ≤ n := by
      by_contra hsmall
      have hle : b ≤ N.size := hsize.symm.le.trans (Nat.size_le_size (le_of_lt (lt_of_not_ge hsmall)))
      exact (not_lt_of_ge (hb.trans hle)) (Nat.lt_succ_self N.size)
    rw [hsteps, ← hsize]
    exact hN n hlarge
  · rw [Finset.not_nonempty_iff_eq_empty.mp hinputs, Finset.sup_empty]
    simpa using hnonneg b

/-- An eventual per-input bound transfers to the board's worst case by bit length.
The witness machine supplies correctness and a finite halting computation on every input. -/
theorem twoThirds_of_pointwise_steps (M : TM2Computable encodeNat encodeNat Nat.minFac)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (C : ℝ)
    (htime : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((M.outputsFun n).steps : ℝ) ≤ (2 : ℝ) ^ (C * (n.size : ℝ) ^ ((2 : ℝ) / 3 + ε))) :
    TwoThirdsBound := by
  let steps := fun n => (M.outputsFun n).steps
  let timed := withLengthClock M (lengthClock steps) (steps_le_lengthClock steps)
  apply twoThirds_of_scaled_clock timed hfin C
  intro ε hε
  exact lengthClock_eventually_le steps _ (fun _ => Real.rpow_nonneg (by norm_num) _) (htime ε hε)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
