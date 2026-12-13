/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeEntry
import AdaptiveNativeShiftFigure

/-!
# Large-shape generalization of `fragment_guard`

This is `AdaptiveTape.InterchangeNativeFragmentGuard.fragment_guard`
(first three conclusions only) with the two quantitative inputs made
explicit hypotheses, both carrying the additional factor
`(shiftR parameter n) ^ d`, where
`shiftR parameter n = 2 ^ (clogD parameter n * shiftV parameter n)`
(`AdaptiveNativeShiftFigure`, chapter 03 §1; in particular
`shiftR parameter n ≥ 1`):

* smallness: `Nat.clog 2 (R i * C i) ≤
    (2 + interchangeArity parameter i.1.n) ^ 90000
      * (shiftR parameter i.1.n) ^ d`;
* width: `stageReserve parameter i.1.n + interchangeArity parameter i.1.n
    + stageReserve parameter i.1.n
    + (2 + interchangeArity parameter i.1.n) ^ 100000
      * (shiftR parameter i.1.n) ^ d ≤ i.1.n`.

Conclusions, for every `i : WidePacket cutoff`, with the actual
`labelW parameter R C`:

1. `labelW parameter R C i ≤ 2 ^ i.1.n`;
2. `Nat.clog 2 (labelW parameter R C i) ≤
    (2 + interchangeArity parameter i.1.n) ^ 100000
      * (shiftR parameter i.1.n) ^ d`;
3. `slotFits`: `stageReserve parameter i.1.n
      + interchangeArity parameter i.1.n + stageReserve parameter i.1.n
      ≤ i.1.n - Nat.clog 2 (labelW parameter R C i)`.

No cutoff lower bound, parameter lower bound, figure-realization, or
positivity hypothesis is needed for these three conclusions.
-/

namespace AdaptiveTape.NativeLarge

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.InterchangeNativeLabelHeader
open AdaptiveTape.NativeShiftFigure

noncomputable section

variable {cutoff parameter d : ℕ} {R C : WidePacket cutoff → ℕ}

/-- `shiftR parameter n ≥ 1`, since `shiftR` is a power of two. -/
theorem shiftR_ge_one (parameter n : ℕ) : 1 ≤ shiftR parameter n :=
  Nat.one_le_two_pow

/-- **Large-shape fragment guard (first three conclusions).**
Under the explicit largeness-carrying smallness and width hypotheses
(displayed in the module docstring), the actual label width
`labelW parameter R C` satisfies the dyadic fit, the modified fragment
bound `(2 + m) ^ 100000 * (shiftR parameter n) ^ d`, and `slotFits`,
where `m = interchangeArity parameter i.1.n`. -/
theorem fragment_guard_large_shape
    (hsmall : ∀ i : WidePacket cutoff,
      Nat.clog 2 (R i * C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 90000
          * (shiftR parameter i.1.n) ^ d)
    (hwidth : ∀ i : WidePacket cutoff,
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n +
        (2 + interchangeArity parameter i.1.n) ^ 100000
          * (shiftR parameter i.1.n) ^ d ≤ i.1.n) :
    (∀ i : WidePacket cutoff,
      labelW parameter R C i ≤ 2 ^ i.1.n) ∧
    (∀ i : WidePacket cutoff,
      Nat.clog 2 (labelW parameter R C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 100000
          * (shiftR parameter i.1.n) ^ d) ∧
    (∀ i : WidePacket cutoff,
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
        i.1.n - Nat.clog 2 (labelW parameter R C i)) := by
  have key : ∀ i : WidePacket cutoff,
      labelW parameter R C i ≤ 2 ^ i.1.n ∧
      Nat.clog 2 (labelW parameter R C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 100000
          * (shiftR parameter i.1.n) ^ d ∧
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
        i.1.n - Nat.clog 2 (labelW parameter R C i) := by
    intro i
    set n := i.1.n with hndef
    set m := interchangeArity parameter n with hmdef
    set s := shiftR parameter n with hsdef
    have hn_eq : i.1.n = n := rfl
    have hm_eq : interchangeArity parameter i.1.n = m := rfl
    have hs_eq : shiftR parameter i.1.n = s := rfl
    -- `m ≥ 2`, since `m = 1 + 2 ^ e` definitionally.
    have hm2 : 2 ≤ m := by
      show 2 ≤ 1 + 2 ^ interchangeExponent parameter n
      have hpos : (1 : ℕ) ≤ 2 ^ interchangeExponent parameter n :=
        Nat.one_le_two_pow
      omega
    have ha4 : 4 ≤ 2 + m := by omega
    -- `s ≥ 1`, hence `s ^ d ≥ 1`.
    have hs1 : 1 ≤ s := shiftR_ge_one parameter n
    have hsd1 : 1 ≤ s ^ d := Nat.one_le_pow d s hs1
    -- Width hypothesis, in terms of `m` and `s`.
    have hwide : stageReserve parameter n + m + stageReserve parameter n +
        (2 + m) ^ 100000 * s ^ d ≤ n := hwidth i
    -- Smallness hypothesis, in terms of `m` and `s`.
    have hsm : Nat.clog 2 (R i * C i) ≤ (2 + m) ^ 90000 * s ^ d := hsmall i
    -- Label bound: `W ≤ (2 + m) ^ 9200 * (R * C)` (`stageArity = m` by `rfl`).
    have hWle : labelW parameter R C i ≤ (2 + m) ^ 9200 * (R i * C i) := by
      have h := labelW_le parameter R C i
      have hstage : stageArity parameter n = m := rfl
      rw [hstage] at h
      exact h
    -- `R * C ≤ 2 ^ ((2 + m) ^ 90000 * s ^ d)` from the smallness hypothesis.
    have hRCle : R i * C i ≤ 2 ^ ((2 + m) ^ 90000 * s ^ d) :=
      (Nat.le_pow_clog (by decide) (R i * C i)).trans
        (Nat.pow_le_pow_right (by norm_num) hsm)
    -- `(2 + m) ^ 9200 ≤ 2 ^ (2 + m) ^ 90000` (as in `fragment_guard`).
    have h9200 : 9200 ≤ (2 + m) ^ 89999 := by
      calc 9200 ≤ 4 ^ 7 := by norm_num
        _ ≤ (2 + m) ^ 7 := Nat.pow_le_pow_left ha4 7
        _ ≤ (2 + m) ^ 89999 :=
            Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp1 : (2 + m) * 9200 ≤ (2 + m) ^ 90000 := by
      calc (2 + m) * 9200 ≤ (2 + m) * (2 + m) ^ 89999 :=
            Nat.mul_le_mul_left _ h9200
        _ = (2 + m) ^ 90000 :=
            (Nat.mul_comm _ _).trans (pow_succ (2 + m) 89999).symm
    have hfactor0 : (2 + m) ^ 9200 ≤ 2 ^ ((2 + m) ^ 90000) := by
      calc (2 + m) ^ 9200 ≤ (2 ^ (2 + m)) ^ 9200 :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le 9200
        _ = 2 ^ ((2 + m) * 9200) := (pow_mul 2 (2 + m) 9200).symm
        _ ≤ 2 ^ ((2 + m) ^ 90000) :=
            Nat.pow_le_pow_right (by norm_num) hexp1
    -- Absorb `s ^ d ≥ 1` into the exponent.
    have hfactor : (2 + m) ^ 9200 ≤ 2 ^ ((2 + m) ^ 90000 * s ^ d) :=
      hfactor0.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by omega : s ^ d ≠ 0))))
    -- `2 * (2 + m) ^ 90000 ≤ (2 + m) ^ 100000`.
    have h2le : 2 ≤ (2 + m) ^ 10000 := by
      calc (2 : ℕ) ≤ 2 + m := by omega
        _ = (2 + m) ^ 1 := (pow_one _).symm
        _ ≤ (2 + m) ^ 10000 :=
            Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp2 : 2 * (2 + m) ^ 90000 ≤ (2 + m) ^ 100000 := by
      calc 2 * (2 + m) ^ 90000 = (2 + m) ^ 90000 * 2 := Nat.mul_comm _ _
        _ ≤ (2 + m) ^ 90000 * (2 + m) ^ 10000 :=
            Nat.mul_le_mul_left _ h2le
        _ = (2 + m) ^ 100000 := (pow_add (2 + m) 90000 10000).symm
    -- Hence `2 * ((2 + m) ^ 90000 * s ^ d) ≤ (2 + m) ^ 100000 * s ^ d`.
    have hexp2s : 2 * ((2 + m) ^ 90000 * s ^ d) ≤ (2 + m) ^ 100000 * s ^ d := by
      have h : (2 * (2 + m) ^ 90000) * s ^ d ≤ (2 + m) ^ 100000 * s ^ d :=
        Nat.mul_le_mul_right _ hexp2
      have heq : 2 * ((2 + m) ^ 90000 * s ^ d)
          = (2 * (2 + m) ^ 90000) * s ^ d :=
        (mul_assoc 2 ((2 + m) ^ 90000) (s ^ d)).symm
      rw [heq]
      exact h
    -- So `W ≤ 2 ^ ((2 + m) ^ 100000 * s ^ d)`, giving the fragment bound.
    have hWU : labelW parameter R C i ≤
        2 ^ ((2 + m) ^ 100000 * s ^ d) := by
      calc labelW parameter R C i ≤ (2 + m) ^ 9200 * (R i * C i) := hWle
        _ ≤ 2 ^ ((2 + m) ^ 90000 * s ^ d) * 2 ^ ((2 + m) ^ 90000 * s ^ d) :=
            Nat.mul_le_mul hfactor hRCle
        _ = 2 ^ (2 * ((2 + m) ^ 90000 * s ^ d)) :=
            (pow_add 2 _ _).symm.trans
              (congrArg (fun k : ℕ => 2 ^ k) (two_mul _).symm)
        _ ≤ 2 ^ ((2 + m) ^ 100000 * s ^ d) :=
            Nat.pow_le_pow_right (by norm_num) hexp2s
    have hfrag : Nat.clog 2 (labelW parameter R C i) ≤
        (2 + m) ^ 100000 * s ^ d :=
      Nat.clog_le_of_le_pow hWU
    -- The width hypothesis puts the fragment bound below `n`.
    have hfragn : Nat.clog 2 (labelW parameter R C i) ≤ n := by omega
    have hfits : labelW parameter R C i ≤ 2 ^ n :=
      (Nat.le_pow_clog (by decide) _).trans
        (Nat.pow_le_pow_right (by norm_num) hfragn)
    have hslot : stageReserve parameter n + m + stageReserve parameter n ≤
        n - Nat.clog 2 (labelW parameter R C i) := by
      omega
    exact ⟨hfits, hfrag, hslot⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2⟩

#print axioms shiftR_ge_one
#print axioms fragment_guard_large_shape

end

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
