/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntry

/-!
# Adaptive native shift figure (completion-proof chapter 03, §1)

For a packet of width `n`, let

* `m = interchangeArity parameter n` (the odd query count),
* `d = Nat.clog 2 m` (so `2^d` columns suffice for `m` evaluation points),
* `v = 6 * d` (even; the moment degree in chapter 03 §1),
* `R = 2 ^ (d * v)` (the number of coefficient tuples enumerated).

This module proves, purely in binary `Carry.Figure`s (never forming `R`
in unary), that `R` is a figure in the packet-description regime
`descRegime cutoff`, that `Nat.clog 2 R ≤ (2 + m)^10` pointwise (in fact
`Nat.clog 2 R = d * v = 6 * d^2`), and that the fast-branch restriction
`v ≤ m` of chapter 03 §1 holds as soon as `m ≥ 4096`.

No `sorry`/`admit`/extra axioms are used; `#print axioms` at the end
records the exact axiom footprint of each theorem.
-/

namespace AdaptiveTape.NativeShiftFigure

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader

variable {cutoff parameter : ℕ}

/-- The odd query count `m = interchangeArity parameter n`. -/
def arityM (parameter n : ℕ) : ℕ :=
  _root_.AdaptiveTape.interchangeArity parameter n

/-- `d = ⌈log₂ m⌉`, the degree of the binary extension used for the
`m` evaluation points in chapter 03 §1. -/
def clogD (parameter n : ℕ) : ℕ :=
  Nat.clog 2 (arityM parameter n)

/-- `v = 6 * d`, the (even) moment degree. -/
def shiftV (parameter n : ℕ) : ℕ :=
  6 * clogD parameter n

/-- `R = 2^(d*v)`, the number of enumerated shift coefficient tuples. -/
def shiftR (parameter n : ℕ) : ℕ :=
  2 ^ (clogD parameter n * shiftV parameter n)

section Realizes

/-- The arity `m` is realized (unary) in `descRegime cutoff`; this is
`stageArity_realizes` transported along the definitional equality
`stageArity parameter n = interchangeArity parameter n`. -/
theorem arityM_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i : WidePacket cutoff => arityM parameter i.1.n) := by
  simpa [arityM, OAI.Computability.NearSquareRoot.AdaptiveTape.stageArity]
    using stageArity_realizes cutoff parameter

/-- `d = Nat.clog 2 m` is realized: it is `Carry.Figure.short_log` of the
spoken arity figure (the existing binary ceiling-log implementation). -/
theorem clogD_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i : WidePacket cutoff => clogD parameter i.1.n) :=
  (Carry.Figure.of_spoken (arityM_realizes cutoff parameter)).short_log

/-- `v = 6 * d` is realized in unary Staff arithmetic. -/
theorem shiftV_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i : WidePacket cutoff => shiftV parameter i.1.n) := by
  have h := (Staff.Realizes.fix 6).times (clogD_realizes cutoff parameter)
  exact h

/-- The exponent `d * v` is realized in unary Staff arithmetic. -/
theorem clogD_mul_shiftV_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => clogD parameter i.1.n * shiftV parameter i.1.n) :=
  (clogD_realizes cutoff parameter).times (shiftV_realizes cutoff parameter)

/-- **Main figure theorem.** `R = 2^(d*v)` is a binary `Carry.Figure` in
`descRegime cutoff`: the constant binary figure `2` repeated at the
realized exponent `d * v` (`Carry.Figure.repeated`).  The unary value `R`
is never formed. -/
theorem shiftR_figure (cutoff parameter : ℕ) :
    Carry.Figure (descRegime cutoff) (fun i : WidePacket cutoff => shiftR parameter i.1.n) :=
  (Carry.Figure.natural 2).repeated (clogD_mul_shiftV_realizes cutoff parameter)

end Realizes

section Bounds

/-- `d ≤ m` for every `m`: `Nat.clog 2 m ≤ m` since `m ≤ 2^m`. -/
theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  apply Nat.clog_le_of_le_pow
  calc m ≤ 2 ^ m := by
        have h : m < 2 ^ m := Nat.lt_two_pow_self
        omega

/-- Exact value: `Nat.clog 2 R = d * v`. -/
theorem clog_shiftR (parameter n : ℕ) :
    Nat.clog 2 (shiftR parameter n) = clogD parameter n * shiftV parameter n := by
  unfold shiftR
  exact Nat.clog_pow 2 _ (by decide)

/-- **Polynomial clog bound.** `Nat.clog 2 R = 6 * d^2 ≤ (2 + m)^10`
pointwise, using `d ≤ m ≤ 2 + m` and `6 ≤ (2+m)^8`. -/
theorem clog_shiftR_le (parameter n : ℕ) :
    Nat.clog 2 (shiftR parameter n) ≤ (2 + arityM parameter n) ^ 10 := by
  set m := arityM parameter n with hm
  set d := clogD parameter n with hd
  have hdle : d ≤ m := clog_two_le_self m
  have ht : 2 ≤ 2 + m := by omega
  have h6 : 6 ≤ (2 + m) ^ 8 := by
    calc (6 : ℕ) ≤ 2 ^ 8 := by norm_num
    _ ≤ (2 + m) ^ 8 := Nat.pow_le_pow_left ht 8
  have hdv : d * shiftV parameter n = 6 * (d * d) := by
    unfold shiftV
    ring
  rw [clog_shiftR, hdv]
  calc 6 * (d * d) ≤ 6 * ((2 + m) * (2 + m)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by omega) (by omega)
  _ ≤ (2 + m) ^ 8 * ((2 + m) * (2 + m)) :=
        Nat.mul_le_mul_right _ h6
  _ = (2 + m) ^ 10 := by ring

/-- Auxiliary exponential domination: `6 * (12 + k) ≤ 2^(11 + k)`. -/
private theorem six_mul_le_two_pow_aux : ∀ k : ℕ, 6 * (12 + k) ≤ 2 ^ (11 + k) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsucc : 2 ^ (11 + (k + 1)) = 2 * 2 ^ (11 + k) := by
      rw [show 11 + (k + 1) = (11 + k) + 1 by omega, pow_succ]
      ring
    have hge : 6 ≤ 2 ^ (11 + k) := by
      calc (6 : ℕ) ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (11 + k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hsucc]
    have hstep : 6 * (12 + (k + 1)) = 6 * (12 + k) + 6 := by ring
    rw [hstep]
    omega

/-- **Fast-branch restriction of chapter 03 §1.** For sufficiently large
`m` (concretely `m ≥ 4096`), `v = 6 * ⌈log₂ m⌉ ≤ m`.  Indeed
`⌈log₂ m⌉ ≥ 12`, so `6 * d ≤ 2^(d-1) < m` by `Nat.pow_pred_clog_lt_self`
and the auxiliary bound above. -/
theorem six_clog_le_of_large {m : ℕ} (hm : 4096 ≤ m) :
    6 * Nat.clog 2 m ≤ m := by
  set d := Nat.clog 2 m with hd
  have hm1 : 1 < m := by omega
  have hd12 : 12 ≤ d := by
    by_contra h
    push_neg at h
    have hle : m ≤ 2 ^ 11 := by
      calc m ≤ 2 ^ d := Nat.le_pow_clog (by decide) m
      _ ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hle
    omega
  obtain ⟨k, hk⟩ : ∃ k, d = 12 + k := ⟨d - 12, by omega⟩
  have hbound : 6 * d ≤ 2 ^ (d - 1) := by
    have h := six_mul_le_two_pow_aux k
    rw [hk]
    have heq : 12 + k - 1 = 11 + k := by omega
    rw [heq]
    exact h
  have hlt : 2 ^ (d - 1) < m := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hm1
    rwa [Nat.pred_eq_sub_one] at h
  omega

/-- Pointwise form of `v ≤ m` whenever the arity at packet `i` is at
least `4096` (the sufficiently-large-`m` hypothesis is on the arity
itself, as in chapter 03 §1). -/
theorem shiftV_le_arityM_of_large (parameter n : ℕ) (hm : 4096 ≤ arityM parameter n) :
    shiftV parameter n ≤ arityM parameter n :=
  six_clog_le_of_large hm

end Bounds

/-- Package: the shift radix `R` is a binary figure in `descRegime`,
its clog is at most `(2 + m)^10`, and the fast-branch restriction
`v ≤ m` holds for all sufficiently large `m ≥ 4096`. -/
theorem shiftFigure_package (cutoff parameter : ℕ) :
    Carry.Figure (descRegime cutoff) (fun i : WidePacket cutoff => shiftR parameter i.1.n)
      ∧ (∀ i : WidePacket cutoff,
          Nat.clog 2 (shiftR parameter i.1.n) ≤ (2 + arityM parameter i.1.n) ^ 10)
      ∧ (∀ m : ℕ, 4096 ≤ m → 6 * Nat.clog 2 m ≤ m) :=
  ⟨shiftR_figure cutoff parameter,
   fun i => clog_shiftR_le parameter i.1.n,
   fun m hm => six_clog_le_of_large hm⟩

#print axioms arityM_realizes
#print axioms clogD_realizes
#print axioms shiftV_realizes
#print axioms shiftR_figure
#print axioms clog_two_le_self
#print axioms clog_shiftR
#print axioms clog_shiftR_le
#print axioms six_clog_le_of_large
#print axioms shiftV_le_arityM_of_large
#print axioms shiftFigure_package

end AdaptiveTape.NativeShiftFigure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
