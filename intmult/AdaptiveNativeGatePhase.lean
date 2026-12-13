/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeRadix
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Phase radix at a prime: `b = p ^ e * h`, `p ∤ h`, phase count `φ h`

Chapter 03 §2 (sum node) writes the stage length as `b = p^e h` with
`p ∤ h`, works in `A = F_p[q] / Φ_h(q)`, and takes `q^b = 1`.  The local
algebra `A` has dimension `φ h` over `F_p` (the degree of the `h`-th
cyclotomic polynomial), so the number of phase coordinates of one sum
node is `φ h`, where `h` is `b` stripped of its `p`-part.  For `h = 1`
chapter 03 omits the phase coordinate and uses Frobenius directly;
`φ 1 = 1` is the trivial one-coordinate count.

Following the gate instruction, for a fixed prime `p` and positive radix
`b` we set

* `e = padicValNat p b` (the exact `p`-adic valuation of `b`),
* `h = b / p ^ e` (the stripped modulus, `p ∤ h`),
* `phaseRadixAt p b = Nat.totient h` (the phase-coordinate count),

and prove: `b = h * p^e`, `0 < h`, `¬ p ∣ h`, `Nat.Coprime p h`, and
`PhaseRadixSpec (phaseRadixAt p)` (positive and at most `b` at every
positive radix, matching chapter 03 N1 where a clock/basis digit of
radix `b0` has at most `b0` enabled phase coordinates and at most
`b0 ^ 2` clock pairs).  The clock-pair count times the phase count is
therefore at most `b ^ 3`, the local tile bound used downstream.

No downstream or WalshVisit imports are used; the only project import
is `AdaptiveNativeLargeRadix`.
-/

namespace AdaptiveTape.NativeLarge

/-- The exponent `e = padicValNat p b` in the chapter-03 decomposition
`b = p^e * h`. -/
def phaseExponent (p b : ℕ) : ℕ :=
  padicValNat p b

/-- The stripped modulus `h = b / p ^ padicValNat p b`: `b` with its full
`p`-part removed.  For prime `p` and `0 < b`, `p ∤ h`. -/
def strippedRadix (p b : ℕ) : ℕ :=
  b / p ^ padicValNat p b

/-- The phase radix at prime `p`: `Nat.totient (b / p ^ padicValNat p b)`,
the number of phase coordinates `φ h` of the chapter-03 algebra
`A = F_p[q] / Φ_h(q)` for a clock digit of radix `b = p^e * h`. -/
def phaseRadixAt (p b : ℕ) : ℕ :=
  Nat.totient (strippedRadix p b)

/-- The chapter-03 decomposition holds definitionally at the level of
the defining division: `b = strippedRadix p b * p ^ padicValNat p b`,
since `p ^ padicValNat p b ∣ b` always (`pow_padicValNat_dvd`). -/
theorem eq_stripped_mul_pow (p b : ℕ) :
    b = strippedRadix p b * p ^ padicValNat p b := by
  rw [strippedRadix, Nat.div_mul_cancel pow_padicValNat_dvd]

/-- The stripped modulus is positive at every positive radix. -/
theorem strippedRadix_pos {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    0 < strippedRadix p b := by
  rw [strippedRadix]
  exact Nat.div_pos (Nat.le_of_dvd hb pow_padicValNat_dvd)
    (pow_pos hp.pos _)

/-- The stripped modulus is at most the radix itself. -/
theorem strippedRadix_le (p b : ℕ) : strippedRadix p b ≤ b :=
  Nat.div_le_self _ _

/-- The prime does not divide the stripped modulus: if `p ∣ h` then
`p ^ (e + 1) ∣ b`, contradicting maximality of the `p`-adic valuation
(`pow_succ_padicValNat_not_dvd`). -/
theorem not_dvd_strippedRadix {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ¬ p ∣ strippedRadix p b := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hdvd : p ^ (padicValNat p b + 1) ∣ strippedRadix p b * p ^ padicValNat p b := by
    refine ⟨k, ?_⟩
    rw [pow_succ', hk]
    ring
  have hsucc : p ^ (padicValNat p b + 1) ∣ b := by
    nth_rw 2 [eq_stripped_mul_pow p b]
    exact hdvd
  exact pow_succ_padicValNat_not_dvd (Nat.ne_of_gt hb) hsucc

/-- The prime is coprime to the stripped modulus at every positive
radix (`p ∤ h` restated via `Nat.Prime.coprime_iff_not_dvd`). -/
theorem coprime_strippedRadix {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    Nat.Coprime p (strippedRadix p b) :=
  hp.coprime_iff_not_dvd.mpr (not_dvd_strippedRadix hp hb)

/-- The phase count `φ h` is positive at every positive radix, since
`h > 0` and `Nat.totient_pos`. -/
theorem phaseRadixAt_pos {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    0 < phaseRadixAt p b :=
  Nat.totient_pos.mpr (strippedRadix_pos hp hb)

/-- The phase count `φ h` is at most the stripped modulus `h`
(`Nat.totient_le`), hence at most the radix `b`. -/
theorem phaseRadixAt_le_strippedRadix (p b : ℕ) :
    phaseRadixAt p b ≤ strippedRadix p b :=
  Nat.totient_le _

/-- Main specification: at every prime `p`, the phase radix
`phaseRadixAt p` satisfies `PhaseRadixSpec` (positive and `≤ b` at
every positive radix `b`).  This is the input `largeRadixProd` needs
for the chapter-03 local tile of at most `b` phase coordinates per
clock digit of radix `b`. -/
theorem phaseRadixAt_spec {p : ℕ} (hp : p.Prime) :
    PhaseRadixSpec (phaseRadixAt p) := by
  intro b hb
  refine ⟨phaseRadixAt_pos hp hb, ?_⟩
  exact le_trans (phaseRadixAt_le_strippedRadix p b) (strippedRadix_le p b)

/-- Package of the chapter-03 decomposition at prime `p` and positive
radix `b`: `b = h * p^e` with `0 < h`, `Nat.Coprime p h`, and the phase
count `0 < φ h ≤ h ≤ b`. -/
theorem phaseRadix_package {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    b = strippedRadix p b * p ^ padicValNat p b ∧
      0 < strippedRadix p b ∧
      Nat.Coprime p (strippedRadix p b) ∧
      0 < phaseRadixAt p b ∧ phaseRadixAt p b ≤ strippedRadix p b := by
  refine ⟨eq_stripped_mul_pow p b, strippedRadix_pos hp hb,
    coprime_strippedRadix hp hb, phaseRadixAt_pos hp hb,
    phaseRadixAt_le_strippedRadix p b⟩

/-- Clock-length phase-coordinate count (chapter 03 §2/N1): a sum node
has two clock digits of radix `b` (the pair count `b * b`) and
`phaseRadixAt p b = φ h` phase coordinates, so the local tile has
`b * b * φ h` entries, positive and at most `b * b * b`. -/
theorem phase_clock_tile_pos_and_le {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    0 < b * b * phaseRadixAt p b ∧ b * b * phaseRadixAt p b ≤ b * b * b := by
  obtain ⟨-, hh⟩ := phaseRadixAt_spec hp b hb
  refine ⟨Nat.mul_pos (Nat.mul_pos hb hb) (phaseRadixAt_pos hp hb), ?_⟩
  exact Nat.mul_le_mul_left _ hh

#print axioms eq_stripped_mul_pow
#print axioms strippedRadix_pos
#print axioms not_dvd_strippedRadix
#print axioms coprime_strippedRadix
#print axioms phaseRadixAt_spec
#print axioms phaseRadix_package
#print axioms phase_clock_tile_pos_and_le

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
