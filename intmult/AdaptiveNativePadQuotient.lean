/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula
import AdaptiveNativeLargeRadix

/-!
# Adaptive native pad quotient (completion-proof chapters 03–04)

For `m ≥ 2`, `g ≤ m ^ 10`, `a > 0` with `a ∣ (g !) ^ (3 * n)`, and
`n ≤ R ^ 12` where `R = 2 ^ (d * (6 * d))`, `d = Nat.clog 2 m`
(`largeR m`), the spectator quotient

  `spectator = (m ^ 10)! ^ (3 * R ^ 12) / a`

is positive, satisfies `spectator * a = (m ^ 10)! ^ (3 * R ^ 12)`, and
its binary bit length `Nat.clog 2 spectator` is at most that of the
total `(m ^ 10)! ^ (3 * R ^ 12)`.

Proof: `a ∣ (g !) ^ (3 * n)`, `g ! ∣ (m ^ 10)!` since `g ≤ m ^ 10`
(`Nat.factorial_dvd_factorial`), hence `(g !) ^ (3 * n) ∣
((m ^ 10)!) ^ (3 * n)`, and `3 * n ≤ 3 * R ^ 12` gives
`((m ^ 10)!) ^ (3 * n) ∣ ((m ^ 10)!) ^ (3 * R ^ 12)`; so `a` divides the
total and the quotient identities follow.  No downstream or WalshVisit
imports are used.
-/

namespace AdaptiveTape.NativeLarge

/-- The spectator pad quotient `(m ^ 10)! ^ (3 * R ^ 12) / a`, where
`R = largeR m`. -/
def padSpectator (m a : ℕ) : ℕ :=
  Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) / a

/-- **Divisibility of the total.** For `g ≤ m ^ 10`, `n ≤ R ^ 12` with
`R = largeR m`, and `a ∣ (g !) ^ (3 * n)`, we have
`a ∣ (m ^ 10)! ^ (3 * R ^ 12)`.  The hypothesis `2 ≤ m` is not needed
for this step but is kept to match the padded-frame regime. -/
theorem pad_dvd_total {m g n a : ℕ} (_hm : 2 ≤ m) (hg : g ≤ m ^ 10)
    (hn : n ≤ (largeR m) ^ 12)
    (ha : a ∣ Nat.factorial g ^ (3 * n)) :
    a ∣ Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) := by
  -- `g ! ∣ (m ^ 10)!` and raising to the power `3 * n` preserves this.
  have hfact : Nat.factorial g ∣ Nat.factorial (m ^ 10) :=
    Nat.factorial_dvd_factorial hg
  obtain ⟨c, hc⟩ := hfact
  have hpowfact : Nat.factorial g ^ (3 * n) ∣ Nat.factorial (m ^ 10) ^ (3 * n) := by
    refine ⟨c ^ (3 * n), ?_⟩
    rw [hc, mul_pow]
  -- Raising the exponent from `3 * n` to `3 * R ^ 12` preserves divisibility.
  have hexp : 3 * n ≤ 3 * (largeR m) ^ 12 := by
    exact Nat.mul_le_mul_left 3 hn
  have hpowexp : Nat.factorial (m ^ 10) ^ (3 * n) ∣
      Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) :=
    pow_dvd_pow _ hexp
  exact dvd_trans (dvd_trans ha hpowfact) hpowexp

/-- **Pad quotient package.** For `m ≥ 2`, `g ≤ m ^ 10`, `a > 0` with
`a ∣ (g !) ^ (3 * n)`, and `n ≤ R ^ 12` with `R = largeR m`, the
spectator `(m ^ 10)! ^ (3 * R ^ 12) / a` is positive, multiplied by `a`
it gives back the total `(m ^ 10)! ^ (3 * R ^ 12)`, and its binary bit
length `Nat.clog 2` does not exceed that of the total. -/
theorem padSpectator_pos_mul_clog {m g n a : ℕ} (hm : 2 ≤ m) (hg : g ≤ m ^ 10)
    (hn : n ≤ (largeR m) ^ 12)
    (ha_pos : 0 < a) (ha : a ∣ Nat.factorial g ^ (3 * n)) :
    0 < padSpectator m a ∧
    padSpectator m a * a = Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) ∧
    Nat.clog 2 (padSpectator m a) ≤
      Nat.clog 2 (Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12)) := by
  have hdvd : a ∣ Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) :=
    pad_dvd_total hm hg hn ha
  have htotal_pos : 0 < Nat.factorial (m ^ 10) ^ (3 * (largeR m) ^ 12) := by
    apply pow_pos
    exact Nat.factorial_pos _
  refine ⟨?_, ?_, ?_⟩
  · -- Positivity: `a ≤ total` since `a ∣ total` and `total > 0`.
    exact Nat.div_pos (Nat.le_of_dvd htotal_pos hdvd) ha_pos
  · -- `spectator * a = total` by exact division.
    exact Nat.div_mul_cancel hdvd
  · -- Bit length: `spectator ≤ total`, and `Nat.clog 2` is monotone.
    exact Nat.clog_mono_right 2 (Nat.div_le_self _ _)

#print axioms padSpectator
#print axioms pad_dvd_total
#print axioms padSpectator_pos_mul_clog

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
