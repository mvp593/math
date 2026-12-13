/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLivePrice

namespace AdaptiveTape.NativeLiveFrame.Entry
open InterchangeFrameExec InterchangeStepLedger
noncomputable section
variable {cutoff : ℕ}

/-- Arity-only setup allowance. The parameter is chosen *after* fixing the
polynomial degree of the setup, so it can majorize that degree as well as
satisfying the ledger's exponential budget. -/
def multiplier (parameter n : ℕ) : ℕ :=
  let d := Nat.clog 2 (interchangeArity parameter n)
  (2 ^ (d * (6 * d))) ^ parameter

theorem multiplier_pos (parameter n : ℕ) : 1 ≤ multiplier parameter n := by
  unfold multiplier; dsimp only; exact Nat.pow_pos Nat.one_le_two_pow

def allowance (parameter : ℕ) (i : WidePacket cutoff) :=
  scale parameter i 100000 * multiplier parameter i.val.n

theorem scale_le_allowance (parameter : ℕ) (i : WidePacket cutoff) :
    scale parameter i 100000 ≤ allowance parameter i :=
  Nat.le_mul_of_pos_right _ (multiplier_pos _ _)

theorem vol_le_allowance (parameter : ℕ) (i : WidePacket cutoff) :
    packetVolume i.1 + 1 ≤ allowance parameter i :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) (scale_le_allowance parameter i)

theorem allowance_pos (parameter : ℕ) (i : WidePacket cutoff) : 1 ≤ allowance parameter i :=
  le_trans (Nat.succ_pos _) (vol_le_allowance parameter i)

#print axioms scale_le_allowance
#print axioms vol_le_allowance
end
end AdaptiveTape.NativeLiveFrame.Entry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
