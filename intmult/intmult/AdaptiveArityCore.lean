/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace AdaptiveTape

def interchangeExponent (b w : ℕ) : ℕ :=
  (Nat.log 2 (2 + w)).sqrt / 2 ^ b

def interchangeArity (b w : ℕ) : ℕ :=
  1 + 2 ^ interchangeExponent b w

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
