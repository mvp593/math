/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankMajor

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
noncomputable section
set_option maxHeartbeats 320000

def ceilingAt (k : ℕ) (R B : ℝ) (r l : ℕ) := R^r * reserve k ^ l * B

structure Room (k : ℕ) (R B z D T : ℝ) : Prop where
  spatial : 1 ≤ R
  base : 1 ≤ B
  floor : 1/(2:ℝ)^(60*k) ≤ z
  small : D ≤ (2:ℝ)^(16*k)
  tiny : T ≤ 1
  input : ceilingAt k R B 6 80 ≤ D
  error : ceilingAt k R z 6 80 ≤ T
  static : R ^ 6 * reserve k ^ 80 ≤ (2:ℝ)^(2*k)

namespace Room
variable {k r l : ℕ} {R B z D T x : ℝ}

theorem seed (a : Room k R B z D T) : Major k R z (1/(2:ℝ)^(60*k)) 0 0 :=
  Major.start k a.spatial (by positivity) a.floor

theorem saved (a : Room k R B z D T) : Major k R B B 0 0 :=
  Major.start k a.spatial (zero_le_one.trans a.base) le_rfl

theorem one (a : Room k R B z D T) : Major k R B 1 0 0 := Major.start k a.spatial zero_le_one a.base

theorem cap (a : Room k R B z D T) (h : Major k R B x r l) (u : r ≤ 6) (v : l ≤ 80) : x ≤ D :=
  (h.grow u v).le.trans a.input

theorem tol (a : Room k R B z D T) (h : Major k R z x r l) (u : r ≤ 6) (v : l ≤ 80) : x ≤ T :=
  (h.grow u v).le.trans a.error

theorem reset (a : Room k R B z D T) (h : Major k R z x r l) (u : r ≤ 6) (v : l ≤ 80) :
    Major k R B x 0 0 := a.one.smaller h.nn ((a.tol h u v).trans a.tiny)

theorem atScale (a : Room k R B z D T) (r l : ℕ) :
    Major k R B (ceilingAt k R B r l) r l := by
  have h := a.saved.grow (Nat.zero_le r) (Nat.zero_le l)
  exact ⟨h.spatial,h.base,h.nn.trans h.le,le_rfl⟩

#print axioms reset
#print axioms atScale
end Room
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
