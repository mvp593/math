/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Size

namespace IntegerFactoring

/-- A determinant gap and the entry envelope give one common bit bound
for the integral index and, with an extra dimension factor, the inverse. -/
def minorIndexBits (dimension entryBits gapBits : Nat) : Nat :=
  dimension * (dimension.size + entryBits) + gapBits

/-- Choose a dyadic entry and right-hand-side tolerance from binary bounds
on the inverse row sums, coordinate sizes, and dimension. -/
def minorObservationPrecision (inverseBits coordinateBits dimensionBits toleranceBits : Nat) : Nat :=
  inverseBits + (dimensionBits + coordinateBits) + 2 + toleranceBits

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
