/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyLead
import AdaptiveNativePolyShift
import AdaptiveNativePolyLoop
import AdaptiveNativePolyAt
import AdaptiveNativePolySub
import AdaptiveNativePolyRange
import AdaptiveNativeMatrixDiv
import AdaptiveNativePolyQuot

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
abbrev Row := List Tally
variable {p : ℕ} [Fact p.Prime]

def enc (n : ℕ) (f : (ZMod p)[X]) : Row :=
  List.ofFn (fun i : Fin n => tally (f.coeff i.val).val)

def lcT (r : Row) := atT (r,leadT r)

def active (q : Tally × Row × Row) : Bool :=
  decide (0 < q.1.length ∧ q.2.1.length = q.2.2.length ∧ (leadT q.2.1).length ≤ (leadT q.2.2).length)

def diffT (g r : Row) := subTally (leadT r,leadT g)

def nextRow (q : Tally × Row × Row) : Row :=
  if active q then zipStep ((q.1,lcT q.2.2),q.2.2,shiftT (diffT q.2.1 q.2.2,q.2.1))
  else q.2.2

#print axioms nextRow
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
