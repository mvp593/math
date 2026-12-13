/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBoundedAddressRow
import AdaptiveWalshColumnPeak

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- The same rectangular transpose can be executed by the bounded column sweep.
This costs one pass per address rather than per row; its arena is independent
of either count except through the resident input volume. -/
theorem walshReblock_columnPeak :
    let I := {p : Tally × List WalshMomentSlice // ∀ row ∈ p.2, row.length = p.1.length}
    BoundedTask (fun p : I => 4 * (p.val.1.length + 1) * (size p.val + 1))
      (fun p => 2 * (size p.val + 3))
      (fun p => send p.val) (fun p => send (walshReblock p.val.1.length p.val.2)) := by
  intro I
  exact (columnSweep_peak.on (fun p : I => p)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by rw [columnSweep_eq_rectReblock _ p.property,
      rectReblock_eq_map _ p.property, walshReblock_eq_map _ p.property])

#print axioms walshReblock_columnPeak
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
