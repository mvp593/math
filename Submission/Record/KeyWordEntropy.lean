/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.QuadraticBandCounting
import Submission.Record.Parameters

namespace OAI.QuantitativeVanDerWaerden

/-- The actual affine-progression key-word family satisfies the exact
`8 log q + O(D log k)` entropy estimate required by the run argument.
The proof combines the checked quartic band count with the source mesh-label
bound; only the prime-power logarithmic estimate remains an input. -/
theorem log_affineProgressionPerturbationKeyWords_le
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    [NeZero (q ^ D)] (hk : 3 ≤ k) (hDpos : 1 ≤ D) (hDk : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4)
    (hNpos : 0 < ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card)
    {η : ℝ}
    (hqLog : Real.log q ≤ (4194303967198445607 / 33554432000000000000 + η) * (k : ℝ) ^
      (1677721601 / 3355443200 : ℝ) * Real.log k) :
    Real.log (((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card : ℝ) ≤
      (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
        120 * D * Real.log k := by
  apply log_qpow_eight_count_bound hk hDpos hNpos ?_ hqLog
  exact card_affineProgressionPerturbationKeyWords_le_qpow_eight
    mesh hq (q := q) (D := D) (dilation := dilation) (k := k) hk hDk hlabel

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
