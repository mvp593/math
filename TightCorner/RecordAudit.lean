/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.ChenFixedVector
import TightCorner.ScalarCertificate

/-! Source-only final theorem and dependency audit. Run with
`MATROID_CHECK_RSS_MB=8192 MATROID_CHECK_TIMEOUT=175 python3 check-linked.py TightCorner.RecordAudit`. -/

open OAI.MatroidProphet

universe u

#check (oneSample_matroid_prophet_improved.{u} : OneSampleAt.{u} (TightCorner.improvedRatio : ℝ))
#check (oneSampleAt_forget_seed_spec oneSample_matroid_prophet_improved.{u} :
  OneSampleAtAnySeed.{u} (TightCorner.improvedRatio : ℝ))
#check (TightCorner.recordRatio_lt_exactImprovedRatio :
  TightCorner.recordRatio < TightCorner.exactImprovedRatio)
#check (TightCorner.improvedRatio_le_exactImprovedRatio :
  TightCorner.improvedRatio ≤ TightCorner.exactImprovedRatio)
#check (TightCorner.previousRatio_lt_improvedRatio :
  (516330611351 : ℚ) / 1000000000000000000000 < TightCorner.improvedRatio)
#check (oneSampleAt_forget_seed_spec oneSample_matroid_prophet_improved.{u} :
  OneSampleAtAnySeed.{u} (TightCorner.improvedRatio : ℝ))
#check (oneSampleAtAnySeed_upstream.{u} :
  OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u})
#check (TightCorner.coeff_eq_recordRatio : TightCorner.coeff TightCorner.B = TightCorner.recordRatio)
#print OneSampleAt

run_cmd
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``oneSample_matroid_prophet_improved,
      ``TightCorner.improvedRatio_le_exactImprovedRatio, ``TightCorner.previousRatio_lt_improvedRatio,
      ``TightCorner.recordRatio_lt_exactImprovedRatio,
      ``oneSampleAtAnySeed_upstream, ``TightCorner.exact_scalar_certificate] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms in {decl}: {axioms}"
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
