import TightCorner.ChenFixedVector
import TightCorner.ScalarCertificate

/-! Source-only final theorem and dependency audit. Run with
`MATROID_CHECK_RSS_MB=8192 MATROID_CHECK_TIMEOUT=195 python3 check-linked.py TightCorner.RecordAudit`. -/

open OAI.MatroidProphet

universe u

#check (oneSample_matroid_prophet_record.{u} : OneSampleAt.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAt_forget_seed_spec oneSample_matroid_prophet_record.{u} :
  OneSampleAtAnySeed.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAtAnySeed_upstream.{u} :
  OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u})
#check (TightCorner.coeff_eq_recordRatio : TightCorner.coeff TightCorner.B = TightCorner.recordRatio)
#print OneSampleAt

run_cmd
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``oneSample_matroid_prophet_record, ``oneSampleAtAnySeed_upstream,
      ``TightCorner.exact_scalar_certificate] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms in {decl}: {axioms}"
