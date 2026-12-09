/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission
import TightCorner.ScalarCertificate

/-! Final theorem and exact-fraction checks. -/

open OAI.MatroidProphet

universe u

#check (oneSample_matroid_prophet_improved.{u} : OneSampleAt.{u} (TightCorner.improvedRatio : ℝ))
#check (TightCorner.improvedRatio_eq :
  TightCorner.improvedRatio = TightCorner.recordRatio * (262142 / 262121))
#check (TightCorner.previousRatio_lt_improvedRatio :
  TightCorner.recordRatio * (262136 / 262121) < TightCorner.improvedRatio)
#check (TightCorner.recordRatio_lt_improvedRatio : TightCorner.recordRatio < TightCorner.improvedRatio)
#check (oneSample_matroid_prophet_record.{u} : OneSampleAt.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAt_forget_seed_spec oneSample_matroid_prophet_record.{u} :
  OneSampleAtAnySeed.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAtAnySeed_upstream.{u} :
  OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u})
#check (TightCorner.coeff_eq_recordRatio : TightCorner.coeff TightCorner.B = TightCorner.recordRatio)
#print axioms Race.bound
#print axioms not_bound_of_one_lt

run_cmd
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Race.bound, ``oneSample_matroid_prophet_improved,
      ``TightCorner.recordRatio_lt_improvedRatio, ``TightCorner.previousRatio_lt_improvedRatio,
      ``TightCorner.improvedRatio_eq, ``oneSampleAtAnySeed_upstream,
      ``TightCorner.exact_scalar_certificate, ``not_bound_of_one_lt] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms in {decl}: {axioms}"
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
