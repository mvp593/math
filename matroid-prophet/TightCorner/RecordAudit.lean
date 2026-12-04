import Submission
import TightCorner.ScalarCertificate

/-! Final theorem and exact-fraction checks. -/

open OAI.MatroidProphet

universe u

#check (oneSample_matroid_prophet_record.{u} : OneSampleAt.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAt_forget_seed_spec oneSample_matroid_prophet_record.{u} :
  OneSampleAtAnySeed.{u} (TightCorner.recordRatio : ℝ))
#check (oneSampleAtAnySeed_upstream.{u} :
  OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u})
#check (TightCorner.coeff_eq_recordRatio : TightCorner.coeff TightCorner.B = TightCorner.recordRatio)
#print axioms oneSample_matroid_prophet_record
#print axioms Race.bound
#print axioms not_bound_of_one_lt
