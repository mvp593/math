/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColDefs
import Submission.Astra.LiftTilt

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI TerminalC CapFields CapSourceData CompletedGas UnsignedInstance
  Measure270 T4Instance T4LeafDefs AnchorE2 OAI.InternalCatalan Astra.Tri
noncomputable section

private theorem three (u : ℕ → ℝ) (a b c : ℤ) (d : ℕ) :
    barrierInner u (trialSeqOf [a,b,c] d) =
    u 1 * ((a:ℝ) / d) + u 2 * ((b:ℝ) / d) / 2 + u 3 * ((c:ℝ) / d) / 3 := by
  rw [barrierInner_trial]
  norm_num [Finset.sum_range_succ, List.getD]

/-- The cubic tilt costs no more for the compensated anchor: the cross term is negative. -/
theorem shifted_tilt (ι : Mode) (τ : ℝ) (ht : 0 ≤ τ) :
    2 * barrierInner (fun k => aT capSource 0 k + (updatedA k + τ * da1S k)) (da ι) +
    barrierInner (fun k => aV capSource 0 k + (updatedV k + τ * dv1S k)) (dv ι) +
    barrierTrialNormSq (da ι) + barrierTrialNormSq (dv ι) / 2 ≤ offset ι τ := by
  refine le_trans ?_ (tilt_cost ι τ ht)
  simp only [da,dv,three,a_eq,v_eq,unscale]
  rw [show deltaA 1 = ((18534700588247480104193137711712:ℤ):ℝ) / ((2^120:ℕ):ℝ) by rfl,
      show deltaA 2 = ((22074085735727727465357861349552:ℤ):ℝ) / ((2^120:ℕ):ℝ) by rfl,
      show deltaA 3 = ((1812707575846181756384767723872:ℤ):ℝ) / ((2^120:ℕ):ℝ) by rfl,
      show trialSeqOf colMove (2^40) 1 = ((-43980465:ℤ):ℝ) / ((2^40:ℕ):ℝ) by rfl,
      show trialSeqOf colMove (2^40) 2 = ((-87960930:ℤ):ℝ) / ((2^40:ℕ):ℝ) by rfl,
      show trialSeqOf colMove (2^40) 3 = ((93519957:ℤ):ℝ) / ((2^40:ℕ):ℝ) by rfl]
  cases ι <;> norm_num [D] <;> linarith only

#print axioms shifted_tilt
end
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
