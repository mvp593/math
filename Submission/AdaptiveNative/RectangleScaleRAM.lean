/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.MiddleGaugeReadoutRAM
import Submission.AdaptiveNative.LinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Common scalar normalization of the physical rectangles -/

namespace AdaptiveDFT.RectangleScaleRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
noncomputable section

/-- Divide the unnormalized paired kernel by the size of one active half. -/
def compile : Prog false (p w w) sc :=
  .comp (.atom (.int .mul)) (.comp MiddleGaugeReadoutRAM.twoPower (.atom .inv))

theorem compile_ok (d f : ℕ) :
    (run compile (d,f)).OK (((2:ℂ)^(d*f))⁻¹) (15*(d*f+1)+4) (d*f) := by
  let n := d*f
  have hmul : (run (.atom (.int .mul) : Prog false (p w w) w) (d,f)).OK n 1 n := Bill.word_ok le_rfl
  have hp := MiddleGaugeReadoutRAM.twoPower_ok n n le_rfl
  have hpow : (2:ℂ)^n≠0 := pow_ne_zero _ (by norm_num)
  have hi : (run (.atom .inv : Prog false sc sc) ((2:ℂ)^n)).OK (((2:ℂ)^n)⁻¹) 1 n :=
    ⟨rfl,le_rfl,Nat.zero_le _,hpow⟩
  have h := LinearAuxiliaryMatrixRAM.seq hmul (LinearAuxiliaryMatrixRAM.seq hp hi)
  exact h.mono (by unfold n; omega) le_rfl

end
end AdaptiveDFT.RectangleScaleRAM

#print axioms AdaptiveDFT.RectangleScaleRAM.compile_ok
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
