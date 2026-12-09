/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.LinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Default fields in tagged rectangle records -/

namespace AdaptiveDFT.PlannerBlankRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (pair tabulate)
noncomputable section

/-- Construct the unused field of a tagged rectangle record in the
verifier's typed RAM. Empty tape fields need no element construction. -/
def make {s : Ty} : (t : Ty) → Prog false s t
  | .w => .atom (.lit 0)
  | .c paint => .atom (.cz paint)
  | .p u v => .fork (make u) (make v)
  | .a u => .tab (.atom (.lit 0)) (make u)

def work : Ty → ℕ
  | .w => 1
  | .c _ => 1
  | .p u v => work u+work v+1
  | .a _ => 5

theorem make_ok {s : Ty} (t : Ty) (x : s.T) : (run (make t) x).OK t.blank (work t) 0 := by
  induction t generalizing s with
  | w => exact Bill.word_ok (Nat.le_refl _)
  | c paint => exact Bill.one_ok 0 0
  | p u v ha hb =>
    exact (pair (ha x) (hb x)).mono (by simp [work]; omega) le_rfl
  | a u _ =>
    have hz : (run (.atom (.lit 0) : Prog false s w) x).OK 0 1 0 := Bill.word_ok le_rfl
    have h := tabulate (.atom (.lit 0)) (make u) x 0 1 0 0 (fun _ => u.blank) le_rfl hz
      (fun i hi => (Nat.not_lt_zero _ hi).elim)
    have he : Tape.tab 0 (fun _ => u.blank) = Tape.empty u.T := by
      apply Tape.ext_look (by rfl) u.blank
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    rw [he] at h
    exact h

end
end AdaptiveDFT.PlannerBlankRAM
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
