/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RecordSeed
import Submission.TightCorner.RecordSignPatterns
import Submission.TightCorner.Parameters

/-!
Coordinatewise product-probability wrapper for the generator/witness/residual roles
used in the projected-residual argument.  It isolates seed counting from the separate
matroid proof that the role sets are fixed before the relevant mask bits are exposed.
-/
namespace TightCorner

open OAI.MatroidProphet MeasureTheory

noncomputable section

/-- Local D-bit event in the exact record seed. -/
def roleD (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalDTranspose x).1 < 131

/-- Local C-bit event in the exact record seed. -/
def roleC (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalCTranspose x).1 < 31840

/-- The local condition assigned to a generator, witness, residual, or unused label. -/
def recordRoleConstraint {n : ℕ} (J Z R : Finset (Fin n))
    (e : Fin n) (x : RecordLocalSeed) : Prop :=
  if e ∈ J then roleD x
  else if e ∈ Z then ¬ roleD x ∧ ¬ roleC x
  else if e ∈ R.filter (fun e => e ∉ J) then roleD x ∨ roleC x
  else True

end
end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
