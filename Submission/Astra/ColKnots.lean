/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum
import Submission.CatalanMeasure.GenD.Signed.LogEval

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed

def knotCheck (i : ℤ) : Bool :=
  let t : ℚ := i / 256
  if i = 0 then decide (0 ≤ grid i) else
    match LogEval.logQ 2 |t| with
    | none => false
    | some (v,e) => decide (t*v + |t| * e ≤ (grid i : ℚ)/1000000)

theorem knots : ∀ j : ℕ, j < 513 → knotCheck ((j:ℤ)-256) = true := by decide +kernel

#print axioms knots
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
