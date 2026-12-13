/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeThinInput
import AdaptiveNativeThinFinishRows
import AdaptiveNativeThinForwardRows

namespace AdaptiveTape.NativeFourier.ThinRun.Exit
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code
open NativeGood
open NativeLiveFrame.Radices

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512

local instance instCasePrime (v : Case) : Fact v.p.Prime :=
  ⟨(modulus_spec v.parameter v.i).1⟩

/-- The real repaired `z` bank of a case. -/
def z (v : Case) :=
  (v.batch.six ((physicalPlan v.H v.i).generated.setup (modulus_spec v.parameter v.i).2)
    (physicalPlan v.H v.i).size (xx v)).z

/-- The real repaired `fz` bank of a case. -/
def fz (v : Case) :=
  (v.batch.six ((physicalPlan v.H v.i).generated.setup (modulus_spec v.parameter v.i).2)
    (physicalPlan v.H v.i).size (xx v)).fz

private theorem case_prime_fact (v : Case) : Fact v.p.Prime :=
  ⟨(modulus_spec v.parameter v.i).1⟩

private theorem case_prime_gt (v : Case) : 2 < v.p :=
  (modulus_spec v.parameter v.i).2

private theorem case_prime_le (v : Case) : v.p ≤ v.batch.m + 2 :=
  physical_prime v.H v.i

/-- The deposit target is exactly the pair of repaired banks. -/
theorem target_eq (v : Case) :
    Case.target v = (residueBuffer (z v), residueBuffer (fz v)) := by
  haveI : Fact v.p.Prime := case_prime_fact v
  have hs : v.p ≤ v.batch.m + 2 := case_prime_le v
  have hgt : 2 < v.p := case_prime_gt v
  show Plan.repaired (physicalPlan v.H) v.i = _
  unfold Plan.repaired Plan.predict Plan.input z fz
  exact Batch.solveBanks_eq v.batch (physicalPlan v.H v.i).size
    (physicalPlan v.H v.i).generated hgt hs (xx v)

/-- The spatial residue list of the repaired banks. -/
def repairedList (v : Case) : List AstraSolve.Checks :=
  List.ofFn fun u : Fin v.count =>
    (residueBuffer (v.batch.spatial (physicalPlan v.H v.i).size (z v)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2),
     residueBuffer (v.batch.spatial (physicalPlan v.H v.i).size (fz v)
        (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2))

/-- The deposit output records are the spatial residue pairs of
`z`/`fz`, via `after_leave` and `slim_exact`. -/
theorem deposit_records (v : Case) :
    records v.batch
        (v.batch.deposit v.p (after v.H v.i true (indices v.H v.i true))) =
      repairedList v := by
  haveI : Fact v.p.Prime := case_prime_fact v
  have hs : v.p ≤ v.batch.m + 2 := case_prime_le v
  have hgt : 2 < v.p := case_prime_gt v
  rw [after_leave]
  unfold records repairedList
  apply congrArg List.ofFn
  funext u
  have h := Batch.slim_exact v.batch (physicalPlan v.H v.i).size
    (physicalPlan v.H v.i).generated hgt hs (xx v)
    (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  exact h

#print axioms target_eq
#print axioms deposit_records

end
end AdaptiveTape.NativeFourier.ThinRun.Exit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
