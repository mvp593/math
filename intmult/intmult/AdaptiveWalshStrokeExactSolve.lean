/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCorrection

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private exactFraction exactFraction_spec solveLegWithImage rho from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 380000
variable {k h : ℕ}

def moments (x : WalshGeneratedBank k h) (a : Addr (WalshGeneratedAxes k) h) (l : Check k) :=
  (walshConversionPlan (WalshGeneratedAxes k) (walshRepairChecks k)).applyAt h
    (walshMomentBank (walshRepairChecks k) (rho k) x) l a

theorem solve_read (x px : WalshGeneratedBank k h) (a : Addr (WalshGeneratedAxes k) h)
    (l : Check k) (r : Bool) :
    solveLegWithImage r x px l a = StrokeKernel.read (walshGeneratedNodeSign a) r l (moments px a) (moments x a) := by
  let f (u : WalshGeneratedBank k h) := exactFraction ∘ moments u a
  have dec := (generatedWalshCorrectionFromChecks_correct k (walshGeneratedNodeSign a) (f px) (f x)
    (fun _ => (exactFraction_spec _).2) (fun _ => (exactFraction_spec _).2)).2.2
  let out := walshGeneratedNodeSolveWithImage x px a
  let C := correction (k := k) (walshGeneratedNodeSign a)
  change (out.1.map hermiteFractionValue,out.2.map hermiteFractionValue) =
    (List.ofFn (C (hermiteFractionValue ∘ f px,hermiteFractionValue ∘ f x)).1,
     List.ofFn (C (hermiteFractionValue ∘ f px,hermiteFractionValue ∘ f x)).2) at dec
  have eq (u : WalshGeneratedBank k h) : hermiteFractionValue ∘ f u = moments u a :=
    funext fun _ => (exactFraction_spec _).1
  rw [eq,eq] at dec
  let ans := C (moments px a,moments x a)
  change ((if r then out.2 else out.1).map hermiteFractionValue).getD l.val 0 =
    if r then ans.2 l else ans.1 l
  have hd (g : Check k → ℚ) : (List.ofFn g).getD l.val 0 = g l := by simp [l.isLt]
  cases r
  · exact (congrArg (fun z : List ℚ => z.getD l.val 0) (Prod.mk.inj dec).1).trans (hd _)
  · exact (congrArg (fun z : List ℚ => z.getD l.val 0) (Prod.mk.inj dec).2).trans (hd _)

variable {p : Parent}

theorem cell_component (x px : p.Bank) (a : Place p) (l : Check p.k) (part r : Bool) :
    component part (correctionCell (checks px) (checks x) r a l) =
      (solveLegWithImage r (spatial part x a) (spatial part px a) l a.2.1 : ℝ) := by
  rw [solve_read]
  cases part <;> rfl

#print axioms cell_component
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
