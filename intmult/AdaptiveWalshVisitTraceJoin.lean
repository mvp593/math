/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTrace
import AdaptiveWalshVisitConversion

/-! Join the eight actual `Parent.jobs` blocks of `p.trace`, in trace order.

Each block is given its own arbitrary programs and its own arbitrary
initial bank.  No chaining of banks between blocks is claimed (the
adjustment between calls may change the bank); what is proved is the
exact site order (`Parent.Ordered`), the exact length, and the exact
additive decomposition of mapped sums, which is the bookkeeping a
`Node.Step` consumer needs to add the eight block times. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open WalshGeneratedPhysical AdaptiveWalshPhysicalRate
noncomputable section
variable (p : Parent)

/-- The eight actual job blocks of `p.trace`, in exact trace order:
predictor `input`, the four serial check blocks `checkPX`, `checkX`,
`inverseZ`, `inverseFZ`, then predictors `px`, `ppx`, `z`.  Every block
`p.jobs prog vs x` carries its own programs `prog` and initial bank `x`. -/
def traceJobs
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) : List Job :=
  p.jobs progIn (p.predictorVisits .input) xIn ++
    (p.jobs progCPX (p.serialChecks .checkPX) xCPX ++
      p.jobs progCX (p.serialChecks .checkX) xCX ++
      p.jobs progIZ (p.serialChecks .inverseZ) xIZ ++
      p.jobs progIFZ (p.serialChecks .inverseFZ) xIFZ) ++
    p.jobs progPX (p.predictorVisits .px) xPX ++
    p.jobs progPPX (p.predictorVisits .ppx) xPPX ++
    p.jobs progZ (p.predictorVisits .z) xZ

/-- Membership in the joined list is membership in one of the eight blocks. -/
theorem mem_traceJobs
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) {j : Job} :
    j ∈ p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
        xIn xCPX xCX xIZ xIFZ xPX xPPX xZ ↔
      j ∈ p.jobs progIn (p.predictorVisits .input) xIn ∨
      j ∈ p.jobs progCPX (p.serialChecks .checkPX) xCPX ∨
      j ∈ p.jobs progCX (p.serialChecks .checkX) xCX ∨
      j ∈ p.jobs progIZ (p.serialChecks .inverseZ) xIZ ∨
      j ∈ p.jobs progIFZ (p.serialChecks .inverseFZ) xIFZ ∨
      j ∈ p.jobs progPX (p.predictorVisits .px) xPX ∨
      j ∈ p.jobs progPPX (p.predictorVisits .ppx) xPPX ∨
      j ∈ p.jobs progZ (p.predictorVisits .z) xZ := by
  simp [traceJobs, List.mem_append]

/-- The joined actual jobs are `Parent.Ordered`: their sites are exactly
`p.trace.map p.site`, in order, with source, axis, role and repeats. -/
theorem traceJobs_ordered
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) :
    p.Ordered (p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ) := by
  unfold Ordered traceJobs trace
  simp only [List.map_append]
  rw [p.jobs_visits progIn, p.jobs_visits progCPX, p.jobs_visits progCX,
    p.jobs_visits progIZ, p.jobs_visits progIFZ, p.jobs_visits progPX,
    p.jobs_visits progPPX, p.jobs_visits progZ, List.append_assoc]

/-- Length of the joined list: the sum of the eight visit-block lengths,
each `p.jobs` contributing exactly its visit list's length. -/
theorem traceJobs_length_blocks
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) :
    (p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).length =
      (p.predictorVisits .input).length + (p.serialChecks .checkPX).length +
      (p.serialChecks .checkX).length + (p.serialChecks .inverseZ).length +
      (p.serialChecks .inverseFZ).length + (p.predictorVisits .px).length +
      (p.predictorVisits .ppx).length + (p.predictorVisits .z).length := by
  have hlen : ∀ (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank),
      (p.jobs prog vs x).length = vs.length := by
    intro prog vs x
    have h := congrArg List.length (p.jobs_visits prog vs x)
    simpa using h
  simp [traceJobs, List.length_append, hlen, add_assoc]

/-- Length of the joined list is exactly the length of `p.trace`. -/
theorem traceJobs_length
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) :
    (p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).length = p.trace.length := by
  rw [p.traceJobs_length_blocks]
  simp [trace, List.length_append, add_assoc]

/-- Mapped sums over the joined list split as the sum of the eight block
sums.  Instantiating `f` with a per-job time (e.g. the `Node.Step` tick
function `fun j => j.node.ticks M`) gives the additive time over all
eight blocks with coefficient `1`; no bank chaining is used. -/
theorem traceJobs_sum_map
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) (f : Job → ℕ) :
    ((p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).map f).sum =
      ((p.jobs progIn (p.predictorVisits .input) xIn).map f).sum +
      ((p.jobs progCPX (p.serialChecks .checkPX) xCPX).map f).sum +
      ((p.jobs progCX (p.serialChecks .checkX) xCX).map f).sum +
      ((p.jobs progIZ (p.serialChecks .inverseZ) xIZ).map f).sum +
      ((p.jobs progIFZ (p.serialChecks .inverseFZ) xIFZ).map f).sum +
      ((p.jobs progPX (p.predictorVisits .px) xPX).map f).sum +
      ((p.jobs progPPX (p.predictorVisits .ppx) xPPX).map f).sum +
      ((p.jobs progZ (p.predictorVisits .z) xZ).map f).sum := by
  simp [traceJobs, List.map_append, List.sum_append, add_assoc]

/-- A pointwise decomposition `f + g` (e.g. local `overhead` plus recursive
child time, as in `run_visits`) splits over the joined list. -/
theorem traceJobs_sum_map_add
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) (f g : Job → ℕ) :
    ((p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).map (fun j => f j + g j)).sum =
      ((p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
        xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).map f).sum +
      ((p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
        xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).map g).sum :=
  List.sum_map_add

/-- If each block's mapped sum is at most its bound, the joined sum is at
most the sum of the eight bounds: the additive-time packaging for a
`Node.Step` work budget. -/
theorem traceJobs_sum_map_le
    (progIn progCPX progCX progIZ progIFZ progPX progPPX progZ : p.Programs)
    (xIn xCPX xCX xIZ xIFZ xPX xPPX xZ : p.Bank) (f : Job → ℕ)
    (bIn bCPX bCX bIZ bIFZ bPX bPPX bZ : ℕ)
    (hIn : ((p.jobs progIn (p.predictorVisits .input) xIn).map f).sum ≤ bIn)
    (hCPX : ((p.jobs progCPX (p.serialChecks .checkPX) xCPX).map f).sum ≤ bCPX)
    (hCX : ((p.jobs progCX (p.serialChecks .checkX) xCX).map f).sum ≤ bCX)
    (hIZ : ((p.jobs progIZ (p.serialChecks .inverseZ) xIZ).map f).sum ≤ bIZ)
    (hIFZ : ((p.jobs progIFZ (p.serialChecks .inverseFZ) xIFZ).map f).sum ≤ bIFZ)
    (hPX : ((p.jobs progPX (p.predictorVisits .px) xPX).map f).sum ≤ bPX)
    (hPPX : ((p.jobs progPPX (p.predictorVisits .ppx) xPPX).map f).sum ≤ bPPX)
    (hZ : ((p.jobs progZ (p.predictorVisits .z) xZ).map f).sum ≤ bZ) :
    ((p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
      xIn xCPX xCX xIZ xIFZ xPX xPPX xZ).map f).sum ≤
      bIn + bCPX + bCX + bIZ + bIFZ + bPX + bPPX + bZ := by
  rw [p.traceJobs_sum_map]
  omega

#print axioms traceJobs_ordered
#print axioms traceJobs_length
#print axioms traceJobs_sum_map
#print axioms traceJobs_sum_map_add
#print axioms traceJobs_sum_map_le
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
