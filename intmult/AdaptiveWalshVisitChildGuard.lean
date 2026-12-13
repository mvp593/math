/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie
import AdaptiveWalshVisitTraceJoin

/-! # Child guard: `Job.node.InputBound` from the reached full bank

For a parent `p`, a visit `v` is executed on the *full* reached bank
`pre.foldl (p.advance prog) x` (the bank before `v`, obtained by folding
`advance` over the visit prefix `pre = vs.take pre.length`), never on an
already extracted child row.  A component bound on that full bank
therefore bounds every component of the extracted child input
`job.node.x = bank ∘ emb`, i.e. `job.node.InputBound`.  The child shape
keeps the parent width (`visitShape_w`) and drops exactly one level, as
also recorded by `Parent.Ordered.descends`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

namespace Parent
variable (p : Parent)

/-- Component bound on a full parent bank: every grain aspect component
of every record is at most `2 ^ (96 * p.k - 5)` in absolute value.  This is
a bound on the full bank before extraction, not on a child input. -/
def BankBound (x : p.Bank) : Prop :=
  ∀ i, |(Grid.aspect (x i)).re| ≤ ((2 ^ (96 * p.k - 5) : ℕ) : ℤ) ∧
    |(Grid.aspect (x i)).im| ≤ ((2 ^ (96 * p.k - 5) : ℕ) : ℤ)

/-- One visit executed on a component-bounded full bank: the extracted
child node satisfies `InputBound`, keeps the parent width and `k`, and
its shape level is exactly one below the parent level. -/
theorem job_node_guard (prog : p.Programs) (v : CoreVisit p.k) (x : p.Bank)
    (h : p.BankBound x) :
    (p.job prog v x).node.InputBound ∧
      (p.job prog v x).node.s.w = p.s.w ∧
      (p.job prog v x).node.k = p.k ∧
      (p.job prog v x).node.s.level = p.s.level - 1 := by
  refine ⟨fun i => h ((p.site v).emb i), rfl, rfl, rfl⟩

/-- Membership in `p.jobs prog vs x`, decomposed at the reached bank: there
are a visit prefix `pre` (with `pre = vs.take pre.length`), the visit `v`
itself about to run, and a suffix `rest`, such that the job is exactly
the job of `v` on the full reached bank `pre.foldl (p.advance prog) x` —
the bank after the prefix and before the visit `v`. -/
theorem mem_jobs_decomp {prog : p.Programs} {vs : List (CoreVisit p.k)}
    {x : p.Bank} {j : Job} (hj : j ∈ p.jobs prog vs x) :
    ∃ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      vs = pre ++ v :: rest ∧
        j = p.job prog v (pre.foldl (p.advance prog) x) ∧
        pre = vs.take pre.length := by
  induction vs generalizing x with
  | nil =>
    simp [jobs] at hj
  | cons v vs ih =>
    rw [jobs] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨[], v, vs, rfl, rfl, by simp⟩
    · obtain ⟨pre, v', rest, hvs, rfl, hpre⟩ := ih hj
      refine ⟨v :: pre, v', rest, ?_, rfl, ?_⟩
      · rw [hvs]; rfl
      · have e : List.take (v :: pre).length (v :: vs) =
            v :: List.take pre.length vs := rfl
        rw [e, ← hpre]

/-- Lift of the one-visit guard along `p.jobs prog vs x` (by the
decomposition induction): if every reached full bank before a visit of
`vs` (each `pre.foldl (p.advance prog) x` for a prefix decomposition
`vs = pre ++ v :: rest`) satisfies `BankBound`, then every job of the
batch has a child node with `InputBound`, parent width and `k`, and
level exactly one below the parent.  Under the parent width guard
`p.s.w = componentBits p.k` the child width is `componentBits` of its
own `k`, as required by `Node.funded_close`. -/
theorem jobs_child_guard {prog : p.Programs} {vs : List (CoreVisit p.k)}
    {x : p.Bank}
    (hreach : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      vs = pre ++ v :: rest → p.BankBound (pre.foldl (p.advance prog) x))
    (hw : p.s.w = componentBits p.k) :
    ∀ j ∈ p.jobs prog vs x,
      j.node.InputBound ∧ j.node.s.w = componentBits j.node.k ∧
        j.node.s.w = p.s.w ∧ j.node.k = p.k ∧
        j.node.s.level < p.s.level ∧ j.node.s.level + 1 = p.s.level := by
  intro j hj
  obtain ⟨pre, v, rest, hvs, rfl, -⟩ := p.mem_jobs_decomp hj
  obtain ⟨hb, hw', hk, hlev⟩ := p.job_node_guard prog v _ (hreach pre v rest hvs)
  have hpos := p.hl
  refine ⟨hb, ?_, hw', hk, by omega, by omega⟩
  rw [hw', hw, hk]

/-- Lower rank and preserved width for any job of an `Ordered` list,
from `Ordered.descends` at the reflexive rose path and its invariant:
the child shape is a one-step `visitShape` descendant of `p.s`, hence
its level is strictly smaller and its width equals `p.s.w`. -/
theorem ordered_node_rank {qs : List Job} (hord : p.Ordered qs)
    {j : Job} (hj : j ∈ qs) :
    j.node.s.level < p.s.level ∧ j.node.s.w = p.s.w ∧
      VisitDescent.Descends p.k p.s 1 j.node.s := by
  obtain ⟨hdesc, hlt⟩ := hord.descends hj VisitDescent.Descends.refl
  exact ⟨hlt, (VisitDescent.descends_invariant p.hd hdesc).2.1, hdesc⟩

/-- The child guard for all eight blocks of `p.traceJobs`: each block is
guarded from its own reached-bank bounds (per its own programs and
initial bank), the child width is `componentBits` of its own `k`, and
the rank drop comes from `traceJobs_ordered` via `ordered_node_rank`. -/
theorem traceJobs_child_guard
    (progIn : p.Programs) (progCPX : p.Programs) (progCX : p.Programs)
    (progIZ : p.Programs) (progIFZ : p.Programs) (progPX : p.Programs)
    (progPPX : p.Programs) (progZ : p.Programs)
    (xIn : p.Bank) (xCPX : p.Bank) (xCX : p.Bank) (xIZ : p.Bank)
    (xIFZ : p.Bank) (xPX : p.Bank) (xPPX : p.Bank) (xZ : p.Bank)
    (hIn : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.predictorVisits .input = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progIn) xIn))
    (hCPX : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.serialChecks .checkPX = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progCPX) xCPX))
    (hCX : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.serialChecks .checkX = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progCX) xCX))
    (hIZ : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.serialChecks .inverseZ = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progIZ) xIZ))
    (hIFZ : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.serialChecks .inverseFZ = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progIFZ) xIFZ))
    (hPX : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.predictorVisits .px = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progPX) xPX))
    (hPPX : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.predictorVisits .ppx = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progPPX) xPPX))
    (hZ : ∀ (pre : List (CoreVisit p.k)) (v : CoreVisit p.k)
      (rest : List (CoreVisit p.k)),
      p.predictorVisits .z = pre ++ v :: rest →
        p.BankBound (pre.foldl (p.advance progZ) xZ))
    (hw : p.s.w = componentBits p.k) :
    ∀ j ∈ p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
        xIn xCPX xCX xIZ xIFZ xPX xPPX xZ,
      j.node.InputBound ∧ j.node.s.w = componentBits j.node.k ∧
        j.node.k = p.k ∧ j.node.s.level < p.s.level ∧
        VisitDescent.Descends p.k p.s 1 j.node.s := by
  intro j hj
  have hmem : j ∈ p.traceJobs progIn progCPX progCX progIZ progIFZ progPX progPPX progZ
        xIn xCPX xCX xIZ xIFZ xPX xPPX xZ := hj
  have hguard : j.node.InputBound ∧ j.node.s.w = componentBits j.node.k ∧
      j.node.s.w = p.s.w ∧ j.node.k = p.k ∧
      j.node.s.level < p.s.level ∧ j.node.s.level + 1 = p.s.level := by
    rw [mem_traceJobs] at hj
    rcases hj with hj | hj | hj | hj | hj | hj | hj | hj
    · exact p.jobs_child_guard hIn hw j hj
    · exact p.jobs_child_guard hCPX hw j hj
    · exact p.jobs_child_guard hCX hw j hj
    · exact p.jobs_child_guard hIZ hw j hj
    · exact p.jobs_child_guard hIFZ hw j hj
    · exact p.jobs_child_guard hPX hw j hj
    · exact p.jobs_child_guard hPPX hw j hj
    · exact p.jobs_child_guard hZ hw j hj
  have hrank := p.ordered_node_rank (p.traceJobs_ordered progIn progCPX progCX
    progIZ progIFZ progPX progPPX progZ xIn xCPX xCX xIZ xIFZ xPX xPPX xZ) hj
  exact ⟨hguard.1, hguard.2.1, hguard.2.2.2.1, hguard.2.2.2.2.1, hrank.2.2⟩

#print axioms job_node_guard
#print axioms mem_jobs_decomp
#print axioms jobs_child_guard
#print axioms ordered_node_rank
#print axioms traceJobs_child_guard
end Parent
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
