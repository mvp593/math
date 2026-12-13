/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitBatch
import AdaptiveWalshPhysicalRate

/-! # Weighted time over the actual physical core visits

Transfer `physicalCore_childWeight` (the per-parent invoice in
`AdaptiveWalshPhysicalCore`) to the actual list of jobs
`p.jobs prog (physicalCore p.k) x` produced by `Parent.jobs` in
`AdaptiveWalshVisitBatch`. If every job's (recursive) time is pointwise at
most `M * count * sqrt (grow)` evaluated at *that job's own shape*, then the
sum of the actual job times over the physical core is at most
`M * (physicalCharge / sqrt A) * (count_parent * sqrt (grow_parent))`.
Concluding with `physicalCharge_div_sqrt_le_exp` replaces
`physicalCharge / sqrt A` by `exp (200 * sqrt (t * log (2 + t)))`.

The recurrence step: a job at child level `l` costs at most
`M * (l + 1) * B ^ l` times its weight, the charge ratio is at most `B`, and
the local (overhead) time is *added*, never multiplied into the recursive
times. The slack between `(l + 1) * B ^ (l + 1)` and the target
`(l + 2) * B ^ (l + 1)` for the parent level `l + 1` absorbs the local time
provided the local time is at most `M * B ^ (l + 1) * weight_parent`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.WeightedTime
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical LevelRecursion

noncomputable section

variable (p : Parent)

/-- Cast of a mapped natural sum is bounded by the mapped real bound. -/
private theorem cast_sum_le {ι : Type*} (l : List ι) (f : ι → ℕ) (g : ι → ℝ)
    (h : ∀ i ∈ l, (f i : ℝ) ≤ g i) :
    ((l.map f).sum : ℝ) ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (h a List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem a hi)))

/-- The shape of a single job is the visit shape of its visit. -/
theorem job_shape (prog : p.Programs) (v : CoreVisit p.k) (x : p.Bank) :
    (p.job prog v x).shape = visitShape p.s v := rfl

theorem jobs_length (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    (p.jobs prog vs x).length = vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [Parent.jobs, List.length_cons, ih]

/-- Every job in a chained batch has level `parent.level - 1` (descend one level). -/
theorem jobs_shape_level (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    ∀ j ∈ p.jobs prog vs x, j.shape.level = p.s.level - 1 := by
  induction vs generalizing x with
  | nil => simp [Parent.jobs]
  | cons v vs ih =>
    intro j hj
    rw [Parent.jobs] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [job_shape p prog v x]
      exact LevelRecursion.descend_level v.2.1 p.s
    · exact ih _ j hj

/-- The weighted bound attached to a job, as a function of its visit. -/
private def visitWeight (M : ℝ) (v : CoreVisit p.k) : ℝ :=
  M * (count (A p.k) (visitShape p.s v) : ℝ) *
    Real.sqrt (grow (A p.k) (visitShape p.s v).level)

theorem jobs_map_weight (M : ℝ) (prog : p.Programs) (vs : List (CoreVisit p.k))
    (x : p.Bank) :
    (p.jobs prog vs x).map
        (fun j => M * (count (A p.k) j.shape : ℝ) *
          Real.sqrt (grow (A p.k) j.shape.level)) =
      vs.map (visitWeight p M) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [Parent.jobs, List.map_cons, ih (p.advance prog x v)]
    rw [job_shape p prog v x]
    rfl

/-- The parent weight is nonnegative. -/
theorem parentWeight_nonneg :
    0 ≤ (count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level) :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `physicalCharge` is nonnegative, hence so is the charge ratio. -/
theorem chargeRatio_nonneg :
    0 ≤ physicalCharge p.k / Real.sqrt (A p.k : ℝ) := by
  have h : 0 ≤ physicalCharge p.k := by
    unfold physicalCharge
    positivity
  exact div_nonneg h (Real.sqrt_nonneg _)

/-- **Transfer.** The sum of actual job times over `(p.jobs prog (physicalCore p.k) x)`
is bounded, under the pointwise bound `M * count * sqrt (grow)` at `Job.shape`,
by `M` times the child-weight invoice `physicalCore_childWeight`. -/
theorem sum_jobs_time_le (prog : p.Programs) (x : p.Bank) (time : Job → ℕ) (M : ℝ)
    (hM : 0 ≤ M)
    (hpoint : ∀ j ∈ p.jobs prog (physicalCore p.k) x,
      (time j : ℝ) ≤ M * (count (A p.k) j.shape : ℝ) *
        Real.sqrt (grow (A p.k) j.shape.level)) :
    (((p.jobs prog (physicalCore p.k) x).map time).sum : ℝ) ≤
      M * ((physicalCharge p.k / Real.sqrt (A p.k : ℝ)) *
        ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level))) := by
  have h1 := cast_sum_le (p.jobs prog (physicalCore p.k) x) time
    (fun j => M * (count (A p.k) j.shape : ℝ) *
      Real.sqrt (grow (A p.k) j.shape.level)) hpoint
  rw [jobs_map_weight p M prog (physicalCore p.k) x] at h1
  -- Rewrite the list sum over the physical core as the Finset sum in
  -- `physicalCore_childWeight`, factoring out `M`.
  have h2 : ((physicalCore p.k).map (visitWeight p M)).sum =
      M * (∑ i : Fin (physicalCore p.k).length,
        (count (A p.k) (visitShape p.s ((physicalCore p.k).get i)) : ℝ) *
          Real.sqrt (grow (A p.k) (visitShape p.s ((physicalCore p.k).get i)).level)) := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [visitWeight]
    rw [List.get_eq_getElem]
    ring
  rw [h2] at h1
  have hw := physicalCore_childWeight (k := p.k) (s := p.s) p.hl p.hd
  dsimp only at hw
  exact h1.trans (mul_le_mul_of_nonneg_left hw hM)

/-- **Transfer, concluded with the exponential rate bound**
`AdaptiveWalshPhysicalRate.physicalCharge_div_sqrt_le_exp`. -/
theorem sum_jobs_time_le_exp (prog : p.Programs) (x : p.Bank) (time : Job → ℕ) (M : ℝ)
    (hM : 0 ≤ M)
    (hpoint : ∀ j ∈ p.jobs prog (physicalCore p.k) x,
      (time j : ℝ) ≤ M * (count (A p.k) j.shape : ℝ) *
        Real.sqrt (grow (A p.k) j.shape.level)) :
    (((p.jobs prog (physicalCore p.k) x).map time).sum : ℝ) ≤
      M * (Real.exp (200 * Real.sqrt
            (AdaptiveWalshPhysicalRate.tval p.k *
              Real.log (2 + AdaptiveWalshPhysicalRate.tval p.k))) *
        ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level))) := by
  refine (sum_jobs_time_le p prog x time M hM hpoint).trans ?_
  apply mul_le_mul_of_nonneg_left _ hM
  exact mul_le_mul_of_nonneg_right
    (AdaptiveWalshPhysicalRate.physicalCharge_div_sqrt_le_exp p.k) (parentWeight_nonneg p)

/-- The time in `run_visits` decomposes additively: local overhead plus the
recursive job times, with no amplification of the recursive times. -/
theorem cast_sum_overhead_add (qs : List Job) (d C K : ℕ) (time : Job → ℕ) :
    (((qs.map) fun j => overhead d C K j + time j).sum : ℝ) =
      (((qs.map) (overhead d C K)).sum : ℝ) + (((qs.map) time).sum : ℝ) := by
  induction qs with
  | nil => simp
  | cons j qs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

/-- **Next recurrence step.** Let the parent level be `l + 1`. Assume

* each recursive job time is at most `M * (level + 1) * B ^ level` times its
  own weight `count * sqrt (grow)` at `Job.shape` (the level bound at the
  child level `l`),
* the charge ratio `physicalCharge / sqrt A` is at most `B` (instantiate
  `B := exp (200 * sqrt (t * log (2 + t)))` via
  `physicalCharge_div_sqrt_le_exp`),
* the additive local time `localNat` is at most `M * B ^ (l + 1)` times the
  parent weight.

Then `localNat + (sum of actual recursive job times)` is at most
`M * (level + 1) * B ^ level * parentWeight` at the parent: the recursive
sum contributes at most `M * (l + 1) * B ^ (l + 1) * parentWeight` (coefficient
`1` on the recursive times, the charge ratio `≤ B` supplying the extra power
of `B`), and the local time is absorbed by the remaining slack
`M * B ^ (l + 1) * parentWeight`. -/
theorem level_bound_succ (prog : p.Programs) (x : p.Bank) (time : Job → ℕ)
    (localNat : ℕ) (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hRateB : physicalCharge p.k / Real.sqrt (A p.k : ℝ) ≤ B)
    (hpoint : ∀ j ∈ p.jobs prog (physicalCore p.k) x,
      (time j : ℝ) ≤ M * ((j.shape.level : ℝ) + 1) * (B ^ j.shape.level) *
        (count (A p.k) j.shape : ℝ) *
        Real.sqrt (grow (A p.k) j.shape.level))
    (hlocal : (localNat : ℝ) ≤ M * B ^ p.s.level *
      ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level))) :
    (localNat : ℝ) + (((p.jobs prog (physicalCore p.k) x).map time).sum : ℝ) ≤
      M * ((p.s.level : ℝ) + 1) * B ^ p.s.level *
        ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) := by
  obtain ⟨l, hlvl⟩ : ∃ l, p.s.level = l + 1 := ⟨p.s.level - 1, by have := p.hl; omega⟩
  have hW : (0:ℝ) ≤ (count (A p.k) p.s : ℝ) *
      Real.sqrt (grow (A p.k) p.s.level) := parentWeight_nonneg p
  -- Pointwise bound at the constant child coefficient `M * (l + 1) * B ^ l`.
  have hM' : (0:ℝ) ≤ M * ((l : ℝ) + 1) * B ^ l :=
    mul_nonneg (mul_nonneg hM (by positivity)) (pow_nonneg hB l)
  have hpoint' : ∀ j ∈ p.jobs prog (physicalCore p.k) x,
      (time j : ℝ) ≤ (M * ((l : ℝ) + 1) * B ^ l) * (count (A p.k) j.shape : ℝ) *
        Real.sqrt (grow (A p.k) j.shape.level) := by
    intro j hj
    have hlev : j.shape.level = l := by
      have h := jobs_shape_level p prog (physicalCore p.k) x j hj
      rw [hlvl] at h
      simpa using h
    have h := hpoint j hj
    rw [hlev] at h
    rw [hlev]
    exact h
  have htime := sum_jobs_time_le p prog x time (M * ((l : ℝ) + 1) * B ^ l) hM' hpoint'
  have htime2 : (((p.jobs prog (physicalCore p.k) x).map time).sum : ℝ) ≤
      M * ((l : ℝ) + 1) * B ^ (l + 1) *
        ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) := by
    refine htime.trans ?_
    have hstep : (M * ((l : ℝ) + 1) * B ^ l) *
          ((physicalCharge p.k / Real.sqrt (A p.k : ℝ)) *
            ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level))) ≤
        (M * ((l : ℝ) + 1) * B ^ l) *
          (B * ((count (A p.k) p.s : ℝ) *
            Real.sqrt (grow (A p.k) p.s.level))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRateB hW) hM'
    refine hstep.trans_eq ?_
    rw [pow_succ]
    ring
  calc (localNat : ℝ) + (((p.jobs prog (physicalCore p.k) x).map time).sum : ℝ)
      ≤ M * B ^ p.s.level *
          ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) +
        M * ((l : ℝ) + 1) * B ^ (l + 1) *
          ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) :=
        add_le_add hlocal htime2
    _ = M * ((p.s.level : ℝ) + 1) * B ^ p.s.level *
          ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) := by
        rw [hlvl]
        push_cast
        ring

/-- `level_bound_succ` in the exact shape of the time in `run_visits`:
the summed `(overhead + time)` over the physical core jobs, plus the constant
batch term `110 * (H + 1)`, is bounded by the parent level bound. The local
part `overheadSum + 110 * (H + 1)` plays the role of `localNat`; recursive
times enter with coefficient `1`. -/
theorem batch_time_le_level_bound (prog : p.Programs) (x : p.Bank) (time : Job → ℕ)
    (d C K H : ℕ) (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hRateB : physicalCharge p.k / Real.sqrt (A p.k : ℝ) ≤ B)
    (hpoint : ∀ j ∈ p.jobs prog (physicalCore p.k) x,
      (time j : ℝ) ≤ M * ((j.shape.level : ℝ) + 1) * (B ^ j.shape.level) *
        (count (A p.k) j.shape : ℝ) *
        Real.sqrt (grow (A p.k) j.shape.level))
    (hlocal : (((p.jobs prog (physicalCore p.k) x).map (overhead d C K)).sum : ℝ) +
        110 * ((H : ℝ) + 1) ≤ M * B ^ p.s.level *
          ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level))) :
    ((((p.jobs prog (physicalCore p.k) x).map
        (fun j => overhead d C K j + time j)).sum : ℝ) + 110 * ((H : ℝ) + 1)) ≤
      M * ((p.s.level : ℝ) + 1) * B ^ p.s.level *
        ((count (A p.k) p.s : ℝ) * Real.sqrt (grow (A p.k) p.s.level)) := by
  have h := level_bound_succ p prog x time
    (((p.jobs prog (physicalCore p.k) x).map (overhead d C K)).sum + 110 * (H + 1))
    M B hM hB hRateB hpoint (by push_cast; push_cast at hlocal ⊢; linarith [hlocal])
  rw [cast_sum_overhead_add (p.jobs prog (physicalCore p.k) x) d C K time]
  push_cast at h ⊢
  linarith [h]

#print axioms sum_jobs_time_le
#print axioms sum_jobs_time_le_exp
#print axioms cast_sum_overhead_add
#print axioms level_bound_succ
#print axioms batch_time_le_level_bound

end
end AdaptiveTape.SharedExecution.VisitSplice.WeightedTime
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
