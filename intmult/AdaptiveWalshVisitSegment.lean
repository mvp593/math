/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun

/-! # Visit segment: the `vs` fold as one concatenated trajectory segment

At a `Parent` `p` with child programs `prog`, each visit
`v : CoreVisit p.k` contributes the child segment `prog v` on the
child bank `Fin (count (A p.k) (visitShape p.s v))`, transported to
the parent bank `Fin (count (A p.k) p.s)` by the lane plan
`walshLanePlan (childLaneEmb p.s p.hl p.hd v.2.1 v.2.2)`.  This is
*literally* the segment used inside `p.advance prog x v`
(`AdaptiveWalshVisitBatch`), whose bank/embedding are
`(p.site v).N` / `(p.site v).emb`.

Consequently (`visitSegments_foldl`, `serialVisitSegment_records`):

* records over `concatSegmentsPlan (visitSegments p prog vs)` are
  the foldl `vs.foldl (p.advance prog) x` — in particular for
  `vs = p.serialChecks src`, and by
  `p.serialChecks_rounded` also for `vs = checkBlock src p.k`.

Validity and contraction are transported in two distinct strengths,
kept separate throughout:

* **Complete norm.**  A hypothesis on the *complete* child interval
  `exactInterval (prog v) 0 (prog v).1` gives (i) the same for the
  lane-lifted child (lane coordinates follow the child operator,
  parked coordinates are the identity), and (ii) the complete
  interval of the concatenation
  (`LevelRecursion.exactInterval_concatSegments_le_one`).  Validity
  likewise only needs child validity on `t < (prog v).1`.
* **Arbitrary interval.**  Conclusions at an arbitrary window
  `[s, s+len)` are *not* consequences of complete-norm hypotheses
  (a prefix/suffix of a contracting complete interval need not
  contract).  They are proved from the correspondingly stronger
  child hypothesis: contraction of *every* subinterval
  `s+len ≤ (prog v).1`.  The lane lift at arbitrary `s` is the
  shift of the `0`-based lane lemma
  (`exactInterval_lanePlan_le_one_at_aux`), and the concatenation
  statement (`exactInterval_concatSegments_le_one_of_subinterval`)
  is by induction on the segment list, splitting a window into its
  head/tail/straddle parts with `exactInterval_append`.

No step segment, no records identification with `PhysicalWalshNode.run`,
and no rounding identification is claimed: the equality proved here is
between the two *segment folds* (concatenation vs `advance` foldl).
-/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeBatch PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion

noncomputable section

variable (p : Parent) (prog : p.Plans)

/-- The visit segment: `prog v` lane-lifted to the parent bank by
`childLaneEmb`.  Its plan/length are definitionally the ones used by
`p.advance prog · v`. -/
noncomputable def liftedVisitSegment (v : CoreVisit p.k) :
    WalshTrajectorySegment (count (A p.k) p.s) :=
  ⟨(prog v).1, walshLanePlan (childLaneEmb p.s p.hl p.hd v.2.1 v.2.2) (prog v).2⟩

/-- The list of lifted visit segments over a visit list `vs`, in `vs` order. -/
noncomputable def visitSegments (vs : List (CoreVisit p.k)) :
    List (WalshTrajectorySegment (count (A p.k) p.s)) :=
  vs.map (liftedVisitSegment p prog)

/-- The single concatenated segment of the serial check visits
`vs = p.serialChecks src`. -/
noncomputable def serialVisitSegment (src : CoreSource) :
    WalshTrajectorySegment (count (A p.k) p.s) :=
  ⟨concatSegmentsLen (visitSegments p prog (p.serialChecks src)),
    concatSegmentsPlan (visitSegments p prog (p.serialChecks src))⟩

/-- One lifted visit segment records exactly one `advance` step. -/
theorem liftedVisitSegment_records (v : CoreVisit p.k) (x : p.Bank) :
    walshArrayRecords (liftedVisitSegment p prog v).2 x
      (liftedVisitSegment p prog v).1 = p.advance (p.actions prog) x v :=
  rfl

/-- The segment fold over the lifted visit segments is the
`advance` foldl over `vs`. -/
theorem visitSegments_foldl (vs : List (CoreVisit p.k)) (x : p.Bank) :
    (visitSegments p prog vs).foldl
        (fun st seg => walshArrayRecords seg.2 st seg.1) x =
      vs.foldl (p.advance (p.actions prog)) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [visitSegments, List.map_cons, List.foldl_cons,
      liftedVisitSegment_records]
    simpa only [visitSegments] using ih (p.advance (p.actions prog) x v)

/-- Records of the concatenated serial-visit segment are the
`advance` foldl over `p.serialChecks src`. -/
theorem serialVisitSegment_records (src : CoreSource) (x : p.Bank) :
    walshArrayRecords (serialVisitSegment p prog src).2 x
        (serialVisitSegment p prog src).1 =
      (p.serialChecks src).foldl (p.advance (p.actions prog)) x := by
  show walshArrayRecords
      (concatSegmentsPlan (visitSegments p prog (p.serialChecks src))) x
      (concatSegmentsLen (visitSegments p prog (p.serialChecks src))) = _
  rw [walshArrayRecords_concatSegments]
  exact visitSegments_foldl p prog _ x

/-- The same records over the (rounded, scheduled) `checkBlock`
visit list, via `p.serialChecks_rounded`. -/
theorem serialVisitSegment_records_checkBlock (src : CoreSource) (x : p.Bank) :
    walshArrayRecords (serialVisitSegment p prog src).2 x
        (serialVisitSegment p prog src).1 =
      (checkBlock src p.k).foldl (p.advance (p.actions prog)) x := by
  rw [serialVisitSegment_records, p.serialChecks_rounded (p.actions prog) src x]

/-! ## Validity -/

/-- Lane-lifted validity (reproved from `walshLanePlan`; the parked
branch is a copy, the hit branch transports the child's entry). -/
private theorem lanePlan_valid_aux {m r n : ℕ} (e : Fin r ↪ Fin m)
    (plan : ℕ → Fin r → WalshArrayEntry (Fin r))
    (hp : ∀ t < n, ∀ a, (plan t a).Valid) :
    ∀ t < n, ∀ j, ((walshLanePlan e plan) t j).Valid := by
  intro t ht j
  classical
  unfold walshLanePlan
  by_cases h : ∃ a, e a = j
  · rw [dif_pos h]
    have hv := hp t ht (Classical.choose h)
    cases hpt : plan t (Classical.choose h) with
    | copy a => trivial
    | mulAdd q a b =>
      rw [hpt] at hv
      exact hv
  · rw [dif_neg h]; trivial

/-- A lifted visit segment is valid if the child segment is. -/
theorem liftedVisitSegment_valid
    (hvalid : ∀ v, ∀ t < (prog v).1, ∀ r, ((prog v).2 t r).Valid)
    (v : CoreVisit p.k) :
    ∀ t < (liftedVisitSegment p prog v).1, ∀ r,
      ((liftedVisitSegment p prog v).2 t r).Valid :=
  lanePlan_valid_aux _ _ (hvalid v)

/-- Validity of the concatenated visit segment, from child validity. -/
theorem serialVisitSegment_valid
    (hvalid : ∀ v, ∀ t < (prog v).1, ∀ r, ((prog v).2 t r).Valid)
    (src : CoreSource) :
    ∀ t < (serialVisitSegment p prog src).1, ∀ r,
      ((serialVisitSegment p prog src).2 t r).Valid :=
  concatSegments_valid _ (fun seg hseg => by
    simp only [visitSegments, List.mem_map] at hseg
    obtain ⟨v, -, rfl⟩ := hseg
    exact liftedVisitSegment_valid p prog hvalid v)

/-! ## Complete-norm contraction -/

/-- Complete-norm contraction of one lifted visit segment, from the
complete norm of the child. -/
theorem liftedVisitSegment_contract_complete
    (hchild : ∀ v, ‖exactInterval (fun t => walshArrayOperator ((prog v).2 t))
        0 (prog v).1‖ ≤ 1) (v : CoreVisit p.k) :
    ‖exactInterval (fun t => walshArrayOperator
        ((liftedVisitSegment p prog v).2 t)) 0
        (liftedVisitSegment p prog v).1‖ ≤ 1 :=
  AdaptiveTape.LevelRecursion.exactInterval_lanePlan_le_one _ _ _
    (hchild v)

/-- Complete-norm contraction of the concatenated serial-visit
segment, from the complete norms of the children. -/
theorem serialVisitSegment_contract_complete
    (hchild : ∀ v, ‖exactInterval (fun t => walshArrayOperator ((prog v).2 t))
        0 (prog v).1‖ ≤ 1) (src : CoreSource) :
    ‖exactInterval (fun t => walshArrayOperator
        ((serialVisitSegment p prog src).2 t)) 0
        (serialVisitSegment p prog src).1‖ ≤ 1 :=
  AdaptiveTape.LevelRecursion.exactInterval_concatSegments_le_one _ (fun seg hseg => by
    simp only [visitSegments, List.mem_map] at hseg
    obtain ⟨v, -, rfl⟩ := hseg
    exact liftedVisitSegment_contract_complete p prog hchild v)

/-! ## Arbitrary-interval contraction -/

/-- Lane lift at an arbitrary start: shift of the `0`-based lane
lemma (`LevelRecursion.exactInterval_lanePlan_le_one`). -/
theorem exactInterval_lanePlan_le_one_at_aux {m r : ℕ} (e : Fin r ↪ Fin m)
    (plan : ℕ → Fin r → WalshArrayEntry (Fin r)) (s t : ℕ)
    (h : ‖exactInterval (fun u => walshArrayOperator (plan u)) s t‖ ≤ 1) :
    ‖exactInterval (fun u => walshArrayOperator (walshLanePlan e plan u)) s t‖ ≤ 1 := by
  have hshift : exactInterval (fun u => walshArrayOperator ((fun u => plan (s + u)) u)) 0 t =
      exactInterval (fun u => walshArrayOperator (plan u)) s t :=
    exactInterval_shift_plan (fun u => plan (s + u)) plan 0 s t
      (fun u _ => by simp only [Nat.zero_add])
  have h' : ‖exactInterval (fun u => walshArrayOperator ((fun u => plan (s + u)) u)) 0 t‖ ≤ 1 := by
    rw [hshift]; exact h
  have h2 := AdaptiveTape.LevelRecursion.exactInterval_lanePlan_le_one
    e (fun u => plan (s + u)) t h'
  rwa [exactInterval_shift_plan (walshLanePlan e (fun u => plan (s + u)))
    (walshLanePlan e plan) 0 s t
    (fun u _ => by simp only [Nat.zero_add]; rfl)] at h2

/-- **Concatenation at arbitrary windows.**  If every segment
contracts on *every* subinterval inside it, the concatenation
contracts on every subinterval inside it.  (The `0`-based complete
specialisation is `exactInterval_concatSegments_le_one`.) -/
theorem exactInterval_concatSegments_le_one_of_subinterval {m : ℕ}
    (segs : List (WalshTrajectorySegment m))
    (h : ∀ seg ∈ segs, ∀ s len, s + len ≤ seg.1 →
      ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) s len‖ ≤ 1) :
    ∀ s len, s + len ≤ concatSegmentsLen segs →
      ‖exactInterval (fun t => walshArrayOperator (concatSegmentsPlan segs t)) s len‖ ≤ 1 := by
  induction segs with
  | nil =>
    intro s len hslen
    simp only [concatSegmentsLen, List.map_nil, List.sum_nil] at hslen
    have hlen : len = 0 := by omega
    subst hlen
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [exactInterval]
  | cons seg rest ih =>
    intro s len hslen
    have hseg := h seg (List.mem_cons_self ..)
    have hrest : ∀ seg' ∈ rest, ∀ s len, s + len ≤ seg'.1 →
        ‖exactInterval (fun t => walshArrayOperator (seg'.2 t)) s len‖ ≤ 1 :=
      fun seg' hs => h seg' (List.mem_cons_of_mem _ hs)
    have htot : concatSegmentsLen (seg :: rest) = seg.1 + concatSegmentsLen rest := rfl
    rw [htot] at hslen
    by_cases hinside : s + len ≤ seg.1
    · have eq : exactInterval (fun t => walshArrayOperator
            (concatSegmentsPlan (seg :: rest) t)) s len =
          exactInterval (fun t => walshArrayOperator (seg.2 t)) s len := by
        apply exactInterval_congr_plan
        intro t ht
        change concatPlan seg.2 seg.1 (concatSegmentsPlan rest) (s + t) = seg.2 (s + t)
        simp [concatPlan, show s + t < seg.1 by omega]
      rw [eq]
      exact hseg s len hinside
    · by_cases hafter : seg.1 ≤ s
      · have eq : exactInterval (fun t => walshArrayOperator
              (concatSegmentsPlan (seg :: rest) t)) s len =
            exactInterval (fun t => walshArrayOperator
              (concatSegmentsPlan rest t)) (s - seg.1) len := by
          apply exactInterval_shift_plan _ _ s (s - seg.1) len
          intro t ht
          change concatPlan seg.2 seg.1 (concatSegmentsPlan rest) (s + t) =
            concatSegmentsPlan rest ((s - seg.1) + t)
          simp only [concatPlan, if_neg (show ¬ s + t < seg.1 by omega)]
          rw [show s + t - seg.1 = (s - seg.1) + t by omega]
        rw [eq]
        exact ih hrest _ len (by omega)
      · -- straddle: `s < seg.1 < s + len`
        have hhead : ‖exactInterval (fun t => walshArrayOperator
            (concatSegmentsPlan (seg :: rest) t)) s (seg.1 - s)‖ ≤ 1 := by
          have eq : exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) s (seg.1 - s) =
              exactInterval (fun t => walshArrayOperator (seg.2 t)) s (seg.1 - s) := by
            apply exactInterval_congr_plan
            intro t ht
            change concatPlan seg.2 seg.1 (concatSegmentsPlan rest) (s + t) = seg.2 (s + t)
            simp [concatPlan, show s + t < seg.1 by omega]
          rw [eq]
          exact hseg s (seg.1 - s) (by omega)
        have htail : ‖exactInterval (fun t => walshArrayOperator
            (concatSegmentsPlan (seg :: rest) t)) seg.1 (s + len - seg.1)‖ ≤ 1 := by
          have eq : exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) seg.1 (s + len - seg.1) =
              exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan rest t)) 0 (s + len - seg.1) := by
            apply exactInterval_shift_plan _ _ seg.1 0 _
            intro t ht
            change concatPlan seg.2 seg.1 (concatSegmentsPlan rest) (seg.1 + t) =
              concatSegmentsPlan rest (0 + t)
            simp only [concatPlan, if_neg (show ¬ seg.1 + t < seg.1 by omega),
              Nat.zero_add, Nat.add_sub_cancel_left]
          rw [eq]
          exact ih hrest 0 _ (by omega)
        have hlen2 : len = (seg.1 - s) + (s + len - seg.1) := by omega
        rw [hlen2, exactInterval_append, show s + (seg.1 - s) = seg.1 by omega]
        calc ‖(exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) seg.1 (s + len - seg.1)).comp
              (exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) s (seg.1 - s))‖
            ≤ ‖exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) seg.1 (s + len - seg.1)‖ *
              ‖exactInterval (fun t => walshArrayOperator
                (concatSegmentsPlan (seg :: rest) t)) s (seg.1 - s)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul htail hhead (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1

/-- Arbitrary-interval contraction of one lifted visit segment,
from arbitrary-interval contraction of the child. -/
theorem liftedVisitSegment_interval_le_one
    (hchild : ∀ v, ∀ s len, s + len ≤ (prog v).1 →
      ‖exactInterval (fun t => walshArrayOperator ((prog v).2 t)) s len‖ ≤ 1)
    (v : CoreVisit p.k) (s len : ℕ) (hslen : s + len ≤ (liftedVisitSegment p prog v).1) :
    ‖exactInterval (fun t => walshArrayOperator
        ((liftedVisitSegment p prog v).2 t)) s len‖ ≤ 1 :=
  exactInterval_lanePlan_le_one_at_aux _ _ s len (hchild v s len hslen)

/-- Arbitrary-interval contraction of the concatenated serial-visit
segment, from arbitrary-interval contraction of the children. -/
theorem serialVisitSegment_interval_le_one
    (hchild : ∀ v, ∀ s len, s + len ≤ (prog v).1 →
      ‖exactInterval (fun t => walshArrayOperator ((prog v).2 t)) s len‖ ≤ 1)
    (src : CoreSource) (s len : ℕ)
    (hslen : s + len ≤ (serialVisitSegment p prog src).1) :
    ‖exactInterval (fun t => walshArrayOperator
        ((serialVisitSegment p prog src).2 t)) s len‖ ≤ 1 :=
  exactInterval_concatSegments_le_one_of_subinterval _ (fun seg hseg => by
    simp only [visitSegments, List.mem_map] at hseg
    obtain ⟨v, -, rfl⟩ := hseg
    intro s len hslen
    exact liftedVisitSegment_interval_le_one p prog hchild v s len hslen)
    s len hslen

/-- Schedule form (`LevelRecursion.segOfLevel_schedule`): if each
lifted visit segment carries a rank-`d` schedule and contracts
completely, and the visit count fits `B`, the concatenated
serial-visit segment carries a rank-`(d+1)` schedule. -/
theorem serialVisitSegment_schedule {A : ℝ} {B d : ℕ} (src : CoreSource)
    (hfit : (p.serialChecks src).length ≤ B)
    (hchild : ∀ v,
      ‖exactInterval (fun t => walshArrayOperator ((prog v).2 t)) 0 (prog v).1‖ ≤ 1)
    (hsched : ∀ v ∈ p.serialChecks src,
      WalshArraySchedule (liftedVisitSegment p prog v).2 A B d 0
        (liftedVisitSegment p prog v).1) :
    WalshArraySchedule (serialVisitSegment p prog src).2 A B (d + 1) 0
      (serialVisitSegment p prog src).1 :=
  AdaptiveTape.LevelRecursion.segOfLevel_schedule _ A B d
    (by simpa [visitSegments] using hfit)
    (fun seg hseg => by
      simp only [visitSegments, List.mem_map] at hseg
      obtain ⟨v, hv, rfl⟩ := hseg
      exact liftedVisitSegment_contract_complete p prog hchild v)
    (fun seg hseg => by
      simp only [visitSegments, List.mem_map] at hseg
      obtain ⟨v, hv, rfl⟩ := hseg
      exact hsched v hv)

#print axioms liftedVisitSegment_records
#print axioms visitSegments_foldl
#print axioms serialVisitSegment_records
#print axioms serialVisitSegment_records_checkBlock
#print axioms serialVisitSegment_valid
#print axioms serialVisitSegment_contract_complete
#print axioms serialVisitSegment_interval_le_one
#print axioms serialVisitSegment_schedule

end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
