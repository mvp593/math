/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshArrayScanBridge

/-! Shared trajectory and schedule definitions, independent of the grouped controller. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint

section
variable {ι : Type*} [Fintype ι]

/-- A pure bijection copy stage (permutation or identity) is an isometry, hence has
operator norm at most `1`. -/
theorem walshArrayOperator_copyEquiv_opNorm (e : ι ≃ ι) :
    ‖walshArrayOperator (fun r : ι => WalshArrayEntry.copy (e r))‖ ≤ 1 := by
  let op := walshArrayOperator (fun r : ι => WalshArrayEntry.copy (e r))
  apply ContinuousLinearMap.opNorm_le_bound op zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcoord (r : ι) : (op v) r = v (e r) := by
    simpa [op, WalshArrayEntry.eval] using
      walshArrayOperator_apply (fun r : ι => WalshArrayEntry.copy (e r)) v r
  simp_rw [hcoord]
  exact le_of_eq (Equiv.sum_comp e (fun x => ‖v x‖ ^ 2))

/-- Recursive multi-rank schedule certificate for a concrete grouped Walsh array plan.
At rank `0`, it is a contiguous run of at most `B` elementary stages of norm `≤ A`.
At rank `d + 1`, it is a contiguous sequence of at most `B` items, each either an
elementary stage of norm `≤ A` or a rank-`d` contracting child Walsh block of norm `≤ 1`. -/
def WalshArraySchedule (plan : ℕ → ι → WalshArrayEntry ι) (A : ℝ) (B : ℕ) :
    ℕ → ℕ → ℕ → Prop
  | 0, start, count =>
      count ≤ B ∧ ∀ t < count, ‖walshArrayOperator (plan (start + t))‖ ≤ A
  | d + 1, start, len =>
      ∃ ls : List ℕ, ls.sum = len ∧ ls.length ≤ B ∧
        ∀ i : Fin ls.length,
          let pos := start + (ls.take i.val).sum
          let l := ls.get i
          (l = 1 ∧ ‖walshArrayOperator (plan pos)‖ ≤ A) ∨
          (WalshArraySchedule plan A B d pos l ∧
            ‖exactInterval (fun t => walshArrayOperator (plan t)) pos l‖ ≤ 1)

end

/-- Explicit representation of an emitted `WalshArrayEntry` instruction trajectory
on `m` fixed-point records of width `k`, so Part B2 can apply
`nestedWalshArray_accuracy` directly to the emitted state sequence. -/
structure WalshEmittedTrajectory (m k : ℕ) where
  steps : ℕ
  plan : ℕ → Fin m → WalshArrayEntry (Fin m)
  initial : Fin m → Record k
  valid : ∀ i < steps, ∀ r, (plan i r).Valid

/-- The final record array emitted by a `WalshEmittedTrajectory`. -/
def WalshEmittedTrajectory.final {m k : ℕ} (t : WalshEmittedTrajectory m k) :
    Fin m → Record k :=
  walshArrayRecords t.plan t.initial t.steps

/-! ## Section 1: Trajectory segment concatenation and `WalshArraySchedule` lifting -/

/-- Concatenate two `WalshArrayEntry` plans of lengths `n₁` and `n₂`. -/
def concatPlan {ι : Type*} (p₁ : ℕ → ι → WalshArrayEntry ι) (n₁ : ℕ)
    (p₂ : ℕ → ι → WalshArrayEntry ι) : ℕ → ι → WalshArrayEntry ι :=
  fun t => if t < n₁ then p₁ t else p₂ (t - n₁)

theorem walshArrayRecords_concatPlan_left {ι : Type*} {k : ℕ}
    (p₁ : ℕ → ι → WalshArrayEntry ι) (n₁ : ℕ) (p₂ : ℕ → ι → WalshArrayEntry ι)
    (initial : ι → Record k) {t : ℕ} (ht : t ≤ n₁) :
    walshArrayRecords (concatPlan p₁ n₁ p₂) initial t =
      walshArrayRecords p₁ initial t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < n₁ := by omega
    funext r
    simp only [walshArrayRecords, concatPlan, ht', ↓reduceIte, ih ht'.le]

theorem walshArrayRecords_concatPlan {ι : Type*} {k : ℕ}
    (p₁ : ℕ → ι → WalshArrayEntry ι) (n₁ : ℕ) (p₂ : ℕ → ι → WalshArrayEntry ι)
    (initial : ι → Record k) (n₂ : ℕ) :
    walshArrayRecords (concatPlan p₁ n₁ p₂) initial (n₁ + n₂) =
      walshArrayRecords p₂ (walshArrayRecords p₁ initial n₁) n₂ := by
  induction n₂ with
  | zero => exact walshArrayRecords_concatPlan_left p₁ n₁ p₂ initial le_rfl
  | succ n₂ ih =>
    funext r
    have hnot : ¬ (n₁ + n₂ < n₁) := by omega
    rw [Nat.add_succ]
    simp only [walshArrayRecords, concatPlan, hnot, ↓reduceIte, Nat.add_sub_cancel_left, ih]

theorem concatPlan_valid {ι : Type*} {p₁ p₂ : ℕ → ι → WalshArrayEntry ι} {n₁ n₂ : ℕ}
    (h₁ : ∀ t < n₁, ∀ r, (p₁ t r).Valid) (h₂ : ∀ t < n₂, ∀ r, (p₂ t r).Valid) :
    ∀ t < n₁ + n₂, ∀ r, (concatPlan p₁ n₁ p₂ t r).Valid := by
  intro t ht r
  unfold concatPlan
  split_ifs with h
  · exact h₁ t h r
  · exact h₂ (t - n₁) (by omega) r

theorem exactInterval_congr_plan {ι : Type*} [Fintype ι]
    {p₁ p₂ : ℕ → ι → WalshArrayEntry ι} {s n : ℕ}
    (h : ∀ t < n, p₁ (s + t) = p₂ (s + t)) :
    exactInterval (fun t => walshArrayOperator (p₁ t)) s n =
      exactInterval (fun t => walshArrayOperator (p₂ t)) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exactInterval, h n (Nat.lt_succ_self n), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

theorem exactInterval_shift_plan {ι : Type*} [Fintype ι]
    (p₁ p₂ : ℕ → ι → WalshArrayEntry ι) (s₁ s₂ n : ℕ)
    (h : ∀ t < n, p₁ (s₁ + t) = p₂ (s₂ + t)) :
    exactInterval (fun t => walshArrayOperator (p₁ t)) s₁ n =
      exactInterval (fun t => walshArrayOperator (p₂ t)) s₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exactInterval, h n (Nat.lt_succ_self n), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

theorem walshArraySchedule_shift {ι : Type*} [Fintype ι]
    {p₁ p₂ : ℕ → ι → WalshArrayEntry ι} {A : ℝ} {B d s₁ s₂ len : ℕ}
    (h : ∀ t < len, p₁ (s₁ + t) = p₂ (s₂ + t))
    (hs : WalshArraySchedule p₁ A B d s₁ len) :
    WalshArraySchedule p₂ A B d s₂ len := by
  induction d generalizing s₁ s₂ len with
  | zero =>
    obtain ⟨fits, hnorm⟩ := hs
    refine ⟨fits, fun t ht => ?_⟩
    rw [← h t ht]
    exact hnorm t ht
  | succ d ih =>
    obtain ⟨ls, rfl, fits, items⟩ := hs
    refine ⟨ls, rfl, fits, fun i => ?_⟩
    have htake : (ls.take i.val).sum + ls.get i ≤ ls.sum := by
      have hsplit : ls = ls.take i.val ++ ls.get i :: ls.drop (i.val + 1) := by
        rw [List.get_eq_getElem]
        simpa [List.take_append_getElem] using (List.take_append_drop (i.val + 1) ls).symm
      conv_rhs => rw [hsplit]
      rw [List.sum_append, List.sum_cons]
      omega
    rcases items i with ⟨hl, hn⟩ | ⟨hchild, hcontr⟩
    · left
      refine ⟨hl, ?_⟩
      have hlt : (ls.take i.val).sum < ls.sum := by omega
      have heq := h (ls.take i.val).sum hlt
      rwa [← heq]
    · right
      have hseg : ∀ t < ls.get i,
          p₁ (s₁ + (ls.take i.val).sum + t) = p₂ (s₂ + (ls.take i.val).sum + t) := by
        intro t ht
        have := h ((ls.take i.val).sum + t) (by omega)
        simpa [Nat.add_assoc] using this
      refine ⟨ih hseg hchild, ?_⟩
      rw [← exactInterval_shift_plan p₁ p₂ (s₁ + (ls.take i.val).sum) (s₂ + (ls.take i.val).sum)
        (ls.get i) hseg]
      exact hcontr

/-- A single contiguous trajectory segment on `Fin m` records. -/
abbrev WalshTrajectorySegment (m : ℕ) :=
  Σ _len : ℕ, ℕ → Fin m → WalshArrayEntry (Fin m)

/-- Total instruction count of a list of trajectory segments. -/
def concatSegmentsLen {m : ℕ} (segs : List (WalshTrajectorySegment m)) : ℕ :=
  (segs.map Sigma.fst).sum

/-- Flattened instruction plan obtained by executing a list of trajectory segments
in order. -/
def concatSegmentsPlan {m : ℕ} :
    List (WalshTrajectorySegment m) → ℕ → Fin m → WalshArrayEntry (Fin m)
  | [] => fun _ r => .copy r
  | seg :: rest => concatPlan seg.2 seg.1 (concatSegmentsPlan rest)

theorem walshArrayRecords_concatSegments {m k : ℕ}
    (segs : List (WalshTrajectorySegment m)) (initial : Fin m → Record k) :
    walshArrayRecords (concatSegmentsPlan segs) initial (concatSegmentsLen segs) =
      segs.foldl (fun st seg => walshArrayRecords seg.2 st seg.1) initial := by
  induction segs generalizing initial with
  | nil => rfl
  | cons seg rest ih =>
    change walshArrayRecords (concatPlan seg.2 seg.1 (concatSegmentsPlan rest)) initial
      (seg.1 + concatSegmentsLen rest) = _
    rw [walshArrayRecords_concatPlan, ih]
    rfl

theorem concatSegments_valid {m : ℕ} (segs : List (WalshTrajectorySegment m))
    (hvalid : ∀ seg ∈ segs, ∀ t < seg.1, ∀ r, (seg.2 t r).Valid) :
    ∀ t < concatSegmentsLen segs, ∀ r, (concatSegmentsPlan segs t r).Valid := by
  induction segs with
  | nil => intro t ht; simp [concatSegmentsLen] at ht
  | cons seg rest ih =>
    exact concatPlan_valid
      (hvalid seg (List.mem_cons_self ..))
      (ih (fun s hs => hvalid s (List.mem_cons_of_mem seg hs)))

theorem concatSegmentsPlan_at {m : ℕ} (segs : List (WalshTrajectorySegment m))
    (i : Fin segs.length) {t : ℕ} (ht : t < (segs.get i).1) :
    concatSegmentsPlan segs (((segs.map Sigma.fst).take i.val).sum + t) =
      (segs.get i).2 t := by
  induction segs with
  | nil => exact Fin.elim0 i
  | cons seg rest ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.take_zero, List.sum_nil, zero_add, List.get_eq_getElem,
        List.getElem_cons_zero] at ht ⊢
      simp [concatSegmentsPlan, concatPlan, ht]
    | succ idx =>
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.get_eq_getElem,
        List.getElem_cons_succ] at ht ⊢
      have hnot : ¬ (seg.1 + (((rest.map Sigma.fst).take idx).sum + t) < seg.1) := by omega
      simp only [concatSegmentsPlan, concatPlan, Nat.add_assoc, hnot, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact ih ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩ ht

/-- Lift a list of certified trajectory segments into a `WalshArraySchedule` at
rank `d + 1`. Each segment is either a single elementary stage of norm `≤ A` or
a contracting rank-`d` `WalshArraySchedule`. -/
theorem concatSegments_schedule {m : ℕ} (segs : List (WalshTrajectorySegment m))
    (A : ℝ) (B d : ℕ) (hfit : segs.length ≤ B)
    (hsegs : ∀ i : Fin segs.length,
      let seg := segs.get i
      (seg.1 = 1 ∧ ‖walshArrayOperator (seg.2 0)‖ ≤ A) ∨
      (WalshArraySchedule seg.2 A B d 0 seg.1 ∧
        ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ ≤ 1)) :
    WalshArraySchedule (concatSegmentsPlan segs) A B (d + 1) 0 (concatSegmentsLen segs) := by
  refine ⟨segs.map Sigma.fst, rfl, by simpa using hfit, fun i => ?_⟩
  let idx : Fin segs.length := ⟨i.val, by simpa using i.isLt⟩
  have hlen : (segs.map Sigma.fst).get i = (segs.get idx).1 := by
    simp [idx]
  have hseg : ∀ t < (segs.get idx).1,
      (segs.get idx).2 (0 + t) =
        concatSegmentsPlan segs (0 + ((segs.map Sigma.fst).take i.val).sum + t) := by
    intro t ht
    simpa [idx] using (concatSegmentsPlan_at segs idx ht).symm
  rcases hsegs idx with ⟨h1, hnorm⟩ | ⟨hsched, hcontr⟩
  · left
    refine ⟨hlen.trans h1, ?_⟩
    have heq : (segs.get idx).2 0 =
        concatSegmentsPlan segs (0 + ((segs.map Sigma.fst).take i.val).sum) := by
      simpa using hseg 0 (by omega)
    rw [← heq]
    exact hnorm
  · right
    rw [hlen]
    refine ⟨walshArraySchedule_shift hseg hsched, ?_⟩
    rw [← exactInterval_shift_plan (segs.get idx).2 (concatSegmentsPlan segs)
      0 (0 + ((segs.map Sigma.fst).take i.val).sum) (segs.get idx).1 hseg]
    exact hcontr

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
