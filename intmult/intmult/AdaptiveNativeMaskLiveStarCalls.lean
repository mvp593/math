/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveCoefficientDispatch
import AdaptiveNativeLedgerGeometry
import AdaptiveNativeFrame

/-!
# The least-valuation star schedule, its reached geometry, and the actual child packets of the
first pivot batch

The production pivot batch is `3*r` nested star batches (`ReductionOutput.Spec M (3*r)`, bundled by
`pivotReductionCert`), and `PivotBatchSpec.uses` is *data*: a producer may compute the child list
from the coefficients it emits.  The least-valuation replacement of
`AdaptiveNativeStarStage` emits a different, **ordered** star schedule with `≤ 8*r` batches
(`generateStarStageData_reduce_spec`), whose flattened order is still exactly the alternative's
emitted order.  This module

1. records that ordered schedule together with its **reached geometry** (§1): the first batch of a
   step is the row clear of the reached matrix, at the reached addresses;
2. turns the schedule into **actual child packets of one wide frame's main band** (§2), with the
   exact slot layout (`Cut.leftOffset = fragment + k * slotWidth`), exact widths
   (`q.n = slotWidth`), the exact recursive chain of `Cut.schedule`, the exact contraction
   `q.n * interchangeArity ≤ p.n`, the exact volume sum, and the exact match between the ledger's
   `slotWidth` and the pivot spec's `slotWidth` (`starUses_width_le`);
3. proves the **resource inequality that decides 8r versus 3r** (§3): `m` main children of width
   `slotWidth` fit exactly when `m ≤ interchangeArity`, so the star schedule needs
   `8*r ≤ interchangeArity parameter p.n` (not the production `3*r`), and the width-selected arity
   supplies it past the explicit threshold `2^((2^parameter * clog 2 (8*r))^2)`.  The charge side is
   settled too: the star schedule's volume sum is `8*r`-fold while the `3*r` certificate only
   affords `3*r`, so the `MainSlotCertificate` multiplier has to grow by the factor `8/3`.

Nothing here supplies a matrix, a pivot, a schedule or a certificate: the schedule is the computed
`lvStarCut`/`lvStarReduction` recursion, the pivot is the selector's, and the child packets are
`Cut.request`s of the parent bank at the frame's own slot width.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStarCalls

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangeNativeStarStage
open AdaptiveTape.InterchangeNativeMaskLiveCoefficientDispatch
open AdaptiveTape.NativeLedger
open Matrix Matrix.TransvectionStruct

/-! ## 1. The ordered star schedule and its reached geometry -/

section Schedule

variable {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M)

/-- **The emitted star schedule is least-valuation and ordered**: each level's cut is
`stepStarCut` of the reached matrix, and the flattened batch order is exactly the alternative's
emitted order. -/
theorem starSchedule_left_order :
    (lvStarReduction r M hM).leftStar.flatten = (lvReductionOutput r M hM).left.flatten :=
  (lvStarReduction r M hM).flatten_left

theorem starSchedule_right_order :
    (lvStarReduction r M hM).rightStar.flatten = (lvReductionOutput r M hM).right.flatten :=
  (lvStarReduction r M hM).flatten_right

/-- Every emitted batch of the schedule is a star batch. -/
theorem starSchedule_isStar_left :
    ∀ s ∈ (lvStarReduction r M hM).leftStar, IsStar s :=
  (lvStarReduction r M hM).isStar_left

theorem starSchedule_isStar_right :
    ∀ s ∈ (lvStarReduction r M hM).rightStar, IsStar s :=
  (lvStarReduction r M hM).isStar_right

/-- **The `8*r` count**: at most `4*r` batches per side. -/
theorem starSchedule_count :
    (lvStarReduction r M hM).leftStar.length ≤ 4 * r ∧
      (lvStarReduction r M hM).rightStar.length ≤ 4 * r ∧
      (lvStarReduction r M hM).leftStar.length + (lvStarReduction r M hM).rightStar.length ≤ 8 * r := by
  have h := generateStarStageData_reduce_spec 0 0 r M hM
  rw [generateStarStageData_reduceAddressLV_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The emitted coefficient stream is unchanged by the cut**, in order: the star schedule emits
the same transvection scalars as the alternative's plain reduction output. -/
theorem starSchedule_stream_order :
    (lvStarReduction r M hM).leftStar.flatten.map TransvectionStruct.c ++
        (lvStarReduction r M hM).rightStar.flatten.map TransvectionStruct.c =
      (lvReductionOutput r M hM).left.flatten.map TransvectionStruct.c ++
        (lvReductionOutput r M hM).right.flatten.map TransvectionStruct.c := by
  have h := generateStarStageData_reduce_spec 0 0 r M hM
  rw [generateStarStageData_reduceAddressLV_eq] at h
  exact h.2.2.2.2

/-- **The star schedule performs the same reduction**: its matrix image is the diagonal of the same
residue stream. -/
theorem starSchedule_matrix :
    ((lvStarReduction r M hM).leftStar.flatten.map toMatrix).prod * M *
        (((lvStarReduction r M hM).rightStar.flatten.map toMatrix).prod) =
      Matrix.diagonal (lvStarReduction r M hM).base.diagonal := by
  have h := generateStarStageData_reduce_spec 0 0 r M hM
  rw [generateStarStageData_reduceAddressLV_eq] at h
  exact h.2.2.2.1

end Schedule

/-- **Ordered, at the step level**: the star cut of one level flattens to exactly the step's own
emitted order. -/
theorem stepStarCut_flatten_left {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    (stepStarCut M hM).1.flatten = (stepPivot M hM).1.flatten := by
  cases h : selectLeastPivot M hM with
  | none => simp [stepStarCut, stepPivot, stepOutput, h]
  | some p =>
    obtain ⟨i0, j0⟩ := p
    simp [stepStarCut, stepPivot, stepOutput, h, flatten_map_singleton]

theorem stepStarCut_flatten_right {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    (stepStarCut M hM).2.flatten = (stepPivot M hM).2.flatten := by
  cases h : selectLeastPivot M hM with
  | none => simp [stepStarCut, stepPivot, stepOutput, h]
  | some p =>
    obtain ⟨i0, j0⟩ := p
    simp [stepStarCut, stepPivot, stepOutput, h, flatten_map_singleton]

/-- **The reached geometry of the first batch.**  The first star batch of a step is the row clear of
the *reached* matrix, and each of its transvections sits at the reached address `(inl i ← inr ())`
with the reached coefficient. -/
theorem stepStarCut_first_batch_geometry {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)
    {i0 j0 : Fin r ⊕ Unit} (hsel : selectLeastPivot M hM = some (i0, j0)) :
    (stepStarCut M hM).1.head? = some (clearRowStructs (reached M i0 j0)) ∧
      (clearRowStructs (reached M i0 j0)).map (fun a => a.i) =
        List.ofFn (fun i : Fin r => Sum.inl i) ∧
      (clearRowStructs (reached M i0 j0)).map (fun a => a.j) =
        List.replicate r (Sum.inr ()) ∧
      (clearRowStructs (reached M i0 j0)).map (fun a => a.c) =
        List.ofFn (fun i : Fin r => cornerRatio (reached M i0 j0) i) ∧
      IsStar (clearRowStructs (reached M i0 j0)) :=
  ⟨stepStarCut_left_head M hM hsel, clearRowStructs_targets _,
    clearRowStructs_sources _, clearRowStructs_coeffs _, clearRowStructs_star _⟩

/-- The first batch is a single star: it emits exactly `r` transvections. -/
theorem stepStarCut_first_batch_length {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)
    {i0 j0 : Fin r ⊕ Unit} (_hsel : selectLeastPivot M hM = some (i0, j0)) :
    (clearRowStructs (reached M i0 j0)).length = r := by
  simp [clearRowStructs]

/-! ## 2. The actual child packets of one main band -/

/-- **`m` main-band cuts of one width**, following the leading fragment.  This is the main-band
sibling of `Cut.reserveCuts`: cut `k` selects `[fragment + k*width, fragment + (k+1)*width)` in both
binary fields. -/
def mainCuts {n : ℕ} (fragment m width : ℕ) (fit : fragment + m * width ≤ n) : List (Cut n) :=
  (List.finRange m).map (fun k : Fin m =>
    let bound : fragment + k.val * width + width ≤ n := by
      have h1 : k.val * width + width ≤ m * width := by
        have hstep := Nat.mul_le_mul_right width (Nat.succ_le_of_lt k.isLt)
        rwa [Nat.succ_mul] at hstep
      omega
    ⟨fragment + k.val * width, fragment + k.val * width, width, bound, bound⟩)

theorem mainCuts_length {n fragment m width : ℕ} (fit : fragment + m * width ≤ n) :
    (mainCuts fragment m width fit).length = m := by
  simp [mainCuts]

/-- A list of cuts of one constant width maps to a replicate of that width. -/
theorem map_width_eq_replicate {n width : ℕ} :
    ∀ (l : List (Cut n)), (∀ c ∈ l, c.width = width) →
      l.map Cut.width = List.replicate l.length width
  | [], _ => by simp
  | a :: l, h => by
    have ha : a.width = width := h a List.mem_cons_self
    have hl : ∀ c ∈ l, c.width = width := fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.length_cons]
    rw [ha, map_width_eq_replicate l hl]
    rfl

/-- **The exact layout**: cut `k` reads `[fragment + k*width, fragment + (k+1)*width)` in both the
left and the right binary field, at offset `fragment + k*width`. -/
theorem mainCuts_geometry {n fragment m width : ℕ} (fit : fragment + m * width ≤ n) :
    ∀ c ∈ mainCuts fragment m width fit,
      ∃ k, k < m ∧ c.leftOffset = fragment + k * width ∧
        c.rightOffset = fragment + k * width ∧ c.width = width := by
  intro c hc
  rw [mainCuts, List.mem_map] at hc
  obtain ⟨k, -, hkc⟩ := hc
  subst hkc
  exact ⟨k.val, k.isLt, rfl, rfl, rfl⟩

theorem mainCuts_width_each {n fragment m width : ℕ} (fit : fragment + m * width ≤ n) :
    ∀ c ∈ mainCuts fragment m width fit, c.width = width := by
  intro c hc
  obtain ⟨k, -, -, -, hw⟩ := mainCuts_geometry fit c hc
  exact hw

theorem mainCuts_widths {n fragment m width : ℕ} (fit : fragment + m * width ≤ n) :
    (mainCuts fragment m width fit).map Cut.width = List.replicate m width := by
  rw [map_width_eq_replicate _ (mainCuts_width_each fit), mainCuts_length]

/-- **The actual child packets of the main band**: the calls `Cut.schedule` issues for the `m` main
cuts, each a genuine `Packet` with its own header, bits and exact width. -/
noncomputable def starMainCalls (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) : List Packet :=
  ((Cut.schedule q
    (mainCuts fragment m (slotWidth parameter q.n fragment) fit)).1).map Slice.child

theorem starMainCalls_length (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) :
    (starMainCalls parameter q fragment m fit).length = m := by
  rw [starMainCalls, schedule_length, mainCuts_length]

/-- Every emitted child of the band has exactly the slot width. -/
theorem starMainCalls_n (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) {s : Packet}
    (hs : s ∈ starMainCalls parameter q fragment m fit) :
    s.n = slotWidth parameter q.n fragment := by
  rw [starMainCalls] at hs
  have h1 : s.n ∈ ((Cut.schedule q
      (mainCuts fragment m (slotWidth parameter q.n fragment) fit)).1.map Slice.child).map
        Packet.n := List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [schedule_widths, mainCuts_widths] at h1
  exact List.eq_of_mem_replicate h1

/-- **The recursive chain of the band**: the calls are consumed one at a time, each child's reply
being the next child's payload — production's `Chain` shape, at the frame's own payload function
`Slice.payload` (`= Strip.stripe q.rows (send ∘ q.bits)`). -/
theorem starMainCalls_chain (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) :
    InterchangeBatch.Chain (fun s : Slice => Slice.payload s.parent) (fun s => s.child.output)
      (Slice.payload q)
      (Cut.schedule q (mainCuts fragment m (slotWidth parameter q.n fragment) fit)).1
      (Slice.payload (Cut.schedule q
        (mainCuts fragment m (slotWidth parameter q.n fragment) fit)).2) :=
  (Cut.schedule_spec q (mainCuts fragment m (slotWidth parameter q.n fragment) fit)).1

/-- **The exact contraction** of every star child: the width times the slot arity is inside the
parent. -/
theorem starMainCalls_contract (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) {s : Packet}
    (hs : s ∈ starMainCalls parameter q fragment m fit) :
    s.n * interchangeArity parameter q.n ≤ q.n := by
  rw [starMainCalls_n parameter q fragment m fit hs]
  have hcap : slotWidth parameter q.n fragment * slotCount parameter q.n ≤ q.n - fragment := by
    rw [slotWidth, slotCount]
    exact Nat.div_mul_le_self _ _
  have harity : interchangeArity parameter q.n ≤ slotCount parameter q.n := by
    simp only [slotCount, frameArity]
    omega
  have h1 : slotWidth parameter q.n fragment * interchangeArity parameter q.n ≤
      slotWidth parameter q.n fragment * slotCount parameter q.n :=
    Nat.mul_le_mul_left _ harity
  omega

/-- The exact per-child volume bound of the band schedule. -/
theorem starMainCalls_volume_le (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) {s : Packet}
    (hs : s ∈ starMainCalls parameter q fragment m fit) :
    AdaptivePacketDirect.volume s + 1 ≤
      scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) :=
  schedule_volume_le _ hs

theorem list_sum_le_length_mul {α : Type} {l : List α} {f : α → ℕ} {C : ℕ}
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : f a ≤ C := h a List.mem_cons_self
    have hl : ∀ x ∈ l, f x ≤ C := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih' := ih hl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc f a + (l.map f).sum ≤ C + l.length * C := Nat.add_le_add ha ih'
      _ = (l.length + 1) * C := by rw [Nat.succ_mul, Nat.add_comm]

/-- **The actual charge of the `m` star children**: the volume sum is `m`-fold the schedule's
child-volume factor. -/
theorem starMainCalls_volume_sum (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ)
    (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) :
    ((starMainCalls parameter q fragment m fit).map
        (fun s => AdaptivePacketDirect.volume s)).sum ≤
      m * (scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1)) := by
  have hbound : ∀ s ∈ starMainCalls parameter q fragment m fit,
      AdaptivePacketDirect.volume s ≤
        scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) := fun s hs =>
    Nat.le_of_succ_le (starMainCalls_volume_le parameter q fragment m fit hs)
  have h := list_sum_le_length_mul (l := starMainCalls parameter q fragment m fit)
    (f := fun s => AdaptivePacketDirect.volume s) hbound
  rw [starMainCalls_length parameter q fragment m fit] at h
  exact h

/-- A real-valued list bound of the `length`-times-constant shape. -/
theorem list_sum_real_le_length_mul {α : Type} {l : List α} {f : α → ℝ} {C : ℝ}
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : f a ≤ C := h a List.mem_cons_self
    have hl : ∀ x ∈ l, f x ≤ C := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih' := ih hl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith

/-- **The child-volume charge in the certificate's own currency.**  Every star child's volume is at
most `2*scheduleVolumeConst` times the parent's, which is exactly the shape `MainSlotCertificate`'s
`child_volume` field asks for. -/
theorem starMainCalls_child_volume (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) {s : Packet}
    (hs : s ∈ starMainCalls parameter q fragment m fit) :
    ((AdaptivePacketDirect.volume s : ℕ) : ℝ) ≤
      (2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ) :=
  volume_le_two_mul_mul (starMainCalls_volume_le parameter q fragment m fit hs)

/-- **The actual charge of the `m` star children, in `MainSlotCertificate` currency**: the volume
sum is the child count times the per-child constant times the parent's volume. -/
theorem starMainCalls_sum_volume_real (parameter : ℕ) (q : Packet) (fragment : ℕ)
    (m : ℕ) (fit : fragment + m * slotWidth parameter q.n fragment ≤ q.n) :
    ((starMainCalls parameter q fragment m fit).map
        (fun s => ((AdaptivePacketDirect.volume s : ℕ) : ℝ))).sum ≤
      (m : ℝ) * ((2 * (scheduleVolumeConst : ℝ)) *
        ((AdaptivePacketDirect.volume q : ℕ) : ℝ)) := by
  have h := list_sum_real_le_length_mul
    (l := starMainCalls parameter q fragment m fit)
    (f := fun s => ((AdaptivePacketDirect.volume s : ℕ) : ℝ))
    (C := (2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ))
    (fun s hs => starMainCalls_child_volume parameter q fragment m fit hs)
  rw [starMainCalls_length parameter q fragment m fit] at h
  exact h

/-! ## 3. The resource inequality: `8*r` children versus the production `3*r` -/

/-- **The exact capacity of the main band**: `m` children of width `slotWidth` fit in front of the
edge block exactly when `m ≤ slotCount`. -/
theorem mainCalls_fit_of_slotCount {parameter n fragment m : ℕ} (hfr : fragment ≤ n)
    (hm : m ≤ slotCount parameter n) : fragment + m * slotWidth parameter n fragment ≤ n := by
  have hcap : slotCount parameter n * slotWidth parameter n fragment ≤ n - fragment := by
    rw [slotWidth, slotCount, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmono : m * slotWidth parameter n fragment ≤
      slotCount parameter n * slotWidth parameter n fragment := Nat.mul_le_mul_right _ hm
  have h2 : m * slotWidth parameter n fragment ≤ n - fragment := hmono.trans hcap
  omega

/-- In particular `m ≤ interchangeArity` (the number of main slots) is enough. -/
theorem mainCalls_fit_of_arity {parameter n fragment m : ℕ} (hfr : fragment ≤ n)
    (hm : m ≤ interchangeArity parameter n) : fragment + m * slotWidth parameter n fragment ≤ n := by
  refine mainCalls_fit_of_slotCount hfr ?_
  have hle : interchangeArity parameter n ≤ slotCount parameter n := by
    simp only [slotCount, frameArity]
    omega
  omega

/-- **The star schedule's own demand**: `8*r` main children of width `slotWidth` fit as soon as
`8*r ≤ interchangeArity`. -/
theorem starCalls_fit_of_arity {parameter n fragment r : ℕ} (hfr : fragment ≤ n)
    (h : 8 * r ≤ interchangeArity parameter n) :
    fragment + 8 * r * slotWidth parameter n fragment ≤ n :=
  mainCalls_fit_of_arity hfr h

/-- **The honest obstruction**: an arity that merely meets the production `3*r` demand does not
meet the star schedule's `8*r` demand, so the arity-based capacity lemma
(`mainCalls_fit_of_arity`) *cannot be applied* at that arity.  (The band may still happen to fit via
the finer `slotCount` capacity; what is refuted is the arity bound.) -/
theorem star_demand_fails_at_production_arity {parameter n r : ℕ} (hr : 0 < r)
    (harity : interchangeArity parameter n ≤ 3 * r) :
    ¬ (8 * r ≤ interchangeArity parameter n) := by
  omega

/-- The production certificate's demand, for comparison. -/
theorem productionCalls_fit_of_arity {parameter n fragment r : ℕ} (hfr : fragment ≤ n)
    (h : 3 * r ≤ interchangeArity parameter n) :
    fragment + 3 * r * slotWidth parameter n fragment ≤ n :=
  mainCalls_fit_of_arity hfr h

/-- **`3*r` does not imply `8*r`**: at the arity the `3*r` certificate is sized for, the star
schedule's demand already fails. -/
theorem eight_r_not_from_three_r {r : ℕ} (hr : 0 < r) :
    3 * r ≤ 3 * r ∧ ¬ (8 * r ≤ 3 * r) := by
  refine ⟨le_rfl, ?_⟩
  omega

/-- **The width threshold that supplies the star demand.**  Past the explicit threshold
`2^((2^parameter * clog 2 (8*r))^2)` the width-selected arity is at least `8*r`. -/
theorem eight_r_le_arity_of_width {parameter n r : ℕ}
    (hwidth : 2 ^ ((2 ^ parameter * Nat.clog 2 (8 * r)) ^ 2) ≤ n) :
    8 * r ≤ interchangeArity parameter n :=
  interchangeArity_ge_of_width_ge (b := parameter) (w := n) (target := 8 * r) hwidth

/-- **The star schedule fits at the width-selected arity**, unconditionally in the fragment. -/
theorem starCalls_fit_of_width {parameter n fragment r : ℕ} (hfr : fragment ≤ n)
    (hwidth : 2 ^ ((2 ^ parameter * Nat.clog 2 (8 * r)) ^ 2) ≤ n) :
    fragment + 8 * r * slotWidth parameter n fragment ≤ n :=
  starCalls_fit_of_arity hfr (eight_r_le_arity_of_width hwidth)

/-- **The charge comparison**: at any positive single-child charge the `8*r` schedule strictly
exceeds the `3*r` budget. -/
theorem three_r_charge_lt_eight_r (r V : ℕ) (hr : 0 < r) (hV : 0 < V) :
    3 * r * V < 8 * r * V := by
  have h3 : 3 * r < 8 * r := by omega
  exact Nat.mul_lt_mul_of_pos_right h3 hV

/-- The same, in the real-valued `MainSlotCertificate` currency: the star schedule's charge sum is
strictly above what a `3*r` main multiplier can pay. -/
theorem three_r_charge_lt_eight_r_real (r V : ℕ) (hr : 0 < r) (hV : 0 < V) :
    ((3 * r : ℕ) : ℝ) * (V : ℝ) < ((8 * r : ℕ) : ℝ) * (V : ℝ) := by
  have h3 : (3 * r : ℕ) < 8 * r := by omega
  have h3' : ((3 * r : ℕ) : ℝ) < ((8 * r : ℕ) : ℝ) := by exact_mod_cast h3
  have hV' : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  exact mul_lt_mul_of_pos_right h3' hV'

/-! ## 4. The child packets are the pivot spec's slots -/

/-- **The ledger's slot width is the pivot spec's slot width.**  The frame's `slotWidth`
(`NativeLedger`, at `frameReserve`/`frameArity`) is definitionally the pivot spec's slot width
(`InterchangeFrameExec.slotWidth`, at `stageReserve`/`stageArity`). -/
theorem ledgerSlotWidth_eq_stageSlotWidth (parameter n fragment : ℕ) :
    NativeLedger.slotWidth parameter n fragment =
      InterchangeFrameExec.slotWidth n fragment
        (stageReserve parameter n) (stageArity parameter n) := by
  have hprime : framePrime parameter n = stagePrime parameter n := rfl
  have hradix : frameRadix parameter n = stageRadixExponent parameter n := rfl
  have hres : frameReserve parameter n = stageReserve parameter n := by
    rw [frameReserve, stageReserve_eq_hammingReserve, hprime, hradix]
  have harity : frameArity parameter n = stageArity parameter n := rfl
  simp only [NativeLedger.slotWidth, InterchangeFrameExec.slotWidth, hres, harity]

/-- **The star children meet the pivot spec's `width_le`**: every emitted child of the band is no
wider than the stage's slot width, so `buildPivotStage_calls_contract` applies to them. -/
theorem starUses_width_le {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    (i : InterchangeFrameExec.WidePacket cutoff)
    (m : ℕ)
    (fit : fragment i + m * slotWidth parameter i.1.n (fragment i) ≤ i.1.n)
    {s : Packet}
    (hs : s ∈ starMainCalls parameter i.1 (fragment i) m fit) :
    s.n ≤ InterchangeFrameExec.slotWidth i.1.n (fragment i)
      (stageReserve parameter i.1.n) (stageArity parameter i.1.n) := by
  rw [← ledgerSlotWidth_eq_stageSlotWidth]
  exact Nat.le_of_eq (starMainCalls_n parameter i.1 (fragment i) m fit hs)

end InterchangeNativeMaskLiveStarCalls
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
