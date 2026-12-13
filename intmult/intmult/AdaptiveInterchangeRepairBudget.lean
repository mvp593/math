/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SpectralRepair

/-!
# Polynomial budget for the generated spectral-repair task

`generatedSpectrumRepair_bounded` (`SpectralRepair.lean`) is stated with a chain of
`let`-bound local definitions.  This module re-exposes every one of them as a stand-alone
function and proves that the time and space budgets of the resulting `BoundedTask` are
bounded by `256 * (P ^ 5 * W)`, where

* `P = pre + width + gap + suffix + count + 1` encodes the slot dimensions, and
* `W = size p.val.2 + 1` is the (live) bank volume.

There is **no** `2 ^ m` factor: the only exponential in the construction is the suffix
power `2 ^ ((count - 1 - j) * width) * suffix`, bounded by the actual bank volume
`size p.val.2` through the structural hypothesis of `SpectralRepairInput`
(see `repair_bank_volume_le`).

`FrameStage.ofBoundedTask` (`AdaptiveInterchangeFrameExec.lean`) charges a single
constant `C` against both budgets and against the return-depth bound, so
`repair_time_le` and `repair_space_le` below immediately give the polynomial bounds for
`streamingSpectralRepair_stage.work`, `.cells` and `.stack` used in
`AdaptiveInterchangeStreamingPredictor.lean`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open scoped BigOperators

namespace InterchangeStreamingPredictor

open AdaptiveTape

/-! ## 1. The `let`-bound witness of `generatedSpectrumRepair_bounded` -/

/-- Encoded dimension header of the compact slot schedule. -/
def repairDim (d : CompactBlockDimensions) :
    (Tally × Tally) × (Tally × Tally × Tally) :=
  ((tally d.count, tally d.width), (tally d.pre, tally d.gap, tally d.suffix))

/-- Merged correction bank. -/
def repairBank (p : SpectralRepairInput) : List Grid.S :=
  assembleSpectrumRepair p.val.2

/-- Compact cutoff descriptors of the schedule. -/
def repairCompact (p : SpectralRepairInput) : List CompactSlotRouteHeader :=
  compactSlotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap p.val.1.suffix p.val.1.count

/-- Expanded cutoff descriptors (the schedule actually executed). -/
def repairForward (p : SpectralRepairInput) : List (Tally × SeparatedBitHeader) :=
  slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap p.val.1.suffix p.val.1.count

/-- Expansion of the compact descriptors. -/
def repairExpanded (p : SpectralRepairInput) : List (Tally × SeparatedBitHeader) :=
  (repairCompact p).map expandCompactSlotRouteHeader

/-- Parked stack of the reframe step. -/
def repairOrder (p : SpectralRepairInput) : ℕ :=
  size (repairForward p, repairBank p)

/-- Generation budget of the compact schedule. -/
def repairGenBudget (p : SpectralRepairInput) : ℕ :=
  size (repairDim p.val.1) + compactBlockCapacity p.val.1 + 1

/-- Generation time of the compact schedule. -/
def repairGenTime (p : SpectralRepairInput) : ℕ :=
  repairGenBudget p * (p.val.1.count + 1) + size (repairCompact p) +
    size (repairExpanded p) +
    ∑ j ∈ Finset.range (repairCompact p).length,
      (((repairCompact p)[j]?.map compactSlotRouteCost).getD 0)

/-- Generation space of the compact schedule. -/
def repairGenSpace (p : SpectralRepairInput) : ℕ :=
  max (repairGenBudget p)
    (size (repairCompact p) + size (repairExpanded p) +
      ((repairCompact p).map compactSlotRouteCost).sum)

/-- Bank volume of one signed spectral schedule. -/
def repairVolume (p : SpectralRepairInput) : ℕ :=
  signedSpectrumScheduleVolume (repairForward p).reverse (repairBank p)

/-- Time of the signed spectral schedule. -/
def repairStageTime (p : SpectralRepairInput) : ℕ :=
  ((repairVolume p + 1) * p.val.1.width + 1) * (repairForward p).reverse.length +
    size (repairForward p).reverse

/-- Space of the signed spectral schedule. -/
def repairStageSpace (p : SpectralRepairInput) : ℕ :=
  repairVolume p + size (repairForward p).reverse

/-- Cost of the bank/dimension reframe. -/
def repairReframe (p : SpectralRepairInput) : ℕ :=
  size (repairBank p, repairDim p.val.1)

/-- Time budget of `generatedSpectrumRepair_bounded`. -/
def repairTime (p : SpectralRepairInput) : ℕ :=
  size p.val.2 + repairReframe p + (repairGenTime p + repairOrder p + repairStageTime p)

/-- Space budget of `generatedSpectrumRepair_bounded`. -/
def repairSpace (p : SpectralRepairInput) : ℕ :=
  max (max (size p.val.2 + size (repairDim p.val.1)) (repairReframe p + repairReframe p))
    (max (max (repairGenSpace p + size (repairBank p)) (repairOrder p + repairOrder p))
      (repairStageSpace p))

/-- Input tree of the repair task. -/
def repairInput (p : SpectralRepairInput) : Tree :=
  send (p.val.2, repairDim p.val.1)

/-- Output tree of the repair task. -/
def repairOutput (p : SpectralRepairInput) : Tree :=
  send (runStages (signedSpectrumStage true) (repairForward p).reverse (repairBank p))

/-- The witness of `generatedSpectrumRepair_bounded`, restated through the explicit
definitions above (definitionally equal to the original `let`-chain). -/
theorem repair_task :
    BoundedTask (fun p : SpectralRepairInput => repairTime p)
      (fun p => repairSpace p) (fun p => repairInput p) (fun p => repairOutput p) := by
  simpa only [repairTime, repairSpace, repairInput, repairOutput, repairDim, repairBank,
    repairCompact, repairForward, repairExpanded, repairOrder, repairGenBudget,
    repairGenTime, repairGenSpace, repairVolume, repairStageTime, repairStageSpace,
    repairReframe] using generatedSpectrumRepair_bounded

/-! ## 2. Size and counting lemmas -/

theorem repair_list_length_le_size {α : Type*} [Codec α] (xs : List α) :
    xs.length ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, size_cons]
    omega

theorem repair_size_list_le_of_forall {α : Type*} [Codec α] (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, size x ≤ M) :
    size xs ≤ xs.length * (M + 1) + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [size_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem repair_size_list_eq {α : Type*} [Codec α] (xs : List α) :
    size xs = (xs.map size).sum + xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [size_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem repair_size_reverse {α : Type*} [Codec α] (xs : List α) :
    size xs.reverse = size xs := by
  rw [repair_size_list_eq, repair_size_list_eq, List.length_reverse]
  have h : (xs.reverse.map size).sum = (xs.map size).sum := by
    rw [List.map_reverse]
    exact (List.reverse_perm (xs.map size)).sum_eq
  rw [h]

theorem repair_list_sum_map_le {α : Type*} (f : α → ℕ) (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- The indexed sum of `getElem?`-costs of a list is the plain sum of the costs. -/
theorem repair_sum_range_getD {α : Type*} (f : α → ℕ) (l : List α) :
    (∑ j ∈ Finset.range l.length, ((l[j]?.map f).getD 0)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [ih]
    omega

theorem repair_pow_le {P W k : ℕ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hk : k ≤ 5) :
    P ^ k ≤ P ^ 5 * W := by
  calc P ^ k ≤ P ^ 5 := Nat.pow_le_pow_right (by omega) hk
    _ = P ^ 5 * 1 := (Nat.mul_one _).symm
    _ ≤ P ^ 5 * W := Nat.mul_le_mul_left _ hW

theorem repair_pow_mul_le {P W k : ℕ} (_hP : 1 ≤ P) (_hW : 1 ≤ W) (hk : k ≤ 5) :
    P ^ k * W ≤ P ^ 5 * W :=
  Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by omega) hk)

/-! ## 3. The bank is bounded by the live volume -/

theorem repair_size_gridS_le_of_width (xs : List Grid.S) (w : ℕ)
    (h : ∀ x ∈ xs, x.2.length = w) :
    size xs ≤ xs.length * (2 * w + 5) + 1 := by
  apply repair_size_list_le_of_forall
  intro x hx
  rw [Grid.sign_area]
  have hxw := h x hx
  dsimp only [Grid.dept] at hxw ⊢
  omega

theorem repair_size_gridS_ge_of_width (xs : List Grid.S) (w : ℕ)
    (h : ∀ x ∈ xs, x.2.length = w) :
    xs.length * (2 * w + 4) + 1 ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [size_cons, List.length_cons, Nat.succ_mul]
    have hx : size x = 2 * w + 3 := by
      rw [Grid.sign_area]
      have hxw := h x (by simp)
      dsimp only [Grid.dept] at hxw ⊢
      omega
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- `size (assembleSpectrumRepair p.val.2) ≤ 2 * size p.val.2 + 1`. -/
theorem repair_bank_size_le (p : SpectralRepairInput) :
    size (repairBank p) ≤ 2 * size p.val.2 + 1 := by
  show size (assembleSpectrumRepair p.val.2) ≤ 2 * size p.val.2 + 1
  obtain ⟨_, _, halign, ⟨w, hbase, hpatch⟩, _⟩ := p.property
  obtain ⟨hlen, hunif⟩ := assembleSpectrumRepair_shape p.val.2.1 p.val.2.2 w halign hbase hpatch
  have hupper := repair_size_gridS_le_of_width (assembleSpectrumRepair p.val.2) (w + 1) hunif
  have hlower := repair_size_gridS_ge_of_width p.val.2.1 w hbase
  have hsz : size p.val.2.1 ≤ size p.val.2 := by rw [size_prod]; omega
  have hbanklen : (assembleSpectrumRepair p.val.2).length = p.val.2.1.length := hlen
  rw [hbanklen] at hupper
  have hmul : p.val.2.1.length * (2 * (w + 1) + 5) ≤
      2 * (p.val.2.1.length * (2 * w + 4)) := by
    have hle : 2 * (w + 1) + 5 ≤ 2 * (2 * w + 4) := by omega
    calc p.val.2.1.length * (2 * (w + 1) + 5)
        ≤ p.val.2.1.length * (2 * (2 * w + 4)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (p.val.2.1.length * (2 * w + 4)) := by ring
  omega

/-- Every suffix power in the compact schedule is bounded by the live bank volume. -/
theorem repair_bank_volume_le (p : SpectralRepairInput) (j : ℕ) :
    2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * p.val.1.suffix ≤ size p.val.2 := by
  obtain ⟨_, _, _, _, hshape⟩ := p.property
  have hexp : (p.val.1.count - 1 - j) * p.val.1.width ≤ p.val.1.count * p.val.1.width :=
    Nat.mul_le_mul_right _ (by omega)
  have hpow : 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) ≤
      2 ^ (p.val.1.count * p.val.1.width) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have h1 : 1 ≤ 2 ^ p.val.1.pre := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (p.val.1.count * p.val.1.width) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ p.val.1.gap := Nat.one_le_two_pow
  have hpre : 1 ≤ 2 ^ p.val.1.pre * 2 ^ (p.val.1.count * p.val.1.width) * 2 ^ p.val.1.gap :=
    Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hlen : 2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix ≤ p.val.2.1.length := by
    rw [hshape]
    calc
      2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix
          = 1 * (2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix) := (Nat.one_mul _).symm
      _ ≤ (2 ^ p.val.1.pre * 2 ^ (p.val.1.count * p.val.1.width) * 2 ^ p.val.1.gap) *
            (2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix) :=
            Nat.mul_le_mul_right _ hpre
      _ = 2 ^ p.val.1.pre * 2 ^ (p.val.1.count * p.val.1.width) * 2 ^ p.val.1.gap *
            2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix := by ring
  have hsz1 : p.val.2.1.length ≤ size p.val.2.1 := repair_list_length_le_size p.val.2.1
  have hsz2 : size p.val.2.1 ≤ size p.val.2 := by rw [size_prod]; omega
  exact (Nat.mul_le_mul_right _ hpow).trans (hlen.trans (hsz1.trans hsz2))

/-- The bank length is bounded by the live volume. -/
theorem repair_bank_length_le (p : SpectralRepairInput) :
    (repairBank p).length ≤ size p.val.2 := by
  show (assembleSpectrumRepair p.val.2).length ≤ size p.val.2
  obtain ⟨_, _, halign, _, _⟩ := p.property
  have hlen : (assembleSpectrumRepair (p.val.2.1, p.val.2.2)).length = p.val.2.1.length := by
    simp [assembleSpectrumRepair, List.length_zip, ← halign]
  have hbanklen : (assembleSpectrumRepair p.val.2).length = p.val.2.1.length := hlen
  rw [hbanklen]
  exact (repair_list_length_le_size p.val.2.1).trans (by rw [size_prod]; omega)

/-! ## 4. Entry-wise bounds for the compact and expanded schedules -/

/-- The `j`-th compact cutoff descriptor. -/
def repairCompactEntry (d : CompactBlockDimensions) (j : ℕ) : CompactSlotRouteHeader :=
  ((tally ((d.count - 1 - j) * d.width), tally d.suffix),
    ((tally (d.width - 1), tally (d.pre + j * d.width)),
      tally (d.gap + (d.count - 1) * d.width)))

/-- The `j`-th expanded cutoff descriptor. -/
def repairForwardEntry (d : CompactBlockDimensions) (j : ℕ) : Tally × SeparatedBitHeader :=
  slotBlockHeader d.pre d.width d.gap d.suffix d.count j

theorem repair_compact_entry_eq (p : SpectralRepairInput) :
    repairCompact p = (List.range p.val.1.count).map (repairCompactEntry p.val.1) := by
  simp [repairCompact, compactSlotBlockSchedule, repairCompactEntry]

theorem repair_forward_entry_eq (p : SpectralRepairInput) :
    repairForward p = (List.range p.val.1.count).map (repairForwardEntry p.val.1) :=
  rfl

theorem repair_compact_length (p : SpectralRepairInput) :
    (repairCompact p).length = p.val.1.count := by
  simp [repairCompact, compactSlotBlockSchedule]

theorem repair_forward_length (p : SpectralRepairInput) :
    (repairForward p).length = p.val.1.count := by
  simp [repairForward, slotBlockSchedule]

theorem repair_expanded_eq (p : SpectralRepairInput) :
    repairExpanded p = repairForward p := by
  simp only [repairExpanded, repairCompact, repairForward, compactSlotBlockSchedule_expand]

/-- Exact size of an expanded cutoff descriptor. -/
theorem slotBlockHeader_size (pre w gap suffix count j : ℕ) :
    size (slotBlockHeader pre w gap suffix count j) =
      2 * (w - 1) + 2 * (pre + j * w) + 2 * (gap + (count - 1) * w) +
        2 * (2 ^ ((count - 1 - j) * w) * suffix) + 7 := by
  simp only [slotBlockHeader, slotRouteHeader, size_prod, size_tally, tally_length]
  ring

/-- Exact size of a compact cutoff descriptor. -/
theorem compactEntry_size (d : CompactBlockDimensions) (j : ℕ) :
    size (repairCompactEntry d j) =
      2 * ((d.count - 1 - j) * d.width) + 2 * d.suffix + 2 * (d.width - 1) +
        2 * (d.pre + j * d.width) + 2 * (d.gap + (d.count - 1) * d.width) + 9 := by
  simp only [repairCompactEntry, size_prod, size_tally, tally_length]
  ring

theorem repair_forward_entry_size_le (p : SpectralRepairInput) (P W j : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) (hj : j < p.val.1.count) :
    size (repairForwardEntry p.val.1 j) ≤ 20 * P ^ 2 + 2 * W := by
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P ^ 2 := by
    rw [pow_two]
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP1
  have hw : p.val.1.width ≤ P := by omega
  have hpre : p.val.1.pre ≤ P := by omega
  have hgap : p.val.1.gap ≤ P := by omega
  have hjP : j ≤ P := by omega
  have hjw : j * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hjP hw
  have hcw : (p.val.1.count - 1) * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) hw
  have hvol : 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * p.val.1.suffix ≤
      size p.val.2 := repair_bank_volume_le p j
  have hV : size p.val.2 ≤ W := by omega
  rw [repairForwardEntry, slotBlockHeader_size]
  omega

theorem repair_compact_entry_size_le (p : SpectralRepairInput) (P j : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hj : j < p.val.1.count) :
    size (repairCompactEntry p.val.1 j) ≤ 25 * P ^ 2 := by
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P ^ 2 := by
    rw [pow_two]
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP1
  have hw : p.val.1.width ≤ P := by omega
  have hpre : p.val.1.pre ≤ P := by omega
  have hgap : p.val.1.gap ≤ P := by omega
  have hsuf : p.val.1.suffix ≤ P := by omega
  have hjP : j ≤ P := by omega
  have hcj : (p.val.1.count - 1 - j) * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) hw
  have hjw : j * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hjP hw
  have hcw : (p.val.1.count - 1) * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) hw
  rw [compactEntry_size]
  omega

/-- Cost of one compact descriptor: linear in the bank volume and the dimensions. -/
theorem repair_compact_cost_le (p : SpectralRepairInput) (P W j : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) (hj : j < p.val.1.count) :
    compactSlotRouteCost (repairCompactEntry p.val.1 j) ≤ 29 * P ^ 2 + 6 * W := by
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P ^ 2 := by
    rw [pow_two]
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP1
  have hsuf1 : 1 ≤ p.val.1.suffix := p.property.2.1
  have hsufP : p.val.1.suffix ≤ P := by omega
  have hsize := repair_compact_entry_size_le p P j hP hj
  have hvol := repair_bank_volume_le p j
  have hvol' : 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) ≤ size p.val.2 := by
    have hle : 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) ≤
        2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * p.val.1.suffix := by
      calc 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width)
          = 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * p.val.1.suffix :=
            Nat.mul_le_mul_left _ hsuf1
    omega
  have hV : size p.val.2 ≤ W := by omega
  have hexp : (2 ^ (repairCompactEntry p.val.1 j).1.1.length + 1) *
      (size (repairCompactEntry p.val.1 j).1.2 + 1) =
      2 * (2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) * p.val.1.suffix) +
        2 * 2 ^ ((p.val.1.count - 1 - j) * p.val.1.width) +
        2 * p.val.1.suffix + 2 := by
    simp only [repairCompactEntry, size_tally, tally_length]
    ring
  have hcost : compactSlotRouteCost (repairCompactEntry p.val.1 j) =
      size (repairCompactEntry p.val.1 j) +
        (2 ^ (repairCompactEntry p.val.1 j).1.1.length + 1) *
          (size (repairCompactEntry p.val.1 j).1.2 + 1) := rfl
  rw [hcost, hexp]
  omega

/-! ## 5. Aggregate bounds -/

theorem repair_forward_size_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    size (repairForward p) ≤ 20 * P ^ 3 + 2 * (P * W) + 2 * P := by
  have hP1 : 1 ≤ P := by omega
  have hcP : p.val.1.count ≤ P := by omega
  rw [repair_forward_entry_eq]
  have hb : ∀ x ∈ (List.range p.val.1.count).map (repairForwardEntry p.val.1),
      size x ≤ 20 * P ^ 2 + 2 * W := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact repair_forward_entry_size_le p P W j hP hW (List.mem_range.mp hj)
  have h := repair_size_list_le_of_forall _ _ hb
  rw [List.length_map, List.length_range] at h
  have h1 : p.val.1.count * (20 * P ^ 2 + 2 * W + 1) ≤ P * (20 * P ^ 2 + 2 * W + 1) :=
    Nat.mul_le_mul_right _ hcP
  calc size ((List.range p.val.1.count).map (repairForwardEntry p.val.1))
      ≤ p.val.1.count * (20 * P ^ 2 + 2 * W + 1) + 1 := h
    _ ≤ P * (20 * P ^ 2 + 2 * W + 1) + 1 := by omega
    _ = 20 * P ^ 3 + 2 * (P * W) + P + 1 := by ring
    _ ≤ 20 * P ^ 3 + 2 * (P * W) + 2 * P := by omega

theorem repair_compact_size_le (p : SpectralRepairInput) (P : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1) :
    size (repairCompact p) ≤ 26 * P ^ 3 + P := by
  have hP1 : 1 ≤ P := by omega
  have hcP : p.val.1.count ≤ P := by omega
  rw [repair_compact_entry_eq]
  have hb : ∀ x ∈ (List.range p.val.1.count).map (repairCompactEntry p.val.1),
      size x ≤ 25 * P ^ 2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact repair_compact_entry_size_le p P j hP (List.mem_range.mp hj)
  have h := repair_size_list_le_of_forall _ _ hb
  rw [List.length_map, List.length_range] at h
  have h1 : p.val.1.count * (25 * P ^ 2 + 1) ≤ P * (25 * P ^ 2 + 1) :=
    Nat.mul_le_mul_right _ hcP
  calc size ((List.range p.val.1.count).map (repairCompactEntry p.val.1))
      ≤ p.val.1.count * (25 * P ^ 2 + 1) + 1 := h
    _ ≤ P * (25 * P ^ 2 + 1) + 1 := by omega
    _ = 25 * P ^ 3 + P + 1 := by ring
    _ ≤ 26 * P ^ 3 + P := by
      have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P (by omega)
      omega

theorem repair_cost_sum_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    ((repairCompact p).map compactSlotRouteCost).sum ≤ 29 * P ^ 3 + 6 * (P * W) := by
  have hP1 : 1 ≤ P := by omega
  have hcP : p.val.1.count ≤ P := by omega
  rw [repair_compact_entry_eq]
  have hb : ∀ x ∈ (List.range p.val.1.count),
      compactSlotRouteCost (repairCompactEntry p.val.1 x) ≤ 29 * P ^ 2 + 6 * W := by
    intro j hj
    exact repair_compact_cost_le p P W j hP hW (List.mem_range.mp hj)
  rw [List.map_map]
  have h2 := repair_list_sum_map_le (compactSlotRouteCost ∘ repairCompactEntry p.val.1)
    (List.range p.val.1.count) (29 * P ^ 2 + 6 * W) hb
  rw [List.length_range] at h2
  have h3 : p.val.1.count * (29 * P ^ 2 + 6 * W) ≤ P * (29 * P ^ 2 + 6 * W) :=
    Nat.mul_le_mul_right _ hcP
  calc ((List.range p.val.1.count).map
        (compactSlotRouteCost ∘ repairCompactEntry p.val.1)).sum
      ≤ p.val.1.count * (29 * P ^ 2 + 6 * W) := h2
    _ ≤ P * (29 * P ^ 2 + 6 * W) := h3
    _ = 29 * P ^ 3 + 6 * (P * W) := by ring

theorem repair_expanded_size_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    size (repairExpanded p) ≤ 20 * P ^ 3 + 2 * (P * W) + 2 * P := by
  rw [repair_expanded_eq]
  exact repair_forward_size_le p P W hP hW

/-! ## 6. Generation and stage budgets -/

theorem repair_dim_size (d : CompactBlockDimensions) :
    size (repairDim d) =
      2 * (d.pre + d.width + d.gap + d.suffix + d.count) + 9 := by
  simp only [repairDim, size_prod, size_tally, tally_length]
  ring

theorem repair_dim_size_le (p : SpectralRepairInput) (P : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1) :
    size (repairDim p.val.1) ≤ 9 * P := by
  rw [repair_dim_size]
  omega

theorem repair_capacity_le (p : SpectralRepairInput) (P : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1) :
    compactBlockCapacity p.val.1 ≤ 34 * P ^ 3 := by
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P ^ 2 := by
    rw [pow_two]
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP1
  have hcw : p.val.1.count * p.val.1.width ≤ P ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcap : p.val.1.count + 1 ≤ P := by omega
  have hshape : 2 * (p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix +
      3 * (p.val.1.count * p.val.1.width)) + 20 ≤ 34 * P ^ 2 := by omega
  unfold compactBlockCapacity
  calc (p.val.1.count + 1) * (2 * (p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix +
        3 * (p.val.1.count * p.val.1.width)) + 20)
      ≤ P * (34 * P ^ 2) := Nat.mul_le_mul hcap hshape
    _ = 34 * P ^ 3 := by ring

theorem repair_gen_budget_le (p : SpectralRepairInput) (P : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1) :
    repairGenBudget p ≤ 45 * P ^ 3 := by
  have h1 := repair_dim_size_le p P hP
  have h2 := repair_capacity_le p P hP
  have hP3 : P ≤ P ^ 3 := by
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P ^ 2 := Nat.mul_le_mul_left P (Nat.one_le_pow 2 P (by omega))
      _ = P ^ 3 := by ring
  have hP3' : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P (by omega)
  unfold repairGenBudget
  omega

theorem repair_gen_time_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairGenTime p ≤ 45 * P ^ 4 + 75 * P ^ 3 + 8 * (P * W) + 3 * P := by
  have hP1 : 1 ≤ P := by omega
  have hb := repair_gen_budget_le p P hP
  have hc := repair_compact_size_le p P hP
  have he := repair_expanded_size_le p P W hP hW
  have hs := repair_cost_sum_le p P W hP hW
  have hcount : p.val.1.count + 1 ≤ P := by omega
  have hmul : repairGenBudget p * (p.val.1.count + 1) ≤ (45 * P ^ 3) * P :=
    Nat.mul_le_mul hb hcount
  have hsum := repair_sum_range_getD compactSlotRouteCost (repairCompact p)
  unfold repairGenTime
  rw [hsum]
  have hring : (45 * P ^ 3) * P = 45 * P ^ 4 := by ring
  calc repairGenBudget p * (p.val.1.count + 1) + size (repairCompact p) +
        size (repairExpanded p) + ((repairCompact p).map compactSlotRouteCost).sum
      ≤ (45 * P ^ 3) * P + (26 * P ^ 3 + P) + (20 * P ^ 3 + 2 * (P * W) + 2 * P) +
          (29 * P ^ 3 + 6 * (P * W)) := by omega
    _ = 45 * P ^ 4 + 75 * P ^ 3 + 8 * (P * W) + 3 * P := by rw [hring]; ring

theorem repair_gen_space_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairGenSpace p ≤ 75 * P ^ 3 + 8 * (P * W) + 3 * P := by
  have hP1 : 1 ≤ P := by omega
  have hb := repair_gen_budget_le p P hP
  have hc := repair_compact_size_le p P hP
  have he := repair_expanded_size_le p P W hP hW
  have hs := repair_cost_sum_le p P W hP hW
  have h1 : repairGenBudget p ≤ 75 * P ^ 3 + 8 * (P * W) + 3 * P := by omega
  have h2 : size (repairCompact p) + size (repairExpanded p) +
      ((repairCompact p).map compactSlotRouteCost).sum ≤ 75 * P ^ 3 + 8 * (P * W) + 3 * P :=
    by omega
  unfold repairGenSpace
  exact max_le h1 h2

theorem repair_volume_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairVolume p ≤ 2 * (P * W) + 3 * W := by
  have hP1 : 1 ≤ P := by omega
  have hb := repair_bank_size_le p
  have hbl := repair_bank_length_le p
  have hVW : size p.val.2 ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have hfl : (repairForward p).reverse.length ≤ P := by
    rw [List.length_reverse, repair_forward_length]
    omega
  have heq : repairVolume p = size (repairBank p) + 2 * ((repairBank p).length *
      (repairForward p).reverse.length) := by
    simp only [repairVolume, signedSpectrumScheduleVolume]
    ring
  rw [heq]
  have hmul : (repairBank p).length * (repairForward p).reverse.length ≤
      size p.val.2 * P := Nat.mul_le_mul hbl hfl
  have hVP : size p.val.2 * P ≤ W * P := Nat.mul_le_mul_right P hVW
  have hfin : 2 * (size p.val.2 * P) ≤ 2 * (P * W) := by
    have : size p.val.2 * P = P * size p.val.2 := Nat.mul_comm _ _
    rw [this]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left P hVW)
  have hstep : size (repairBank p) + 2 * ((repairBank p).length *
      (repairForward p).reverse.length) ≤ (2 * size p.val.2 + 1) + 2 * (P * W) := by
    have := Nat.mul_le_mul_left 2 hmul
    omega
  omega

theorem repair_stage_time_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairStageTime p ≤ 2 * (P ^ 3 * W) + 3 * (P ^ 2 * W) + 20 * P ^ 3 + P ^ 2 +
      2 * (P * W) + 3 * P := by
  have hP1 : 1 ≤ P := by omega
  have hv := repair_volume_le p P W hP hW
  have hf := repair_forward_size_le p P W hP hW
  have hfr : size (repairForward p).reverse = size (repairForward p) :=
    repair_size_reverse _
  have hw : p.val.1.width ≤ P := by omega
  have hlen : (repairForward p).reverse.length ≤ P := by
    rw [List.length_reverse, repair_forward_length]
    omega
  have hstep1 : (repairVolume p + 1) * p.val.1.width ≤ (2 * (P * W) + 3 * W + 1) * P :=
    Nat.mul_le_mul (by omega) hw
  have hstep2 : ((repairVolume p + 1) * p.val.1.width + 1) *
      (repairForward p).reverse.length ≤ ((2 * (P * W) + 3 * W + 1) * P + 1) * P :=
    Nat.mul_le_mul (by omega) hlen
  have hring : ((2 * (P * W) + 3 * W + 1) * P + 1) * P =
      2 * (P ^ 3 * W) + 3 * (P ^ 2 * W) + P ^ 2 + P := by ring
  unfold repairStageTime
  rw [hfr]
  calc ((repairVolume p + 1) * p.val.1.width + 1) * (repairForward p).reverse.length +
        size (repairForward p)
      ≤ ((2 * (P * W) + 3 * W + 1) * P + 1) * P +
          (20 * P ^ 3 + 2 * (P * W) + 2 * P) := by omega
    _ = 2 * (P ^ 3 * W) + 3 * (P ^ 2 * W) + 20 * P ^ 3 + P ^ 2 + 2 * (P * W) + 3 * P := by
        rw [hring]
        ring

theorem repair_stage_space_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairStageSpace p ≤ 20 * P ^ 3 + 4 * (P * W) + 3 * W + 2 * P := by
  have hv := repair_volume_le p P W hP hW
  have hf := repair_forward_size_le p P W hP hW
  have hfr : size (repairForward p).reverse = size (repairForward p) :=
    repair_size_reverse _
  unfold repairStageSpace
  rw [hfr]
  omega

theorem repair_reframe_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairReframe p ≤ 4 * W + 9 * P := by
  have hP1 : 1 ≤ P := by omega
  have hd := repair_dim_size_le p P hP
  have hb := repair_bank_size_le p
  have hVW : size p.val.2 ≤ W := by omega
  have heq : repairReframe p = size (repairBank p) + size (repairDim p.val.1) + 1 := rfl
  rw [heq]
  omega

theorem repair_order_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairOrder p ≤ 20 * P ^ 3 + 2 * (P * W) + 2 * P + 4 * W := by
  have hf := repair_forward_size_le p P W hP hW
  have hb := repair_bank_size_le p
  have hVW : size p.val.2 ≤ W := by omega
  have heq : repairOrder p = size (repairForward p) + size (repairBank p) + 1 := rfl
  rw [heq]
  omega

/-! ## 7. Final polynomial bounds -/

theorem repair_monomial_le {P W k c : ℕ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hk : k ≤ 5) :
    c * P ^ k ≤ c * (P ^ 5 * W) := Nat.mul_le_mul_left c (repair_pow_le hP hW hk)

theorem repair_monomial_mul_le {P W k c : ℕ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hk : k ≤ 5) :
    c * (P ^ k * W) ≤ c * (P ^ 5 * W) := Nat.mul_le_mul_left c (repair_pow_mul_le hP hW hk)

theorem repair_time_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairTime p ≤ 256 * (P ^ 5 * W) := by
  have hP1 : 1 ≤ P := by omega
  have hW1 : 1 ≤ W := by omega
  have hVW : size p.val.2 ≤ W := by omega
  have hr := repair_reframe_le p P W hP hW
  have hg := repair_gen_time_le p P W hP hW
  have ho := repair_order_le p P W hP hW
  have hs := repair_stage_time_le p P W hP hW
  have e1 : 45 * P ^ 4 ≤ 45 * (P ^ 5 * W) := repair_monomial_le hP1 hW1 (k := 4) (by decide)
  have e2 : 2 * (P ^ 3 * W) ≤ 2 * (P ^ 5 * W) := repair_monomial_mul_le hP1 hW1 (k := 3) (by decide)
  have e3 : 3 * (P ^ 2 * W) ≤ 3 * (P ^ 5 * W) := repair_monomial_mul_le hP1 hW1 (k := 2) (by decide)
  have e4 : 115 * P ^ 3 ≤ 115 * (P ^ 5 * W) := repair_monomial_le hP1 hW1 (k := 3) (by decide)
  have e5 : P ^ 2 ≤ P ^ 5 * W := repair_pow_le hP1 hW1 (k := 2) (by decide)
  have e6 : 12 * (P * W) ≤ 12 * (P ^ 5 * W) :=
    (by simpa using repair_monomial_mul_le hP1 hW1 (c := 12) (k := 1) (by decide))
  have e7 : 17 * P ≤ 17 * (P ^ 5 * W) :=
    (by simpa using repair_monomial_le hP1 hW1 (c := 17) (k := 1) (by decide))
  have e8 : 9 * W ≤ 9 * (P ^ 5 * W) := by
    calc 9 * W = 9 * (P ^ 0 * W) := by simp
      _ ≤ 9 * (P ^ 5 * W) := repair_monomial_mul_le hP1 hW1 (k := 0) (by decide)
  unfold repairTime
  have hsplit : size p.val.2 + repairReframe p +
      (repairGenTime p + repairOrder p + repairStageTime p) ≤
      W + (4 * W + 9 * P) + ((45 * P ^ 4 + 75 * P ^ 3 + 8 * (P * W) + 3 * P) +
        (20 * P ^ 3 + 2 * (P * W) + 2 * P + 4 * W) +
        (2 * (P ^ 3 * W) + 3 * (P ^ 2 * W) + 20 * P ^ 3 + P ^ 2 + 2 * (P * W) + 3 * P)) :=
    by omega
  calc size p.val.2 + repairReframe p +
        (repairGenTime p + repairOrder p + repairStageTime p)
      ≤ W + (4 * W + 9 * P) + ((45 * P ^ 4 + 75 * P ^ 3 + 8 * (P * W) + 3 * P) +
        (20 * P ^ 3 + 2 * (P * W) + 2 * P + 4 * W) +
        (2 * (P ^ 3 * W) + 3 * (P ^ 2 * W) + 20 * P ^ 3 + P ^ 2 + 2 * (P * W) + 3 * P)) := hsplit
    _ ≤ 256 * (P ^ 5 * W) := by omega

theorem repair_space_le (p : SpectralRepairInput) (P W : ℕ)
    (hP : P = p.val.1.pre + p.val.1.width + p.val.1.gap + p.val.1.suffix + p.val.1.count + 1)
    (hW : W = size p.val.2 + 1) :
    repairSpace p ≤ 256 * (P ^ 5 * W) := by
  have hP1 : 1 ≤ P := by omega
  have hW1 : 1 ≤ W := by omega
  have hVW : size p.val.2 ≤ W := by omega
  have hd := repair_dim_size_le p P hP
  have hr := repair_reframe_le p P W hP hW
  have hg := repair_gen_space_le p P W hP hW
  have hb := repair_bank_size_le p
  have ho := repair_order_le p P W hP hW
  have hs := repair_stage_space_le p P W hP hW
  have hPm : P ≤ P ^ 5 * W := by simpa using repair_pow_le hP1 hW1 (k := 1) (by decide)
  have hWm : W ≤ P ^ 5 * W := by
    calc W = 1 * W := (Nat.one_mul W).symm
      _ ≤ P ^ 5 * W := Nat.mul_le_mul_right W (Nat.one_le_pow 5 P (by omega))
  have hP2m : P ^ 2 ≤ P ^ 5 * W := repair_pow_le hP1 hW1 (k := 2) (by decide)
  have hP3m : P ^ 3 ≤ P ^ 5 * W := repair_pow_le hP1 hW1 (k := 3) (by decide)
  have hPWm : P * W ≤ P ^ 5 * W :=
    (by simpa using repair_pow_mul_le hP1 hW1 (k := 1) (by decide))
  unfold repairSpace
  refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
  · omega
  · omega
  · omega
  · omega
  · omega

end InterchangeStreamingPredictor

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
