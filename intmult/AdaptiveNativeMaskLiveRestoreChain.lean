/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveRestorePerm

/-!
# The band, the residual, and their actual parity composition

`AdaptiveNativeMaskLiveRestorePerm` compared the band's mask with the main-restore mask and priced
one *big* residual exchange by `Slice.swapBounded`.  That price is not a uniform production call:
`Slice.swapBounded K` is one fixed command whose domain is the subtype `{s : Slice // s.width ≤ K}`,
and a slice's width is its child arity (`slice_child_n`), so the cutoff `K` is frozen before any
frame is seen.  A residual of width `(main - 8) * width` therefore needs the instance-dependent
inequality `(main - 8) * width ≤ K`, which is strictly stronger than the slot inequality
`width ≤ K` (`residual_cutoff_strict`, `residual_cutoff_needs_two_mul`).

This module supplies three things.

## 1. The actual parity composition

`slotRun` is the generic list of consecutive aligned slot cuts based at `base` with slot index
`start`.  `digitMask_slotRun` computes its mask as the interval it covers, using `Bool.xor` only as
the parity of two *disjoint* interval indicators (`xor_decide_intervals`), so no width is ever added
past one slot.  The production band is literally such a run (`bandCuts_eq_slotRun`: `base = fragment`,
`start = reserve`, `m = 8`).  The residual is the run `start = reserve + 8`, `m = main - 8`
(`residualRun`), hence *slot-sized*: every one of its children has the frame's own slot width as
arity.  `bandResidual_mask` is the parity composition

`digitMask (bandCuts … ++ residualRun …) = restoreMask …`,

the mask of the actual band-then-residual schedule, and `swapped_band_residual` lifts it to the
packets via `Cut.schedule_swapped`.  No claim is made that equal masks force equal outputs; the only
output statement is the `SwappedOn` of the composed schedule, with its own mask.

## 2. Contraction: a cut's child arity is its width

The band's children have arity `width` (the frame slot width, `band_child_arity`) and so do the
residual slots (`residualRun_child_arity`), while the single *big* residual cut of width
`(main - 8) * width` would have child arity `(main - 8) * width` (`residualCut_child_n`), which is
not the slot arity once the residue has two slots (`slot_arity_ne_residual_arity`).  That is the
exact full-arity/contraction mismatch of the one-call route.

## 3. Counts and the honest cost shape

`total_cut_count`: the composed schedule has `8 + (main - 8) = main` calls.  Each slot call can use
`Slice.swapBounded K` at a *single frozen* `K` only under a uniform slot-width bound
(`UniformSlotCutoff`, `uniform_slot_cutoff_eligible`); the lane supplies no such bound, so the leaf
cutoff is the precise missing scaling inequality.
-/

namespace AdaptiveTape.InterchangeNativeMaskLiveRestoreContract

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskLiveRestorePerm

/-! ## 1. Parity composition of the band and the residual -/

/-- XOR of two *disjoint* interval indicators is the indicator of their union.  Only parity of
disjoint intervals is used, so no width is ever added past one slot. -/
theorem xor_decide_intervals {a b c j : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Bool.xor (decide (a ≤ j ∧ j < b)) (decide (b ≤ j ∧ j < c)) = decide (a ≤ j ∧ j < c) := by
  by_cases h₁ : a ≤ j ∧ j < b
  · have e₁ : decide (a ≤ j ∧ j < b) = true := by rw [decide_eq_true_eq]; exact h₁
    have e₂ : decide (b ≤ j ∧ j < c) = false := by
      rw [decide_eq_false_iff_not]; omega
    have e₃ : decide (a ≤ j ∧ j < c) = true := by
      rw [decide_eq_true_eq]; exact ⟨h₁.1, by omega⟩
    rw [e₁, e₂, e₃]; rfl
  · by_cases h₂ : b ≤ j ∧ j < c
    · have e₁ : decide (a ≤ j ∧ j < b) = false := by
        rw [decide_eq_false_iff_not]; exact h₁
      have e₂ : decide (b ≤ j ∧ j < c) = true := by rw [decide_eq_true_eq]; exact h₂
      have e₃ : decide (a ≤ j ∧ j < c) = true := by
        rw [decide_eq_true_eq]; exact ⟨by omega, h₂.2⟩
      rw [e₁, e₂, e₃]; rfl
    · have e₁ : decide (a ≤ j ∧ j < b) = false := by
        rw [decide_eq_false_iff_not]; exact h₁
      have e₂ : decide (b ≤ j ∧ j < c) = false := by
        rw [decide_eq_false_iff_not]; exact h₂
      have e₃ : decide (a ≤ j ∧ j < c) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [e₁, e₂, e₃]; rfl

/-- A run of `m` consecutive aligned slot cuts of width `width`, based at `base`, with slot index
starting at `start`: slot `k` has offset `base + (start + k) * width`. -/
noncomputable def slotRun {n : ℕ} (base start width m : ℕ)
    (fit : base + (start + m) * width ≤ n) : List (Cut n) :=
  (List.finRange m).map (fun k : Fin m =>
    let bound : base + (start + k.val) * width + width ≤ n := by
      have hstep : (start + k.val + 1) * width ≤ (start + m) * width :=
        Nat.mul_le_mul_right _ (by omega)
      have heq : base + (start + k.val) * width + width
          = base + (start + k.val + 1) * width := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [heq]
      exact le_trans (Nat.add_le_add_left hstep base) fit
    ⟨base + (start + k.val) * width, base + (start + k.val) * width, width, bound, bound⟩)

theorem slotRun_length {n base start width m : ℕ} (fit : base + (start + m) * width ≤ n) :
    (slotRun base start width m fit).length = m := by
  rw [slotRun, List.length_map, List.length_finRange]

/-- **The mask of a slot run is the interval it covers.** -/
theorem digitMask_slotRun {n base start width : ℕ} :
    ∀ (m : ℕ) (fit : base + (start + m) * width ≤ n) (j : ℕ),
      Cut.digitMask (slotRun base start width m fit) j
        = decide (base + start * width ≤ j ∧ j < base + (start + m) * width)
  | 0, fit, j => by
    rw [show slotRun base start width 0 fit = [] from by
      rw [slotRun, show List.finRange 0 = [] from rfl, List.map_nil]]
    rw [Cut.digitMask]
    rw [Nat.add_zero]
    rw [show decide (base + start * width ≤ j ∧ j < base + start * width) = false from by
      rw [decide_eq_false_iff_not]; omega]
  | m + 1, fit, j => by
    have fitm : base + (start + m) * width ≤ n := by
      have hstep : (start + m) * width ≤ (start + (m + 1)) * width :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans (Nat.add_le_add_left hstep base) fit
    have hlast : base + (start + m) * width + width ≤ n := by
      have heq : base + (start + m) * width + width = base + (start + (m + 1)) * width := by
        have h1 : start + (m + 1) = start + m + 1 := by omega
        rw [h1, Nat.succ_mul, Nat.add_assoc]
      rw [heq]; exact fit
    have hsplit : slotRun base start width (m + 1) fit
        = slotRun base start width m fitm ++
          [(⟨base + (start + m) * width, base + (start + m) * width, width, hlast, hlast⟩ :
            Cut n)] := by
      rw [slotRun, slotRun, List.finRange_succ_last, List.map_append, List.map_singleton]
      congr 1
      rw [List.map_map]; rfl
    rw [hsplit, Cut.digitMask_append, digitMask_single, digitMask_slotRun m fitm j]
    rw [show (⟨base + (start + m) * width, base + (start + m) * width, width, hlast, hlast⟩ :
        Cut n).hits j
        = decide (base + (start + m) * width ≤ j
            ∧ j < base + (start + m) * width + width) from rfl]
    rw [show base + (start + m) * width + width = base + (start + (m + 1)) * width from by
      have h1 : start + (m + 1) = start + m + 1 := by omega
      rw [h1, Nat.succ_mul, Nat.add_assoc]]
    rw [Bool.xor_comm]
    exact xor_decide_intervals
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) base)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) base)

/-- **The production band is exactly a slot run**: base `fragment`, slot index `reserve`, `8` slots. -/
theorem bandCuts_eq_slotRun {n fragment reserve width : ℕ}
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) :
    AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8
      = slotRun fragment reserve width 8 (by
          have hle : (reserve + 8) * width ≤ (reserve + 8 + reserve) * width :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans (Nat.add_le_add_left hle fragment) hfit8) := rfl

/-- The band's own mask is the interval of its eight slots. -/
theorem bandMask_interval {n fragment reserve width : ℕ}
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) (j : ℕ) :
    Cut.digitMask
        (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8) j
      = decide (fragment + reserve * width ≤ j ∧ j < fragment + (reserve + 8) * width) := by
  rw [bandCuts_eq_slotRun, digitMask_slotRun]

/-- The residual as a **slot-sized chain**: `main - 8` consecutive slots of the frame's own width,
continuing the bank where the band stops. -/
noncomputable def residualRun {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) : List (Cut n) :=
  slotRun fragment (reserve + 8) width (main - 8) (by
    have hsum : reserve + 8 + (main - 8) = reserve + main := by omega
    rw [hsum]
    have hmono : (reserve + main) * width ≤ (reserve + main + reserve) * width :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (Nat.add_le_add_left hmono fragment) fit)

theorem residualRun_length {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) :
    (residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
      (main := main) fit h8).length = main - 8 := by
  rw [residualRun, slotRun_length]

/-- The residual chain's mask is the residual interval. -/
theorem residualRun_mask {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) (j : ℕ) :
    Cut.digitMask
        (residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
          (main := main) fit h8) j
      = decide (fragment + (reserve + 8) * width ≤ j ∧
          j < fragment + (reserve + main) * width) := by
  rw [residualRun, digitMask_slotRun]
  have hsum : reserve + 8 + (main - 8) = reserve + main := by omega
  rw [hsum]

/-- **The actual parity composition**: the eight band slots followed by the residual slot chain have
exactly the main-restore mask.  This is the composed mask of the real schedule. -/
theorem bandResidual_mask {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) (j : ℕ) :
    Cut.digitMask
        (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
          residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
            (main := main) fit h8) j
      = restoreMask fragment reserve width main j := by
  rw [Cut.digitMask_append, bandMask_interval hfit8 j, residualRun_mask fit h8 j, restoreMask,
    Bool.xor_comm]
  refine xor_decide_intervals (by
      have hmono : reserve * width ≤ (reserve + 8) * width := Nat.mul_le_mul_right _ (by omega)
      exact Nat.add_le_add_left hmono fragment) (by
      have hmono : (reserve + 8) * width ≤ (reserve + main) * width :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.add_le_add_left hmono fragment)

/-- Every cut of the composed list is aligned (`rightOffset = leftOffset`). -/
theorem bandResidual_aligned {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) :
    ∀ c ∈ (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
        residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
          (main := main) fit h8), c.rightOffset = c.leftOffset := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨k, -, hl, hr, -⟩ :=
      AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts_geometry hfit8 c hc
    rw [hl, hr]
  · have hmem : c ∈ slotRun fragment (reserve + 8) width (main - 8) _ := hc
    rw [slotRun, List.mem_map] at hmem
    obtain ⟨k, -, hkc⟩ := hmem
    subst hkc
    rfl

/-- **The actual band-then-residual schedule** satisfies the main-restore mask. -/
theorem swapped_band_residual (p : Packet) {fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ p.n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ p.n) :
    SwappedOn (restoreMask fragment reserve width main) p
      (Cut.schedule p
        (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
          residualRun (n := p.n) (fragment := fragment) (reserve := reserve) (width := width)
            (main := main) fit h8)).2 := by
  have h := Cut.schedule_swapped p _ (bandResidual_aligned fit h8 hfit8)
  have hmask : Cut.digitMask
      (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
        residualRun (n := p.n) (fragment := fragment) (reserve := reserve) (width := width)
          (main := main) fit h8)
      = restoreMask fragment reserve width main := by
    funext j
    exact bandResidual_mask fit h8 hfit8 j
  rw [hmask] at h
  exact h

/-! ## 2. Contraction: the child arity of a cut is the cut width -/

theorem slice_child_n (s : Slice) : s.child.n = s.width := rfl

theorem cut_request_width {n : ℕ} (c : Cut n) (p : Packet) (h : p.n = n) :
    (c.request p h).width = c.width := rfl

/-- **A cut's recursive child has exactly the cut's width as arity.** -/
theorem cut_child_n {n : ℕ} (c : Cut n) (p : Packet) (h : p.n = n) :
    (c.request p h).child.n = c.width := by
  rw [slice_child_n, cut_request_width]

theorem band_child_arity {n fragment reserve width : ℕ}
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) {c : Cut n}
    (hc : c ∈ AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width
      hfit8) (p : Packet) (h : p.n = n) :
    (c.request p h).child.n = width := by
  obtain ⟨k, -, -, -, hw⟩ :=
    AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts_geometry hfit8 c hc
  rw [cut_child_n, hw]

theorem residualRun_child_arity {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) {c : Cut n}
    (hc : c ∈ residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
      (main := main) fit h8) (p : Packet) (h : p.n = n) :
    (c.request p h).child.n = width := by
  have hmem : c ∈ slotRun fragment (reserve + 8) width (main - 8) _ := hc
  rw [slotRun, List.mem_map] at hmem
  obtain ⟨k, -, hkc⟩ := hmem
  subst hkc
  rw [cut_child_n]

/-- The single big residual cut has child arity `(main - 8) * width`. -/
theorem residualCut_child_n {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (p : Packet) (h : p.n = n) :
    ((residualCut n fragment reserve width main fit h8).request p h).child.n = (main - 8) * width := by
  rw [cut_child_n, residualCut_width]

/-- **The big residual cut is not slot-arity** once the residue has two slots. -/
theorem slot_arity_ne_residual_arity {width main : ℕ} (h2 : 2 ≤ main - 8) (hw : 0 < width) :
    width ≠ (main - 8) * width := by
  intro heq
  have hlt : width < (main - 8) * width := by
    calc width = 1 * width := (Nat.one_mul _).symm
      _ < (main - 8) * width := Nat.mul_lt_mul_of_pos_right (by omega) hw
  exact Nat.ne_of_lt hlt heq

/-! ## 3. Fixed cutoff, counts, and the honest cost shape -/

/-- `Slice.swapBounded`'s domain is the subtype cut off by the **slice width**, i.e. by the child
arity: one fixed command per `K`, frozen before the frame is known. -/
theorem swapBounded_domain (K : ℕ) :
    BoundedTask (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s => Slice.input s.val) (fun s => s.val.child.output) :=
  Slice.swapBounded K

/-- The residual's cutoff requirement is strictly stronger than the slot's. -/
theorem residual_cutoff_strict {width main K : ℕ} (h2 : 2 ≤ main - 8) (hw : 0 < width)
    (hK : (main - 8) * width ≤ K) : width ≤ K := by
  have hlt : width < (main - 8) * width := by
    calc width = 1 * width := (Nat.one_mul _).symm
      _ < (main - 8) * width := Nat.mul_lt_mul_of_pos_right (by omega) hw
  omega

/-- Conversely eligibility of the big residual forces `2 * width ≤ K`. -/
theorem residual_cutoff_needs_two_mul {width main K : ℕ} (h2 : 2 ≤ main - 8)
    (hK : (main - 8) * width ≤ K) : 2 * width ≤ K := by
  have hmono : 2 * width ≤ (main - 8) * width := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The uniform slot cutoff the slot-sized residual chain needs**: one frozen `K` bounding every
frame's slot width.  Nothing in the lane supplies it: the lane's `cutoff` bounds the *parent* arity,
while the slot width is instance-dependent. -/
def UniformSlotCutoff (K : ℕ) : Prop :=
  ∀ (n fragment reserve main : ℕ),
    AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main ≤ K

theorem uniform_slot_cutoff_eligible {K : ℕ} (h : UniformSlotCutoff K)
    (n fragment reserve main : ℕ) :
    AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main ≤ K :=
  h n fragment reserve main

theorem bandCuts_length' {n fragment reserve width : ℕ}
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) :
    (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width
      hfit8).length = 8 :=
  AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts_length hfit8

/-- **The composed schedule has exactly `main` calls**: the eight star slots plus the `main - 8`
residual slots. -/
theorem total_cut_count {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) :
    (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
      residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
        (main := main) fit h8).length = main := by
  rw [List.length_append, bandCuts_length', residualRun_length]
  omega

/-! ### 4. The seam to `mainRestored`'s own mask -/

/-- **The composed parent mask is `mainRestored`'s mask under the fragment shift.**  In the slot-view
child's own coordinates the successor mask of `mainRestored_bits_swap` is
`reserve * width ≤ j' < (reserve + main) * width`; in the parent's coordinates that is exactly the
restore mask at `fragment + j'`.  So the composed schedule's mask and the pinned main-slot read mask
are the same predicate, shifted by the fragment prefix and nothing else. -/
theorem restoreMask_shift (fragment reserve width main j' : ℕ) :
    restoreMask fragment reserve width main (fragment + j')
      = decide (reserve * width ≤ j' ∧ j' < (reserve + main) * width) := by
  rw [restoreMask]
  by_cases h : reserve * width ≤ j' ∧ j' < (reserve + main) * width
  · have h' : fragment + reserve * width ≤ fragment + j'
        ∧ fragment + j' < fragment + (reserve + main) * width := by omega
    rw [decide_eq_true_eq.mpr h', decide_eq_true_eq.mpr h]
  · have h' : ¬ (fragment + reserve * width ≤ fragment + j'
        ∧ fragment + j' < fragment + (reserve + main) * width) := by omega
    rw [decide_eq_false_iff_not.mpr h', decide_eq_false_iff_not.mpr h]

/-- Outside the fragment prefix the parent-coordinate restore mask is false: the whole mask lives in
the slot bank, exactly as in the child coordinates. -/
theorem restoreMask_lt_fragment (fragment reserve width main j : ℕ) (hj : j < fragment) :
    restoreMask fragment reserve width main j = false := by
  rw [restoreMask, decide_eq_false_iff_not]
  omega

end AdaptiveTape.InterchangeNativeMaskLiveRestoreContract
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
