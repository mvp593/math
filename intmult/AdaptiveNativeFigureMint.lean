/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelHeader
import AdaptiveNativeFactorMint

/-!
# Figure-based factor mint (`factorMint_bounded` with `Carry.Figure` shifts/clocks)

Replacement for `AdaptiveTape.NativeFactorMint.factorMint_bounded` where the
shifts `R` and clocks `C` are only `Carry.Figure (descRegime cutoff)` — never
`Staff.Realizes` (the true clock may be superpolynomial in `n`, so a unary
`Realizes` certificate, which would force `Dom scale C`, need not exist).
Batches remain `Staff.Realizes (descRegime cutoff) batches`.

Direct volume charging (no `Has.extent`/`dom_description_le_volume` on the
shifts/clocks): with `1 ≤ R i, C i` and `W = labelW parameter R C ≤ 2 ^ i.1.n`,

* `R i ≤ R i * C i ≤ W i ≤ 2 ^ i.1.n ≤ volume i.1`, similarly `C i ≤ volume`,
  using `2 ^ i.1.n ≤ 2 ^ (2 * i.1.n) ≤ i.1.rows.count ≤ volume i.1`
  (`packet_description_and_rows_bounds`, PivotHeader) and `N ≥ 1` in `W = N*(R*C)`;
* labels: `stageLabelCount parameter i.1.n ≤ W i ≤ volume` directly, and also
  realized (`stageLabelCount_realizes`), so the polynomial setup is
  description-dominated (`dom_description_le_volume`, PivotHeader).

Hence `size (factorTuple …)`, which by `size_prod`/`size_tally` is
`2*(batches + labels + shifts + clocks) + 3` (actual tally lengths), is
`O((description.count+1)^d + volume)`, and the minted cost reclocks to volume.
-/

namespace AdaptiveTape.NativeFigureMint

set_option maxHeartbeats 1000000

open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeLabelHeader
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.NativeFactorMint
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ}
variable {batches shifts clocks : WidePacket cutoff → ℕ}

/-- `2 ^ i.1.n ≤ volume i.1`: factor through `2 ^ (2n) ≤ rows.count ≤ volume`
(`packet_description_and_rows_bounds` + the unfolded volume). -/
theorem two_pow_n_le_volume (i : WidePacket cutoff) :
    2 ^ i.1.n ≤ AdaptivePacketDirect.volume i.1 := by
  have hrows : 2 ^ (2 * i.1.n) ≤ i.1.rows.count := by
    have h := (packet_description_and_rows_bounds i.1).2
    exact (Nat.pow_le_pow_right (by norm_num) (by omega :
      2 * i.1.n ≤ 2 * i.1.n + i.1.P.length + i.1.G.length + i.1.B.length)).trans h
  have hvol : i.1.rows.count ≤ AdaptivePacketDirect.volume i.1 := by
    change i.1.rows.count ≤ i.1.rows.count * (i.1.w + 1) + i.1.description.count
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  exact ((Nat.pow_le_pow_right (by norm_num) (by omega : i.1.n ≤ 2 * i.1.n)).trans
    hrows).trans hvol

/-- **Figure-based factor mint.** Shifts and clocks are binary
`Carry.Figure`s (no unary `Realizes` required, so superpolynomial clocks are
allowed); batches are `Staff.Realizes`; labels are `stageLabelCount`.
Under `1 ≤ R, C` pointwise and `W = labelW parameter R C ≤ 2 ^ i.1.n`
pointwise, a single `BoundedTask` at time `= space = packet volume` sends the
description to `send (factorTuple batches shifts clocks parameter i)` —
i.e. `((tally batches, tally labels), (tally shifts, tally clocks))` in
`compactLabelFactors` order — charging the actual tally lengths to volume
via `2 ^ n ≤ volume`. -/
theorem factorMint_bounded
    (hBatches : Staff.Realizes (descRegime cutoff) batches)
    (hShifts : Carry.Figure (descRegime cutoff) shifts)
    (hClocks : Carry.Figure (descRegime cutoff) clocks)
    (hR : ∀ i : WidePacket cutoff, 1 ≤ shifts i)
    (hC : ∀ i : WidePacket cutoff, 1 ≤ clocks i)
    (hW : ∀ i : WidePacket cutoff,
      labelW parameter shifts clocks i ≤ 2 ^ i.1.n) :
    BoundedTask (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i => i.1.description)
      (fun i => send (factorTuple batches shifts clocks parameter i)) := by
  -- Labels are realized in the description regime (for the setup charge).
  have hLabels : Staff.Realizes (descRegime cutoff)
      (fun i => stageLabelCount parameter i.1.n) :=
    stageLabelCount_realizes cutoff parameter
  -- Mint each unary tally: batches/labels from `Realizes`, shifts/clocks
  -- directly from their binary `Figure`s (no unary certificate needed).
  have mintB : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ batches) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hBatches)
  have mintL : PhysicalWalsh.Mint (descRegime cutoff)
      (tally ∘ (fun i => stageLabelCount parameter i.1.n)) :=
    PhysicalWalsh.Mint.tally (Carry.Figure.of_spoken hLabels)
  have mintR : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ shifts) :=
    PhysicalWalsh.Mint.tally hShifts
  have mintC : PhysicalWalsh.Mint (descRegime cutoff) (tally ∘ clocks) :=
    PhysicalWalsh.Mint.tally hClocks
  have mint : PhysicalWalsh.Mint (descRegime cutoff)
      (fun i => factorTuple batches shifts clocks parameter i) :=
    (mintB.pair mintL).pair (mintR.pair mintC)
  obtain ⟨d, C, hTask⟩ := PhysicalWalsh.Mint.bounded mint
  -- Actual tally lengths charged to volume: `R, C, labels ≤ W ≤ 2^n ≤ volume`.
  have hWle : ∀ i : WidePacket cutoff,
      labelW parameter shifts clocks i ≤ AdaptivePacketDirect.volume i.1 :=
    fun i => (hW i).trans (two_pow_n_le_volume i)
  have hRC : ∀ i : WidePacket cutoff,
      shifts i ≤ AdaptivePacketDirect.volume i.1 ∧
        clocks i ≤ AdaptivePacketDirect.volume i.1 ∧
        stageLabelCount parameter i.1.n ≤ AdaptivePacketDirect.volume i.1 := by
    intro i
    have hWi := hWle i
    rw [labelW_apply] at hWi
    refine ⟨?_, ?_, ?_⟩
    · calc shifts i ≤ shifts i * clocks i :=
            Nat.le_mul_of_pos_right _ (hC i)
        _ ≤ stageLabelCount parameter i.1.n * (shifts i * clocks i) :=
            Nat.le_mul_of_pos_left _ (by have h := stageLabelCount_gt_one parameter i.1.n; omega)
        _ ≤ AdaptivePacketDirect.volume i.1 := hWi
    · calc clocks i ≤ shifts i * clocks i :=
            Nat.le_mul_of_pos_left _ (hR i)
        _ ≤ stageLabelCount parameter i.1.n * (shifts i * clocks i) :=
            Nat.le_mul_of_pos_left _ (by have h := stageLabelCount_gt_one parameter i.1.n; omega)
        _ ≤ AdaptivePacketDirect.volume i.1 := hWi
    · calc stageLabelCount parameter i.1.n
          ≤ stageLabelCount parameter i.1.n * (shifts i * clocks i) :=
            Nat.le_mul_of_pos_right _
              (Nat.mul_pos (hR i) (hC i))
        _ ≤ AdaptivePacketDirect.volume i.1 := hWi
  -- Size of the output tuple = actual tally lengths (plus pair tags).
  have hsize : ∀ i : WidePacket cutoff,
      size (factorTuple batches shifts clocks parameter i) =
        2 * (batches i + stageLabelCount parameter i.1.n + shifts i + clocks i) + 7 := by
    intro i
    simp only [factorTuple, size_prod, size_tally, tally_length]
    omega
  -- Batches are description-dominated (`Staff.diameter`); labels too.
  have hDomB : Dom (fun i : WidePacket cutoff => i.1.description.count) batches :=
    Staff.diameter batches hBatches
  have hDomL : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => stageLabelCount parameter i.1.n) :=
    Staff.diameter _ hLabels
  have hpoly : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => C * (i.1.description.count + 1) ^ d) :=
    ⟨d, C, fun _ => le_rfl⟩
  -- Polynomial setup and batches/labels are description-dominated, hence
  -- `≤ K * volume` (`dom_description_le_volume`); shifts/clocks/labels are
  -- charged pointwise to volume above (they need NOT be description-dominated).
  obtain ⟨Kp, hKp⟩ :=
    dom_description_le_volume (p := fun i : WidePacket cutoff => i.1) hpoly
  obtain ⟨Kb, hKb⟩ :=
    dom_description_le_volume (p := fun i : WidePacket cutoff => i.1)
      (hDomB.add hDomL)
  -- Reclock the minted task at the packet volume itself.
  have hclock : ∀ i : WidePacket cutoff,
      C * (i.1.description.count + 1) ^ d +
          size (factorTuple batches shifts clocks parameter i) + 1 ≤
        (Kp + 2 * Kb + 8) * (AdaptivePacketDirect.volume i.1 + 1) := by
    intro i
    have hp := hKp i
    have hb := hKb i
    obtain ⟨h1, h2, h3⟩ := hRC i
    have hexp : (Kp + 2 * Kb + 8) * (AdaptivePacketDirect.volume i.1 + 1) =
        Kp * AdaptivePacketDirect.volume i.1 +
          2 * (Kb * AdaptivePacketDirect.volume i.1) +
          8 * AdaptivePacketDirect.volume i.1 + (Kp + 2 * Kb + 8) := by ring
    rw [hexp, hsize i]
    omega
  refine (hTask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)).bound (Kp + 2 * Kb + 8) (Kp + 2 * Kb + 8) hclock hclock

#print axioms two_pow_n_le_volume
#print axioms factorMint_bounded

end AdaptiveTape.NativeFigureMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
