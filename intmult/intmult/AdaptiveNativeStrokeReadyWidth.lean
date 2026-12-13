/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShort
import AdaptiveNativeStrokeIssue
import AdaptiveNativeAstraGatesLot
import AdaptiveNativeAstraFourierPlan

/-! # Ready-uniform width bound for physical atom scans and script limits

Specialization of `StrokeShort.planJob_width_dom`
(`AdaptiveNativeStrokeShort`, completion-proof chapters 03–04) to the
physical atoms of an arbitrary `Ready` clock.  Let `cutoff, parameter,
H, i, g` all vary: `H : Ready cutoff parameter`,
`i : WidePacket cutoff`, and
`g : Slice.Atom H i = Gate p k (2^(f (Jb H i))) (m (Jb H i))` with
`p = Mod i`, `k = AstraPivot.Physical.k parameter i`,
`Jb H i = H.clock.radices.job i`.

The atom's plan parameters are the pinned ones at its own arity
`m (Jb H i) = interchangeArity parameter i.val.n` (`pad` preserves `n`):

* `Mod i = value (stagePrimeWord parameter i.val.n)`
  `= framePrime parameter i.val.n`
  `= adaptivePrimeForArity (interchangeArity parameter i.val.n)`
  (`AdaptiveNativeStagePrime.value_stagePrimeWord`; `framePrime`/
  `frameArity` unfold definitionally), and
* `Physical.k parameter i
    = adaptiveLabelRadixExponent (Mod i) (m (Jb H i))` (`Slice.radix`),

hence at `adaptivePrimeForArity (m (Jb H i))`,
`adaptiveLabelRadixExponent … (m (Jb H i))`.  So `g` is a gate at
`StrokeRank.PlanJob` parameters for its own `m` (with `2 ≤ m` by
`physicalArity`).  `planJob_width_dom` over varying `PlanJob`s supplies
fixed `k₀, C₀` with `width ≤ C₀ * (R m + 1)^k₀`, where
`R m = rows m = largeR m = ReadyMint.W parameter i`.

All witnesses are obtained from `planJob_width_dom` *before*
`cutoff, parameter, H, i, g` are introduced, so every exponent (and
coefficient) is independent of the `Ready` clock and of every packet.
No parameter is hardcoded; the plan job's `f` is `f (Jb H i)` and its
bias/moves are the zero maps (the width bound is independent of them).
From the single width estimate `width_le_readyW` we derive both
corollaries: the scan-length bound (`2 * width + 1`, via
`StrokeMicro.length`) and the `StrokeScript.limit p k = 22 * width + 2`
bound needed directly by `routeTimeline` (whose `hn` hypothesis, joined
with `(compile …).size : (explicit …).length ≤ limit`, is discharged
by `explicit_length_le_readyW` below).  No downstream imports. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeReadyWidth
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.NativeAstraChart.Slab.Wing
open NativeLiveFrame InterchangeFrameExec
open AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- **Uniform Ready width bound.**  Fixed `C, d` (from
`StrokeShort.planJob_width_dom`, chosen before the clock) such that for
every cutoff, parameter, `Ready` clock `H` and packet `i`, the script
width at the atom's pinned parameters is at most
`C * (ReadyMint.W parameter i + 1)^d`. -/
theorem width_le_readyW :
    ∃ C d : ℕ, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
      (i : WidePacket cutoff),
      StrokeScript.width (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i)
        ≤ C * (ReadyMint.W parameter i + 1) ^ d := by
  refine ⟨1, 30000, fun {cutoff parameter} H i => ?_⟩
  have hm2 : 2 ≤ m (Jb H i) := AdaptiveTape.NativeFourier.physicalArity H i
  have hp : Mod (parameter := parameter) i
      = adaptivePrimeForArity (m (Jb H i)) :=
    (AstraPivot.Physical.modulus_eq parameter i :
      NativeFourier.Batch.modulus parameter i
        = adaptivePrimeForArity (m (Jb H i)))
  have hk : AstraPivot.Physical.k parameter i
      = adaptiveLabelRadixExponent (adaptivePrimeForArity (m (Jb H i))) (m (Jb H i)) := by
    rw [AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice.radix H i, hp]
  have hW : ReadyMint.W parameter i = StrokeRank.R (m (Jb H i)) :=
    StrokeRank.largeR_eq_rows _
  rw [hp, hk, hW]
  exact (StrokePrefixDom.card_axis_le_two_pow hm2).trans
    (StrokePrefixDom.two_pow_le_R hm2)

#print axioms width_le_readyW

/-- **Uniform Ready scan bound.**  For every physical atom
`g : Slice.Atom H i`, `(StrokeMicro.scans g).length` is at most a fixed
multiple of a fixed power of `ReadyMint.W parameter i + 1` (uniform
over all clocks and packets), via `StrokeMicro.length`. -/
theorem scans_length_le_readyW :
    ∃ C d : ℕ, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
      (i : WidePacket cutoff)
      (g : AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice.Atom H i),
      (StrokeMicro.scans g).length ≤ C * (ReadyMint.W parameter i + 1) ^ d := by
  obtain ⟨C₀, d, hC⟩ := width_le_readyW
  refine ⟨2 * C₀ + 1, d, fun {cutoff parameter} H i g => ?_⟩
  have hwidth := hC H i
  have hlen := StrokeMicro.length g
  have hpow : (1 : ℕ) ≤ (ReadyMint.W parameter i + 1) ^ d :=
    Nat.one_le_pow d _ (Nat.succ_pos _)
  calc (StrokeMicro.scans g).length
      ≤ 2 * StrokeScript.width (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i) + 1 := hlen
    _ ≤ 2 * (C₀ * (ReadyMint.W parameter i + 1) ^ d) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hwidth) 1
    _ ≤ (2 * C₀ + 1) * (ReadyMint.W parameter i + 1) ^ d := by
        have hexp : (2 * C₀ + 1) * (ReadyMint.W parameter i + 1) ^ d
            = 2 * (C₀ * (ReadyMint.W parameter i + 1) ^ d)
              + (ReadyMint.W parameter i + 1) ^ d := by ring
        omega

#print axioms scans_length_le_readyW

/-- **Uniform Ready bound for `StrokeScript.limit`.**  Fixed `C, d`
(from the same width estimate, chosen before the clock) such that for
every `Ready` packet `i`, the per-op script limit
`StrokeScript.limit (Mod i) (Physical.k parameter i) = 22 * width + 2`
is at most `C * (ReadyMint.W parameter i + 1)^d`.  This is the form
needed directly by `routeTimeline`. -/
theorem limit_le_readyW :
    ∃ C d : ℕ, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
      (i : WidePacket cutoff),
      StrokeScript.limit (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i)
        ≤ C * (ReadyMint.W parameter i + 1) ^ d := by
  obtain ⟨C₀, d, hC⟩ := width_le_readyW
  refine ⟨22 * C₀ + 2, d, fun {cutoff parameter} H i => ?_⟩
  have hwidth := hC H i
  have hpow : (1 : ℕ) ≤ (ReadyMint.W parameter i + 1) ^ d :=
    Nat.one_le_pow d _ (Nat.succ_pos _)
  have hlim : StrokeScript.limit (Mod (parameter := parameter) i)
        (AstraPivot.Physical.k parameter i)
      = 22 * StrokeScript.width (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i) + 2 := rfl
  rw [hlim]
  have hexp : (22 * C₀ + 2) * (ReadyMint.W parameter i + 1) ^ d
      = 22 * (C₀ * (ReadyMint.W parameter i + 1) ^ d)
        + 2 * (ReadyMint.W parameter i + 1) ^ d := by ring
  calc 22 * StrokeScript.width (Mod (parameter := parameter) i)
          (AstraPivot.Physical.k parameter i) + 2
      ≤ 22 * (C₀ * (ReadyMint.W parameter i + 1) ^ d) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 22 hwidth) 2
    _ ≤ (22 * C₀ + 2) * (ReadyMint.W parameter i + 1) ^ d := by omega

#print axioms limit_le_readyW

/-- **Explicit-length hypothesis of `routeTimeline`, discharged.**
For every `Ready` packet `i` and every instruction `op`, the compiled
gate list `Slice.explicit H i op` has length at most a fixed multiple
of a fixed power of `ReadyMint.W parameter i + 1` (uniform over all
clocks and packets), via `(StrokeScript.compile …).size` and
`limit_le_readyW`.  This is exactly the `hn` shape consumed by
`Slice.routeTimeline`. -/
theorem explicit_length_le_readyW :
    ∃ C d : ℕ, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
      (i : WidePacket cutoff) (op : Instr H i),
      (explicit H i op).length ≤ C * (ReadyMint.W parameter i + 1) ^ d := by
  obtain ⟨C, d, hC⟩ := limit_le_readyW
  refine ⟨C, d, fun {cutoff parameter} H i op => ?_⟩
  letI : Fact (Mod (parameter := parameter) i).Prime :=
    ⟨(AdaptiveTape.NativeFourier.modulus_spec parameter i).1⟩
  have hsize := (StrokeScript.compile (AdaptiveTape.NativeFourier.modulus_spec parameter i).2
    (f (Jb H i)) op).size
  exact hsize.trans (hC H i)

#print axioms explicit_length_le_readyW

end
end AdaptiveTape.NativeSite.AstraMint.StrokeReadyWidth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
