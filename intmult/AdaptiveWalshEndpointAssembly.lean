/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStateStage
import AdaptiveWalshErrorDischarge
import AdaptiveWalshFreeLiveTransforms

/-! # Walsh endpoint assembly: terminal sequential-vs-transform, and the
discharged-width `emission_error` corollary

Two honest assembly steps towards `WalshPieceEmission`, in two parts.

## (a) `terminal_seq_eq_transform`: what is proved, and what is not

`AdaptiveWalshStateStage` proves the component laws (exactness of a
`±1` packed MAC, and the `-½` stage as magnitude-floor halving) but
explicitly does **not** prove the level-0 identification, and its
`FitsAt` headroom hypothesis is stated on the *wrapped* stage aspects.
That wrapped form is vacuous: every grain aspect is in focus
(`Grid.aspect_f`), so `StateStage.FitsAt x` holds for every `x`
(proved below as `fitsAt_always`).  Hence the identification **cannot**
be proved from `FitsAt` as stated — the headroom actually needed is
that the two unnormalized butterfly intermediates, as exact cells,
fit in `w` bits (before wrapping).  That hypothesis is `SeqFits`
below, and under `SeqFits` the identification **is** proved here:

* `seq_eq_transform`: the three-stage sequential composition with the
  exact coefficients the terminal butterflies actually emit
  (`exactFraction ∘ hermiteFractionValue ∘ loQ`, resp. `hiQ`, then
  `exactFraction (-1/2)`) equals the one-shot upstream
  `PhysicalWalshBase.transform` (common denominator `1`, one
  `Grid.divA 1` = one `slash 1`, one `Grid.wrapMap w`), at every
  output index `b`.
* `butterflies_out_eq_transform`: the same for the actual
  `butterflies` pass output of `AdaptiveWalshFreeLiveTransforms`, on
  any fiber `g` of the `terminalCells` layout.
* `terminalLane_out_eq_transform`: hence for the actual
  `terminalLane.out` records on the live lane.

Residual hypothesis for (a), exactly: `SeqFits x` — componentwise
`|loCell x j| < 2^w` and `|hiCell x j| < 2^w` for the exact
(unwrapped) lo/hi butterfly cells.  `StateStage.FitsAt` (wrapped) is
strictly weaker (in fact vacuous) and is **not** sufficient; no
counterexample is claimed here, only that the stated `FitsAt` does
not logically provide the exact-cell bounds the component lemmas
consume (their `fits`/`hfit` hypotheses are on exact cells).

## (b) `emission_error` with the width hypothesis discharged

`AdaptiveWalshErrorDischarge` settles the three named hypotheses of
`AdaptiveWalshEmissionError.emission_error` as follows (verified by
reading that file):

* `hWidth_le_batch`: **discharged** unconditionally
  (`hWidth_le_batch_discharge`, indeed pointwise for all `k`).
* `hodd_complete`: discharged **only for the true physical Odd
  butterfly** `oddButterflyEE s` (`hodd_complete_oddButterfly`, via
  upstream `PhysicalWalsh.Odd.complete_error`).  As universally
  quantified over an arbitrary supplied `butterfly` in `emission_error`
  it is false in general; the honest discharged form fixes the
  butterfly.
* `hexactFold`: **not discharged**; isolated there as the single
  named hypothesis `ExactFoldIdentification`.

Accordingly `emission_error_assembled` below is the
`emission_error` corollary with `hWidth_le_batch` **replaced** by the
discharged version, the conclusion specialised to the true butterfly
`oddButterflyEE bits.card` (the only form in which `hodd_complete`
holds), and the remaining per-root hypothesis named exactly
`hexactFold` (the `ExactFoldIdentification` equation: trajectory
exact operator applied to the gathered initial array equals the
foldl-`idealRowEE` state).  The local contract hypotheses
(`contract_trajectory_eq`, initial shape, schedule, contraction,
payload norm) are unchanged from `emission_error`.

No `sorry`/`admit`/custom axioms.
-/

set_option maxHeartbeats 8000000
set_option autoImplicit false

namespace AdaptiveTape.EndpointAssembly

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.EmissionError
open AdaptiveTape.EmissionErrorDischarge
open AdaptiveTape.StateStage
open AdaptiveTape.SharedExecution
open scoped Classical

open private loQ hiQ halfQ loSrc hiSrc loAcc hiAcc plus minus minusHalf
  from AdaptiveWalshTerminalChild
open private termSlot butterflies rejoinLane from AdaptiveWalshFreeLiveTransforms
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private realArgs imagArgs packedComponents from AdaptiveWalshPackedRational

/-! ## (a.0) `StateStage.FitsAt` is vacuous (wrapped aspects are always in focus) -/

/-- The wrapped-aspect headroom `StateStage.FitsAt` holds for every
input, since every grain aspect is in focus (`Grid.aspect_f`).  It
therefore cannot supply the exact-cell bounds used below. -/
theorem fitsAt_always {w : ℕ} (x : Fin 4 → Dusk.Grain w) : FitsAt x :=
  ⟨fun j => Grid.aspect_f _, fun u j _ => Grid.aspect_f _⟩

/-! ## (a.1) Exact-cell headroom and the exact butterfly cells -/

/-- Sign of the low butterfly stage at `j` (as an integer multiplier). -/
def loSign (j : Fin 4) : ℤ := if j.val % 2 = 0 then 1 else -1

/-- Sign of the high butterfly stage at `j`. -/
def hiSign (j : Fin 4) : ℤ := if j.val < 2 then 1 else -1

/-- The exact (unwrapped) low-stage cell at `j`. -/
def loCell {w : ℕ} (x : Fin 4 → Dusk.Grain w) (j : Fin 4) : Grid.Cell :=
  ⟨loSign j * (Grid.aspect (x (loSrc j))).re + (Grid.aspect (x (loAcc j))).re,
   loSign j * (Grid.aspect (x (loSrc j))).im + (Grid.aspect (x (loAcc j))).im⟩

/-- The exact (unwrapped) high-stage cell at `j`, from the low cells. -/
def hiCell {w : ℕ} (x : Fin 4 → Dusk.Grain w) (j : Fin 4) : Grid.Cell :=
  ⟨hiSign j * (loCell x (hiSrc j)).re + (loCell x (hiAcc j)).re,
   hiSign j * (loCell x (hiSrc j)).im + (loCell x (hiAcc j)).im⟩

/-- The headroom actually consumed by the component lemmas: both
exact butterfly intermediates fit componentwise in `w` bits. -/
def SeqFits {w : ℕ} (x : Fin 4 → Dusk.Grain w) : Prop :=
  (∀ j, |(loCell x j).re| < (2 : ℤ) ^ w ∧ |(loCell x j).im| < (2 : ℤ) ^ w) ∧
  (∀ j, |(hiCell x j).re| < (2 : ℤ) ^ w ∧ |(hiCell x j).im| < (2 : ℤ) ^ w)

/-! ## (a.2) The coefficients the butterflies actually emit: `exactFraction` at `±1` and `-1/2` -/

theorem exactFraction_pm_den {s : ℚ} (hs : s = 1 ∨ s = -1) :
    Bits.value (exactFraction s).2 = 1 := by
  have hbound : s.den < 2 ^ (s.den + 1) := by
    have h := Nat.lt_two_pow_self (n := s.den + 1)
    omega
  have hv : Bits.value (exactFraction s).2 = s.den :=
    Bits.value_phrase hbound
  rw [hv]
  rcases hs with rfl | rfl <;> decide

theorem exactFraction_pm_whole {s : ℚ} (hs : s = 1 ∨ s = -1) :
    Grid.whole (exactFraction s).1 = (if s = 1 then (1 : ℤ) else -1) := by
  have hval := (exactFraction_spec s).1
  unfold hermiteFractionValue at hval
  rw [exactFraction_pm_den hs] at hval
  simp only [Nat.cast_one, div_one] at hval
  rcases hs with rfl | rfl
  · simp only [↓reduceIte]
    exact_mod_cast hval
  · simp only [show ¬ ((-1 : ℚ) = 1) by norm_num, ↓reduceIte]
    exact_mod_cast hval

theorem exactFraction_half_den :
    Bits.value (exactFraction (-1 / 2 : ℚ)).2 = 2 := by
  have hbound : (-1 / 2 : ℚ).den < 2 ^ ((-1 / 2 : ℚ).den + 1) := by
    have h := Nat.lt_two_pow_self (n := (-1 / 2 : ℚ).den + 1)
    omega
  have hv : Bits.value (exactFraction (-1 / 2 : ℚ)).2 = (-1 / 2 : ℚ).den :=
    Bits.value_phrase hbound
  rw [hv]
  norm_num

theorem exactFraction_half_whole :
    Grid.whole (exactFraction (-1 / 2 : ℚ)).1 = -1 := by
  have hval := (exactFraction_spec (-1 / 2 : ℚ)).1
  unfold hermiteFractionValue at hval
  rw [exactFraction_half_den] at hval
  have h2 : (Grid.whole (exactFraction (-1 / 2 : ℚ)).1 : ℚ) = -1 := by
    have h := hval
    norm_num at h ⊢
    linarith [h]
  exact_mod_cast h2

/-! ### Fit side-conditions for the `±1` packed MAC, from exact-cell bounds -/

theorem pm_fits_re {w : ℕ} {s : ℚ} (hs : s = 1 ∨ s = -1)
    (x a : Dusk.Grain w)
    (hb : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re +
      (Grid.aspect a).re| < (2 : ℤ) ^ w) :
    (Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).1.length := by
  have hsrc : Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 =
      (Grid.aspect x).re := by
    rw [show Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 =
        (Grid.content (Grid.disp (Dusk.mark x))).1 from rfl, Grid.pullG]
  have hacc : Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 =
      (Grid.aspect a).re := by
    rw [show Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 =
        (Grid.content (Grid.disp (Dusk.mark a))).1 from rfl, Grid.pullG]
  rw [hsrc, hacc,
    show Grid.whole (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.1 =
      Grid.whole (exactFraction s).1 from rfl, exactFraction_pm_whole hs,
    show Bits.value (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2 =
      Bits.value (exactFraction s).2 from rfl, exactFraction_pm_den hs]
  have hlen : (realArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).1.length = w + 1 := by
    simp [realArgs, Dusk.mark]
  rw [hlen]
  simp only [Nat.cast_one, mul_one, Nat.div_one]
  have hna : ((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re +
      (Grid.aspect a).re).natAbs < 2 ^ w := by
    have h2 : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re +
        (Grid.aspect a).re| = (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re +
        (Grid.aspect a).re).natAbs : ℤ) := by simp
    rw [h2] at hb
    exact_mod_cast hb
  have hmul : (Grid.aspect x).re * (if s = 1 then (1 : ℤ) else -1) =
      (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re := mul_comm _ _
  rw [hmul]
  exact hna.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self w))

theorem pm_fits_im {w : ℕ} {s : ℚ} (hs : s = 1 ∨ s = -1)
    (x a : Dusk.Grain w)
    (hb : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
      (Grid.aspect a).im| < (2 : ℤ) ^ w) :
    (Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 *
        Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.1 +
      Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 *
        ↑(Bits.value (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2)).natAbs /
        Bits.value (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2 <
        2 ^ (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).1.length := by
  have hsrc : Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 =
      (Grid.aspect x).im := by
    rw [show Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.1 =
        (Grid.content (Grid.disp (Dusk.mark x))).2 from rfl, Grid.pullG]
  have hacc : Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 =
      (Grid.aspect a).im := by
    rw [show Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.2.2 =
        (Grid.content (Grid.disp (Dusk.mark a))).2 from rfl, Grid.pullG]
  rw [hsrc, hacc,
    show Grid.whole (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.1 =
      Grid.whole (exactFraction s).1 from rfl, exactFraction_pm_whole hs,
    show Bits.value (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).2.1.2 =
      Bits.value (exactFraction s).2 from rfl, exactFraction_pm_den hs]
  have hlen : (imagArgs (exactFraction s, Dusk.mark x, Dusk.mark a)).1.length = w + 1 := by
    simp [imagArgs, Dusk.mark]
  rw [hlen]
  simp only [Nat.cast_one, mul_one, Nat.div_one]
  have hna : ((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
      (Grid.aspect a).im).natAbs < 2 ^ w := by
    have h2 : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
        (Grid.aspect a).im| = (((if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
        (Grid.aspect a).im).natAbs : ℤ) := by simp
    rw [h2] at hb
    exact_mod_cast hb
  have hmul : (Grid.aspect x).im * (if s = 1 then (1 : ℤ) else -1) =
      (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im := mul_comm _ _
  rw [hmul]
  exact hna.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self w))

/-- Aspect of a `±1` packed MAC with the emitted `exactFraction`
coefficient: the exact cell, under the exact-cell bound. -/
theorem aspect_exactFraction_pm {w : ℕ} {s : ℚ} (hs : s = 1 ∨ s = -1)
    (x a : Dusk.Grain w)
    (hbRe : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re +
      (Grid.aspect a).re| < (2 : ℤ) ^ w)
    (hbIm : |(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
      (Grid.aspect a).im| < (2 : ℤ) ^ w) :
    Grid.aspect (walshGrainMulAdd (exactFraction s) x a) =
      (⟨(if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).re + (Grid.aspect a).re,
        (if s = 1 then (1 : ℤ) else -1) * (Grid.aspect x).im +
          (Grid.aspect a).im⟩ : Grid.Cell) :=
  aspect_grainMulAdd_pm_one (exactFraction_spec s).1 hs (exactFraction_spec s).2
    x a (pm_fits_re hs x a hbRe) (pm_fits_im hs x a hbIm) ⟨hbRe, hbIm⟩

/-! ### The final `-½` stage with the emitted `exactFraction (-1/2)` -/

theorem content_exactFraction_half {w : ℕ} (v : Dusk.Grain w)
    (hbRe : |(Grid.aspect v).re| < (2 : ℤ) ^ w)
    (hbIm : |(Grid.aspect v).im| < (2 : ℤ) ^ w) :
    Grid.content (packedComponents
        (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v)) =
      (⟨Grid.slash 1 (Grid.aspect v).re, Grid.slash 1 (Grid.aspect v).im⟩ : Grid.Cell) := by
  have hre : Grid.whole (walshRationalMulAdd
      (realArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v))) =
      Grid.slash 1 (Grid.aspect v).re := by
    apply whole_half_self (w := w)
    · rw [show Grid.whole (realArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v)).2.2.1 =
          (Grid.content (Grid.disp (Dusk.mark v))).1 from rfl, Grid.pullG]
    · rw [show Grid.whole (realArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v)).2.2.2 =
          (Grid.content (Grid.disp (Dusk.mark v))).1 from rfl, Grid.pullG]
    · exact exactFraction_half_whole
    · exact exactFraction_half_den
    · simp [realArgs, Dusk.mark]
    · exact hbRe
  have him : Grid.whole (walshRationalMulAdd
      (imagArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v))) =
      Grid.slash 1 (Grid.aspect v).im := by
    apply whole_half_self (w := w)
    · rw [show Grid.whole (imagArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v)).2.2.1 =
          (Grid.content (Grid.disp (Dusk.mark v))).2 from rfl, Grid.pullG]
    · rw [show Grid.whole (imagArgs (exactFraction (-1 / 2 : ℚ), Dusk.mark v, Dusk.mark v)).2.2.2 =
          (Grid.content (Grid.disp (Dusk.mark v))).2 from rfl, Grid.pullG]
    · exact exactFraction_half_whole
    · exact exactFraction_half_den
    · simp [imagArgs, Dusk.mark]
    · exact hbIm
  ext <;> simp [packedComponents, Grid.content, hre, him]

theorem grainMulAdd_half_eq_wrap {w : ℕ} (v : Dusk.Grain w)
    (hbRe : |(Grid.aspect v).re| < (2 : ℤ) ^ w)
    (hbIm : |(Grid.aspect v).im| < (2 : ℤ) ^ w) :
    walshGrainMulAdd (exactFraction (-1 / 2 : ℚ)) v v =
      Grid.wrapMap w (⟨Grid.slash 1 (Grid.aspect v).re,
        Grid.slash 1 (Grid.aspect v).im⟩ : Grid.Cell) := by
  unfold walshGrainMulAdd
  rw [content_exactFraction_half v hbRe hbIm]

/-! ## (a.3) The one-shot transform cell -/

theorem coeff_denom_one (b : Fin 4) :
    KernelPassMix.denom (PhysicalWalshBase.coeff b) = 1 := by
  have hfun : (fun j => (PhysicalWalshBase.coeff b j).2) = fun _ => 1 := by
    funext j; rfl
  unfold KernelPassMix.denom
  rw [hfun, Finset.sup_const (Finset.univ_nonempty)]

theorem accum_re {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) :
    (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).re =
      ∑ j : Fin 4, (KernelPassMix.numerator
        (KernelPassMix.denom (PhysicalWalshBase.coeff b))
        (PhysicalWalshBase.coeff b j)) * (Grid.aspect (x j)).re := by
  change QuadraticAlgebra.reₗ (-1 : ℤ) 0
    (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)) = _
  rw [KernelPassMix.accum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, zsmul_eq_mul]
  rfl

theorem accum_im {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) :
    (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).im =
      ∑ j : Fin 4, (KernelPassMix.numerator
        (KernelPassMix.denom (PhysicalWalshBase.coeff b))
        (PhysicalWalshBase.coeff b j)) * (Grid.aspect (x j)).im := by
  change QuadraticAlgebra.imₗ (-1 : ℤ) 0
    (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)) = _
  rw [KernelPassMix.accum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, zsmul_eq_mul]
  rfl


theorem bits00 : PhysicalWalshBase.bits 0 0 = 0 := by decide
theorem bits01 : PhysicalWalshBase.bits 0 1 = 0 := by decide
theorem bits10 : PhysicalWalshBase.bits 1 0 = 1 := by decide
theorem bits11 : PhysicalWalshBase.bits 1 1 = 0 := by decide
theorem bits20 : PhysicalWalshBase.bits 2 0 = 0 := by decide
theorem bits21 : PhysicalWalshBase.bits 2 1 = 1 := by decide
theorem bits30 : PhysicalWalshBase.bits 3 0 = 1 := by decide
theorem bits31 : PhysicalWalshBase.bits 3 1 = 1 := by decide

/-- The exact hi-stage cell is the one-shot accumulator cell (Walsh
factorisation of the `±1` row), componentwise. -/
theorem hiCell_re_eq_accum {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) :
    (hiCell x b).re =
      (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).re := by
  rw [accum_re]
  fin_cases b <;>
    simp only [hiCell, loCell, loSign, hiSign, loSrc, loAcc, hiSrc, hiAcc,
      coeff_denom_one, KernelPassMix.numerator, PhysicalWalshBase.coeff,
      Fin.sum_univ_four, bits00, bits01, bits10, bits11, bits20, bits21, bits30,
      bits31] <;>
    norm_num [bits00, bits01, bits10, bits11, bits20, bits21, bits30, bits31] <;> first | (simp only [show ((2 : ZMod 2) = 0) from by decide, if_true]; ring) | ring

theorem hiCell_im_eq_accum {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) :
    (hiCell x b).im =
      (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).im := by
  rw [accum_im]
  fin_cases b <;>
    simp only [hiCell, loCell, loSign, hiSign, loSrc, loAcc, hiSrc, hiAcc,
      coeff_denom_one, KernelPassMix.numerator, PhysicalWalshBase.coeff,
      Fin.sum_univ_four, bits00, bits01, bits10, bits11, bits20, bits21, bits30,
      bits31] <;>
    norm_num [bits00, bits01, bits10, bits11, bits20, bits21, bits30, bits31] <;> first | (simp only [show ((2 : ZMod 2) = 0) from by decide, if_true]; ring) | ring

theorem transform_eq_wrap {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) :
    PhysicalWalshBase.transform x b =
      Grid.wrapMap w (⟨Grid.slash 1 (hiCell x b).re,
        Grid.slash 1 (hiCell x b).im⟩ : Grid.Cell) := by
  unfold PhysicalWalshBase.transform KernelPassMix.rounded
  rw [coeff_denom_one b]
  congr 1
  ext
  · change Grid.slash 1
      (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).re =
      Grid.slash 1 (hiCell x b).re
    rw [hiCell_re_eq_accum]
  · change Grid.slash 1
      (KernelPassMix.accum (PhysicalWalshBase.coeff b) (Grid.aspect ∘ x)).im =
      Grid.slash 1 (hiCell x b).im
    rw [hiCell_im_eq_accum]

/-! ## (a.4) The sequential identification -/

/-- Low-stage sequential grains with the emitted coefficients. -/
noncomputable def seqLo {w : ℕ} (x : Fin 4 → Dusk.Grain w) (j : Fin 4) : Dusk.Grain w :=
  walshGrainMulAdd (exactFraction (hermiteFractionValue (loQ j)))
    (x (loSrc j)) (x (loAcc j))

/-- High-stage sequential grains with the emitted coefficients. -/
noncomputable def seqHi {w : ℕ} (x : Fin 4 → Dusk.Grain w) (j : Fin 4) : Dusk.Grain w :=
  walshGrainMulAdd (exactFraction (hermiteFractionValue (hiQ j)))
    (seqLo x (hiSrc j)) (seqLo x (hiAcc j))

theorem aspect_seqLo {w : ℕ} (x : Fin 4 → Dusk.Grain w) (hfit : SeqFits x) (j : Fin 4) :
    Grid.aspect (seqLo x j) = loCell x j := by
  have hs : hermiteFractionValue (loQ j) = (if j.val % 2 = 0 then (1 : ℚ) else -1) :=
    loQ_value j
  have hs1 : (if j.val % 2 = 0 then (1 : ℚ) else -1) = 1 ∨
      (if j.val % 2 = 0 then (1 : ℚ) else -1) = -1 := by split <;> simp_all
  have hb := hfit.1 j
  have e1 : (if (if j.val % 2 = 0 then (1 : ℚ) else -1) = 1 then (1 : ℤ) else -1) =
      loSign j := by
    by_cases hj : j.val % 2 = 0
    · simp [loSign, hj]
    · simp only [hj, ↓reduceIte, loSign]
      norm_num
  unfold seqLo
  rw [hs]
  have h := aspect_exactFraction_pm hs1 (x (loSrc j)) (x (loAcc j))
    (s := if j.val % 2 = 0 then (1 : ℚ) else -1) (e1 ▸ hb.1) (e1 ▸ hb.2)
  rw [e1] at h
  rw [h]
  rfl

theorem aspect_seqHi {w : ℕ} (x : Fin 4 → Dusk.Grain w) (hfit : SeqFits x) (j : Fin 4) :
    Grid.aspect (seqHi x j) = hiCell x j := by
  have hs : hermiteFractionValue (hiQ j) = (if j.val < 2 then (1 : ℚ) else -1) :=
    hiQ_value j
  have hs1 : (if j.val < 2 then (1 : ℚ) else -1) = 1 ∨
      (if j.val < 2 then (1 : ℚ) else -1) = -1 := by split <;> simp_all
  have hb := hfit.2 j
  have e1 : (if (if j.val < 2 then (1 : ℚ) else -1) = 1 then (1 : ℤ) else -1) =
      hiSign j := by
    unfold hiSign; split <;> norm_num at * <;> simp_all
  unfold seqHi
  rw [hs]
  have h := aspect_exactFraction_pm hs1 (seqLo x (hiSrc j)) (seqLo x (hiAcc j))
    (s := if j.val < 2 then (1 : ℚ) else -1) ?_ ?_
  · rw [aspect_seqLo x hfit (hiSrc j), aspect_seqLo x hfit (hiAcc j)] at h
    rw [e1] at h
    rw [h]
    simp [hiCell]
  · rw [aspect_seqLo x hfit (hiSrc j), aspect_seqLo x hfit (hiAcc j),
      show (if (if j.val < 2 then (1 : ℚ) else -1) = 1 then (1 : ℤ) else -1) = hiSign j from e1]
    exact hb.1
  · rw [aspect_seqLo x hfit (hiSrc j), aspect_seqLo x hfit (hiAcc j),
      show (if (if j.val < 2 then (1 : ℚ) else -1) = 1 then (1 : ℤ) else -1) = hiSign j from e1]
    exact hb.2

/-- **Terminal sequential = one-shot transform** (grain level, emitted
coefficients), under the exact-cell headroom `SeqFits`. -/
theorem seq_eq_transform {w : ℕ} (x : Fin 4 → Dusk.Grain w) (hfit : SeqFits x)
    (b : Fin 4) :
    walshGrainMulAdd (exactFraction (-1 / 2 : ℚ)) (seqHi x b) (seqHi x b) =
      PhysicalWalshBase.transform x b := by
  have hb := hfit.2 b
  rw [grainMulAdd_half_eq_wrap (seqHi x b) ?_ ?_, transform_eq_wrap x b]
  · congr 2 <;> rw [aspect_seqHi x hfit b]
  · rw [aspect_seqHi x hfit b]; exact hb.1
  · rw [aspect_seqHi x hfit b]; exact hb.2

#print axioms seq_eq_transform
#print axioms fitsAt_always

/-! ## (a.5) Identification with the actual `butterflies` / `terminalLane` records -/

/-- A packed MAC pass emits exactly the `exactFraction`-coefficient
grain MAC at each row. -/
theorem mac_out {I : Type} {k n l : ℕ}
    (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (a b : Fin n → Fin n) (i : I) (z : Fin n) :
    (mac l x q a b).out i z =
      walshGrainMulAdd (exactFraction (q z)) (x i (a z)) (x i (b z)) := rfl

theorem termSlot_terminalCells {fibers : ℕ} (g : Fin fibers) (b : Fin 4)
    (f : Fin 4 → Fin 4) :
    termSlot (terminalCells fibers (g, b)) f = terminalCells fibers (g, f b) := by
  simp [termSlot]

theorem butterflies_out_eq_transform {I : Type} {precision fibers : ℕ}
    (x : WalshPieceState (fun _ : I => precision) (fun _ => fibers * 4))
    (i : I) (g : Fin fibers) (b : Fin 4)
    (hfit : SeqFits (fun j => x i (terminalCells fibers (g, j)))) :
    (butterflies x).out i (terminalCells fibers (g, b)) =
      PhysicalWalshBase.transform
        (fun j => x i (terminalCells fibers (g, j))) b := by
  set W := FixedPoint.componentBits precision with hW
  set xg : Fin 4 → Dusk.Grain W :=
    fun j => x i (terminalCells fibers (g, j)) with hxg
  have hcell : ∀ (f : Fin 4 → Fin 4) (j : Fin 4),
      termSlot (terminalCells fibers (g, j)) f = terminalCells fibers (g, f j) :=
    fun f j => termSlot_terminalCells g j f
  have hsymm : ∀ j : Fin 4,
      ((terminalCells fibers).symm (terminalCells fibers (g, j))).2 = j :=
    fun j => by simp
  -- The three stages, unfolded definitionally from `butterflies`.
  show (mac 0 (mac 0 (mac 0 x
      (fun j => hermiteFractionValue (loQ ((terminalCells fibers).symm j).2))
      (fun j => termSlot j loSrc) (fun j => termSlot j loAcc)).out
      (fun j => hermiteFractionValue (hiQ ((terminalCells fibers).symm j).2))
      (fun j => termSlot j hiSrc) (fun j => termSlot j hiAcc)).out
      (fun _ => hermiteFractionValue (halfQ 0)) id id).out
      i (terminalCells fibers (g, b)) = _
  rw [mac_out]
  have hhalf : hermiteFractionValue (halfQ (0 : Fin 4)) = -1 / 2 := halfQ_value 0
  rw [hhalf]
  simp only [id_eq]
  have hstage2 : ∀ j : Fin 4,
      (mac 0 (mac 0 x
        (fun j => hermiteFractionValue (loQ ((terminalCells fibers).symm j).2))
        (fun j => termSlot j loSrc) (fun j => termSlot j loAcc)).out
        (fun j => hermiteFractionValue (hiQ ((terminalCells fibers).symm j).2))
        (fun j => termSlot j hiSrc) (fun j => termSlot j hiAcc)).out
        i (terminalCells fibers (g, j)) = seqHi xg j := by
    intro j
    rw [mac_out]
    have key : ∀ k : Fin 4,
        (mac 0 x (fun j => hermiteFractionValue (loQ ((terminalCells fibers).symm j).2))
          (fun j => termSlot j loSrc) (fun j => termSlot j loAcc)).out
          i (terminalCells fibers (g, k)) = seqLo xg k := by
      intro k
      rw [mac_out, hsymm k, hcell loSrc k, hcell loAcc k]
      rfl
    unfold seqHi
    rw [hsymm j, hcell hiSrc j, hcell hiAcc j, key (hiSrc j), key (hiAcc j)]
  rw [hstage2 b]
  exact seq_eq_transform xg hfit b

/-- **Terminal lane records = one-shot transform**, under `SeqFits`
on the lane segment. -/
theorem terminalLane_out_eq_transform {I : Type} {n fibers precision : ℕ}
    (e : Fin (fibers * 4) ↪ Fin n)
    (y : WalshPieceState (fun _ : I => precision) (fun _ => n))
    (i : I) (g : Fin fibers) (b : Fin 4)
    (hfit : SeqFits (fun j => y i (e (terminalCells fibers (g, j))))) :
    (terminalLane e y).out i (e (terminalCells fibers (g, b))) =
      PhysicalWalshBase.transform
        (fun j => y i (e (terminalCells fibers (g, j)))) b := by
  have hit : (terminalLane e y).out i (e (terminalCells fibers (g, b))) =
      (butterflies (fun i => y i ∘ e)).out i (terminalCells fibers (g, b)) := by
    have h : ∃ a, e a = e (terminalCells fibers (g, b)) :=
      ⟨terminalCells fibers (g, b), rfl⟩
    have eq : Classical.choose h = terminalCells fibers (g, b) :=
      e.injective (Classical.choose_spec h)
    change rejoinLane e (y i) ((butterflies (fun i => y i ∘ e)).out i)
      (e (terminalCells fibers (g, b))) = _
    simp [rejoinLane, h, eq]
  rw [hit]
  exact butterflies_out_eq_transform (fun i => y i ∘ e) i g b hfit

#print axioms terminalLane_out_eq_transform
#print axioms butterflies_out_eq_transform

/-! ## (b) `emission_error` assembled from the discharged width -/

/-- `emission_error` with `hWidth_le_batch` **replaced** by the
discharged `hWidth_le_batch_discharge`
(`AdaptiveWalshErrorDischarge`), the conclusion specialised to the
true Odd butterfly `oddButterflyEE bits.card` — the only butterfly
for which `hodd_complete` holds (`hodd_complete_oddButterfly`) — and
the remaining per-root hypothesis named exactly `hexactFold`
(trajectory exact operator = foldl-`idealRowEE` state, the
`ExactFoldIdentification` equation).  All local contract hypotheses
are unchanged from `AdaptiveWalshEmissionError.emission_error`. -/
theorem emission_error_assembled (mPow : ℕ)
    (hexactFold : ∀ {k : ℕ} (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
      (p : Equiv.Perm (Fin k))
      (inpTraj : WalshEmittedTrajectory
        (extentEE (contractArity k) (walshBatchWidth k) k bits.card) k),
      (∀ j, inpTraj.initial j =
        LocalGather.zeroAfter (2 ^ k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
      ∀ j : Fin (2 ^ k),
        exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps
          (recordArray inpTraj.initial)
          ⟨j.val, j.isLt.trans_le (extentEE_ge (walshBatchWidth_pos k)
            (by simpa using bits.card_le_univ))⟩ =
          ((Pieces.schedule (contractArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
              k bits.card (componentBits k)).foldl
            (fun y p => idealRowEE (contractArity k) p y)
            (fun n => value k (LocalGather.zeroAfter (2 ^ k)
              (LocalGather.lift (LocalGather.gatherInput p payload)) n))) j.val) :
    ∀ᶠ k : ℕ in atTop, ∀ (bits : Finset (Fin k)) (payload : Fin (2 ^ k) → Record k)
      (p : Equiv.Perm (Fin k))
      (occ : PhysicalWalsh.PaddingHeader.extra (contractArity k) (walshBatchWidth k)
        k bits.card ≤ 2 ^ k)
      (c : LocalContract k bits.card (LocalGather.gatherInput p payload))
      (inpTraj : WalshEmittedTrajectory
        (extentEE (contractArity k) (walshBatchWidth k) k bits.card) k),
      (contract_trajectory_eq : c.trajectory = inpTraj) →
      (∀ j, inpTraj.initial j =
        LocalGather.zeroAfter (2 ^ k)
          (LocalGather.lift (LocalGather.gatherInput p payload)) j.val) →
      ∀ B d : ℕ, 1 ≤ B → B ≤ walshBatchWidth k ^ mPow → d ≤ Nat.log 2 k →
      WalshArraySchedule inpTraj.plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 2)) B d 0 inpTraj.steps →
      ‖exactInterval (fun t => walshArrayOperator (inpTraj.plan t)) 0 inpTraj.steps‖ ≤ 1 →
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let L := (Pieces.schedule (contractArity k) (walshBatchWidth k)
        (walshBatchWidth_pos k) k bits.card (componentBits k)).length
      ‖recordArray (ι := Fin (2 ^ k))
          (OddFinishEE bits.card (oddButterflyEE (k := k) bits.card)
            (fun j => c.state L j.val)) -
        WithLp.toLp 2 (BoxFin.flatWalsh (lowWin k bits.card (by simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (LocalGather.gatherInput p payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  apply emission_error_discharged mPow
  intro k bits payload p inpTraj hinit j
  exact hexactFold bits payload p inpTraj hinit j

#print axioms emission_error_assembled

end AdaptiveTape.EndpointAssembly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
