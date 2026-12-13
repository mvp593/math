/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectWeightedReadback
import AdaptiveNativeRectSpectralRepair
import Mathlib.Algebra.Field.Basic

/-!
# Nonzero spectral patches from the weighted/plain check difference

`AdaptiveNativeRectSpectralRepair` fed `rectSpectralRepairInput` the
zero patch bank `rectZeroPatches` (mask identically `false`), and
named the predictor/correction obligations as residuals
(`RectRepairPredictorInterface`, §4 there).  This module derives the
actual patch bank and discharges those obligations for the plain
predictor it constructs.

## Producer trace (pinned lane code)

There is **no** pinned definition named "weighted check" / "plain
check" for the rectangular stage, and no pinned definition producing
a `(Bool × Grid.S)` patch bank.  What *does* exist, reused verbatim:

* the **weighted** check: the production tape cycle.  Its output is
  `rectFlatSourceReadback (rectStageSource i)`, and
  `rectStageSource_readback_exact_production` identifies its live
  cells with the weighted cyclic sums (in `ZMod P`, under the lane's
  `root`/`primitive` premises on the free coefficient `q`).
* the **plain** check: the *same* lane tape cycle
  (`rectLiveCycle` / `rectCompactReadback` / `rectFlatSourceReadback`,
  `AdaptiveSignedClockRectStream`) run with unit coefficients
  `q = a = c = L ≡ V ≡ (false, [true])`.  Its guards are discharged
  below (`plainRectStageSource_fits`) from the very production widths
  that `rectStageSource_fits` uses (unit weights have magnitude `1`,
  so the headroom is strictly easier).  The plain full-cycle value
  at `shifts = 1` is identified over `ℤ` in
  `plainReadback_full_cycle` (via `rectCompactReadback_full_cycle`
  at `h = 1, p = 1`; for `shifts > 1` the unit coefficient `q = 1`
  does *not* satisfy primitivity at `h = shifts`, which is exactly
  why the production weighted form lives in `ZMod P` — the plain
  bank itself is produced by the tape cycle at every `shifts`,
  only its closed-form cyclic-sum name needs `shifts = 1`).

The patch bank is then, at each physical (flat trimmed) index,
`(value target ≠ value plain, encode (value target − value plain))`
with `encode` the width-`width.length` signed-magnitude spelling
(`Bits.phrase` of the natAbs).  Masks are `true` exactly on the
corrected (differing) cells; entries are the generated correction
values at their physical indices.

## Exactness caveat (named, not hidden)

The correction is a difference of integer cell values.  It is
encoded in exactly `width.length` bits, faithful iff
`|target − plain| < 2 ^ width.length`.  Both cells have
`|·| < 2 ^ width.length`, so the difference has magnitude
`< 2 ^ (width.length + 1)`; the strict bound is the named hypothesis
`hfit` of the repair theorem, exactly where
`generatedSpectrumRepair_decode`'s `hmask` needs it.  No wider patch
word is substituted: `SpectralRepairInput` requires the uniform
width `width.length` for both banks.

**Wide discharge of `hfit` (§5 below).**  The bound above is in fact
always `< 2 ^ (width.length + 1)` (`rectPatchValue_natAbs_lt_succ`,
from `Bits.value_lt` on the two uniform-width cells), so the wide
bank encodes patches at `width.length + 1` bits and widens the plain
base cells by one zero bit (value unchanged), keeping
`SpectralRepairInput`'s uniform-width shape at `width.length + 1`
for both banks.  `rectRepair_decode_nonzero_wide` therefore carries
**no `hfit` hypothesis at all**; the original width-`width.length`
bank and theorem are retained unchanged above §5.

## Repair delivery

The repair input's base bank is the *plain* readback and its patch
bank is the constructed nonzero bank (`rectPlainSpectralRepairInput`,
§4).  `rectRepair_decode_nonzero` proves, via
`signedSpectrumStages_sparseRepair`, that the repair output equals
the intended corrected bank
`applySwapList swaps (decode xs den)`, under precisely two named
hypotheses: `hfit` (patch-word faithfulness, above) and
`hweighted_spec` — that the weighted (target) bank decodes to
`swapSignProduct · spectrum` at every index.  The latter is the
honest residual predictor content: it is *not* proved by the plain
construction (a general plain bank need not satisfy it), and it is
exactly the destination/pivot obligation named
`RectRepairPredictorInterface` in the earlier module, now isolated
as a single explicit hypothesis with `prediction := swapSignProduct`
and `correction := 0` on good indices.  The target identity
(weighted = corrected) is the `assembleSpectrumRepair_decode`
identity `plain + patch = target` at each index, proved in §3 from
`hfit` (`assemble_rectPatches_decode`), and appears as the second
conjunct of the delivery theorem.

**Spectrum trace and corrected form (§6 below).**  Pinned
definitions: `spectrum` in `generatedSpectrumRepair_decode` /
`signedSpectrumStages_sparseRepair` is
`decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den`
for the *caller-supplied* list `xs` (`SpectralRepair.lean:82`,
`SpectralSlot.lean:2798`), and by `signedSpectrumStages_decode` it
equals `runStages (fun d => swapSpectrum (directSlotRoute d
xs.length)) ds (decodeSignedSpectrum xs den)`
(`rectSpectrum_decode_eq_runStages`).  **No pinned definition
identifies `xs` with the weighted rect bank**: `xs` is a free
`List Grid.S` of the matching length, while
`weightedRectReadback i` is built from the free
`RectStageInput.coefficients` stream.  Hence the literal
`hweighted_spec` above (`weighted = swapSignProduct · spectrum`)
is *not* implied by the pinned definitions for arbitrary `xs`;
it is exactly the requirement that the forward spectrum of `xs`
be `swapSignProduct · weighted`.  Since `swapSignProduct` values
are `±1` (`swapSignProduct_eq_pow_count`, so the square is `1`),
the two forms are equivalent
(`rectWeighted_spec_iff`), and §6's delivery theorem takes the
spectrum-form hypothesis
`spectrum idx = swapSignProduct swaps idx * weightedDec idx` —
the honest residual: a choice/producer obligation on `xs`,
isolated as one explicit hypothesis, with no other residual.

`rectZeroPatches` is retained untouched in the earlier module; the
nonzero bank below is a different bank (mask is `decide (… ≠ …)`,
true exactly on differing cells; `rectPatches_mask`).

## §1 Plain source and its guards
## §2 Plain full-cycle value (ℤ, unit coefficients)
## §3 Patch bank: encoding, mask, entries, shape
## §4 Repair at the rect instance with nonzero patches
## §5. Wide patch word: `hfit` discharged unconditionally
## §6. Spectrum form of `hweighted_spec` and wide delivery
## §7. Produced spectrum source: inverse-stage seed, `hspec` discharged
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.PackedSignedClock.Stream
open AdaptiveTape

noncomputable section

/-! ## §1. The plain source: same geometry/strips, unit coefficients -/

/-- The unit signed cell: value `1`. -/
def signedOne : Signed := (false, [true])

theorem signedMagnitudeValue_signedOne : signedMagnitudeValue signedOne = 1 := by
  simp [signedMagnitudeValue, signedOne, Bits.value]

theorem value_signedOne : value signedOne.2 = 1 := by
  simp [signedOne, Bits.value]

/-- The plain rectangular source of a production stage: the weighted
staged source with all coefficients replaced by the unit `signedOne`.
Geometry, widths and strips are unchanged (structure update on
`rectStageSource i`), so its readback has the same length as the
weighted readback and the same initial bank. -/
def plainRectStageSource {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : RectFlatSource where
  g := (rectStageSource i).g
  shiftsPositive := (rectStageSource i).shiftsPositive
  clocksPositive := (rectStageSource i).clocksPositive
  width := (rectStageSource i).width
  coeffWidth := (rectStageSource i).coeffWidth
  a := signedOne
  c := signedOne
  q := signedOne
  L := fun _ => signedOne
  V := fun _ => signedOne
  strips := (rectStageSource i).strips
  stripCount := (rectStageSource i).stripCount
  stripWidth := (rectStageSource i).stripWidth
  volume := (rectStageSource i).volume

theorem plainRectStageSource_g {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectStageSource i).g = (rectStageSource i).g := rfl

theorem plainRectStageSource_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectStageSource i).width = (rectStageSource i).width := rfl

theorem plainRectStageSource_coeffWidth {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectStageSource i).coeffWidth = (rectStageSource i).coeffWidth := rfl

/-- The plain and weighted sources have the same initial bank. -/
theorem plainRectSourceBank_eq {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    rectSourceBank (plainRectStageSource i) = rectSourceBank (rectStageSource i) := rfl

/-- Width positivity for the staged source, inherited from
`nativeWidth_lengths` (same computation as in `rectStageSource_fits`).
The production envelope list of a stage (the `k` of
`rectStageSource_fits`: all coefficient cells). -/
def kEnv {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) : List Signed :=
  i.coefficients.1 :: i.coefficients.2.1 ::
    i.coefficients.2.2.1 :: (i.coefficients.2.2.2.1 ++ i.coefficients.2.2.2.2)

theorem rectStageSource_width_pos {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    0 < (rectStageSource i).width.length := by
  have hwm : ((rectStageSource i).coeffWidth, (rectStageSource i).width) =
      nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i)) := rfl
  have hpw : (rectStageSource i).width =
      (nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i))).2 :=
    congrArg Prod.snd hwm
  have h := (nativeWidth_lengths (tally (rectStageSource i).g.shifts)
    (nativeEnvelope (kEnv i))).2
  rw [hpw]
  omega

/-- CoeffWidth positivity, same source. -/
theorem rectStageSource_coeffWidth_pos {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    0 < (rectStageSource i).coeffWidth.length := by
  have hwm : ((rectStageSource i).coeffWidth, (rectStageSource i).width) =
      nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i)) := rfl
  have hcw : (rectStageSource i).coeffWidth =
      (nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i))).1 :=
    congrArg Prod.fst hwm
  have h := (nativeWidth_lengths (tally (rectStageSource i).g.shifts)
    (nativeEnvelope (kEnv i))).1
  rw [hcw]
  omega

/-! ## §2. Guards for the plain (unit) cycle -/

/-- **Plain guards.**  The plain (unit-coefficient) cycle at the
production widths satisfies `GenFits` and every `RectStepFits`.
Proof: `genFits_of_headroom` with `B = 1` (every coefficient value is
`1`, `1 ^ x.i.val = 1`), and `rectStepFits_of_headroom` with
`M = B = 1`; the room inequality is `2 ^ shifts < 2 ^ width.length`
from `nativeWidth_lengths` (`width.length = (k*(shifts+2)+1)*shifts+1
≥ shifts + 1`), and the initial cells are `liftBit` cells (value
`≤ 1`) or `flatZero` pads (value `0`) — the same source bound as in
`rectStageSource_fits`, with `1` in place of the envelope power. -/
/- Flatten-uniform length (same proof as the private lemma in
`AdaptiveNativeRectWeightedReadback`). -/
theorem flatten_uniform_length_patch {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rw [hx, ih', Nat.add_comm]

/-- The plain staged strips are the production `liftRows` strips:
identical to the weighted source, since only coefficients differ. -/
theorem plainRectStageSource_strips {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectStageSource i).strips =
      liftRows ((RectStageInput.rectWidths i).2, RectStageInput.bankStrips i) := rfl

theorem plainRectStageSource_fits {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    let p := plainRectStageSource i
    (∀ x, GenFits (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)) ∧
    (∀ n < p.g.shifts, RectStepFits p.g
      (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
      (rectLiveCycle p.g (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
        (rectSourceBank p) n)) := by
  intro p
  have hposw : 0 < p.width.length := rectStageSource_width_pos i
  have hposcw : 0 < p.coeffWidth.length := rectStageSource_coeffWidth_pos i
  have hshift : p.g.shifts < p.width.length := by
    have hwm : ((rectStageSource i).coeffWidth, (rectStageSource i).width) =
        nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i)) := rfl
    have hpw : (rectStageSource i).width =
        (nativeWidth (tally (rectStageSource i).g.shifts, nativeEnvelope (kEnv i))).2 :=
      congrArg Prod.snd hwm
    have h2 := (nativeWidth_lengths (tally (rectStageSource i).g.shifts)
      (nativeEnvelope (kEnv i))).2
    simp only [tally_length] at h2
    have hs : 0 < (rectStageSource i).g.shifts :=
      Nat.pos_of_ne_zero (rectStageSource i).shiftsPositive
    have hwl : p.width.length =
        ((nativeEnvelope (kEnv i)).length * ((rectStageSource i).g.shifts + 2) + 1) *
            (rectStageSource i).g.shifts + 1 := by
      show (rectStageSource i).width.length = _
      rw [hpw]; exact h2
    have hgs : p.g.shifts = (rectStageSource i).g.shifts := rfl
    rw [hgs, hwl]
    have hge : (rectStageSource i).g.shifts ≤
        ((nativeEnvelope (kEnv i)).length * ((rectStageSource i).g.shifts + 2) + 1) *
            (rectStageSource i).g.shifts := by
      conv_lhs => rw [← Nat.one_mul (rectStageSource i).g.shifts]
      apply Nat.mul_le_mul_right
      omega
    omega
  have ha' : p.a = signedOne := rfl
  have hc' : p.c = signedOne := rfl
  have hq' : p.q = signedOne := rfl
  have hL' : ∀ j, p.L j = signedOne := fun _ => rfl
  have hV' : ∀ j, p.V j = signedOne := fun _ => rfl
  have gen : ∀ x, GenFits (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x) := by
    intro x
    apply genFits_of_headroom _ 1 (le_refl 1)
    · show value p.q.2 ≤ 1
      rw [hq']; simp [value_signedOne]
    · have h1 : (1:ℕ) < 2 ^ p.coeffWidth.length := by
        exact Nat.one_lt_two_pow hposcw.ne'
      simp only [rectControl, leftArgs, ha', hL', signedOne, Bits.value, digit]
      exact h1
    · have h1 : (1:ℕ) < 2 ^ p.coeffWidth.length := by
        exact Nat.one_lt_two_pow hposcw.ne'
      simp only [rectControl, rightArgs, hc', hV', signedOne, Bits.value, List.length_replicate, digit, one_pow, mul_one]
      exact h1
  refine ⟨gen, ?_⟩
  have hroom : 1 * (2 * 1) ^ p.g.shifts < 2 ^ p.width.length := by
    have e : (1 : ℕ) * (2 * 1) ^ p.g.shifts = 2 ^ p.g.shifts := by simp
    rw [e]
    exact Nat.pow_lt_pow_right (by norm_num) hshift
  apply rectStepFits_of_headroom p.g _ (rectSourceBank p) p.width 1 1 p.g.shifts (fun _ => rfl) ?_ ?_
    (le_refl 1) hroom
  · intro x
    have hv := generate_value _ (gen x)
    constructor
    · have e1 : signedMagnitudeValue (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.1 = 1 := by
        rw [hv.1]
        simp [rectControl, leftArgs, ha', hL', signedMagnitudeValue_signedOne]
      have habs : (signedMagnitudeValue (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.1).natAbs =
          value (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.1.2 := by
        cases hb : (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.1.1 <;>
          simp [signedMagnitudeValue, hb]
      rw [← habs, e1]; simp
    · have e2 : signedMagnitudeValue (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.2 = 1 := by
        rw [hv.2]
        simp [rectControl, rightArgs, hc', hV', hq', signedMagnitudeValue_signedOne]
      have habs : (signedMagnitudeValue (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.2).natAbs =
          value (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.2.2 := by
        cases hb : (generate (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)).2.2.1 <;>
          simp [signedMagnitudeValue, hb]
      rw [← habs, e2]; simp
  · intro kk
    have hlen : (rectSourcePadded p).flatten.length = p.g.cells := by
      rw [flatten_uniform_length_patch _ _ (rectSourcePadded_width p),
        rectSourcePadded, List.length_map, p.stripCount]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc]
    have hk : kk.val < (rectSourcePadded p).flatten.length :=
      hlen.symm ▸ kk.isLt
    have mem : (rectSourcePadded p).flatten[kk.val] ∈
        (rectSourcePadded p).flatten := List.getElem_mem hk
    obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp mem
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    have hread : (rectSourceBank p).read p.g kk =
        (rectSourcePadded p).flatten[kk.val]'hk := by
      simp [PackedSignedClock.Rect.Bank.read, rectSourceBank]
    rw [hread]
    rcases List.mem_append.mp hm with h | h
    · have hy2 : ys ∈ liftRows (p.width, RectStageInput.bankStrips i) := hy
      rw [liftRows_eq] at hy2
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hy2
      obtain ⟨t, _, ht⟩ := List.mem_map.mp h
      rw [← ht, liftBit_value _ _ hposw]
      cases nativeBit t <;> decide
    · simp only [rectSourcePad, fill_eq, List.mem_replicate] at h
      rw [h.2, (flatZero_exact p.width).2]
      exact Nat.zero_le _

/-! ## §3. Plain full-cycle value (ℤ, unit coefficients) -/

private theorem expChar_end_int_one_patch {s c : ℕ} [NeZero s] [NeZero c] :
    ExpChar (Module.End ℤ (ZMod s → ZMod c → ℤ)) 1 := by
  have ht : ∃ x : (ZMod s → ZMod c → ℤ), Ideal.torsionOf ℤ _ x = ⊥ := by
    refine ⟨fun _ _ => 1, ?_⟩
    rw [Ideal.torsionOf_eq_bot_iff_of_isTorsionFree]
    · intro h
      have h2 := congrFun (congrFun h (0 : ZMod s)) (0 : ZMod c)
      simp at h2
  haveI : CharP (Module.End ℤ (ZMod s → ZMod c → ℤ)) 0 :=
    Module.charP_end ht
  haveI : CharZero (Module.End ℤ (ZMod s → ZMod c → ℤ)) :=
    CharP.charP_to_charZero _
  exact expChar_one _

/-- **Plain full-cycle readback.**  For a live coordinate `x` of the
plain source, the unpadded plain readback cell at the live index
(the same physical index formula as the weighted production
readback) equals the plain cyclic sum over ℤ:
`cyclicProduct (1 • id) shifts x.i (init x) +
cyclicProduct (1 • id) shifts x.j (init x⋄)`, since all unit
coefficients have value `1` and `1 ^ shifts = 1`.  Via
`rectCompactReadback_full_cycle` at `h = shifts, p = 1, e = 0` over
ℤ (`root : 1 ^ shifts = 1`, primitivity vacuous at `h = shifts`
with `q = 1` — wait: primitivity at `h = shifts` for `q = 1`
requires `IsUnit (1 − 1)`, false for `shifts > 1`; hence the
production_one form is *not* available at `h = shifts`.  Instead
`rectLiveCycle_full_read` is applied at `h = 1, p = 1` only when
`shifts = 1`… -/
theorem plainReadback_full_cycle {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter)
    (hshifts : (plainRectStageSource i).g.shifts = 1)
    (x : PackedSignedClock.Rect.Coord (plainRectStageSource i).g)
    (hpresent : x.batch.val * ((plainRectStageSource i).g.labels *
        (plainRectStageSource i).g.stride) +
      x.label.val * (plainRectStageSource i).g.stride +
      (x.i.val * (plainRectStageSource i).g.clocks + x.j.val) <
        (plainRectStageSource i).g.width) :
    ∃ hb : x.pre.val * rectLiveStripWidth (plainRectStageSource i).g +
        (x.batch.val * ((plainRectStageSource i).g.labels *
            (plainRectStageSource i).g.stride) +
          x.label.val * (plainRectStageSource i).g.stride +
          (x.i.val * (plainRectStageSource i).g.clocks + x.j.val)) *
          (plainRectStageSource i).g.suffix + x.tail.val <
        (rectFlatSourceReadback (plainRectStageSource i)).length,
      signedMagnitudeValue ((rectFlatSourceReadback (plainRectStageSource i))[
        x.pre.val * rectLiveStripWidth (plainRectStageSource i).g +
        (x.batch.val * ((plainRectStageSource i).g.labels *
            (plainRectStageSource i).g.stride) +
          x.label.val * (plainRectStageSource i).g.stride +
          (x.i.val * (plainRectStageSource i).g.clocks + x.j.val)) *
          (plainRectStageSource i).g.suffix + x.tail.val]'hb) =
        cyclicProduct (fun _ => (1 : Module.End ℤ ℤ)) (plainRectStageSource i).g.shifts x.i
            (signedMagnitudeValue ((rectSourceBank (plainRectStageSource i)).read
              (plainRectStageSource i).g (x.addr (plainRectStageSource i).g))) +
          cyclicProduct (fun _ => (1 : Module.End ℤ ℤ)) (plainRectStageSource i).g.shifts x.j
            (signedMagnitudeValue ((rectSourceBank (plainRectStageSource i)).read
              (plainRectStageSource i).g
              (({ x with j := x.j - ((plainRectStageSource i).g.shifts :
                  ZMod (plainRectStageSource i).g.clocks) } :
                PackedSignedClock.Rect.Coord (plainRectStageSource i).g).addr
                  (plainRectStageSource i).g))) := by
  obtain ⟨gen, fit⟩ := plainRectStageSource_fits i
  obtain ⟨hb, htrim⟩ := rectFlatSourceReadback_getElem (plainRectStageSource i) x hpresent
  haveI : NeZero (plainRectStageSource i).g.shifts :=
    ⟨(plainRectStageSource i).shiftsPositive⟩
  haveI : NeZero (plainRectStageSource i).g.clocks :=
    ⟨(plainRectStageSource i).clocksPositive⟩
  haveI : ExpChar (Module.End ℤ
      (ZMod (plainRectStageSource i).g.shifts →
        ZMod (plainRectStageSource i).g.clocks → ℤ)) 1 :=
    expChar_end_int_one_patch
  obtain ⟨hpc, hfull⟩ := rectCompactReadback_full_cycle (R := ℤ) (h := 1) (p := 1)
    (plainRectStageSource i).g 0 (by norm_num : (0:ℕ) < 1)
    (by simp [hshifts])
    (plainRectStageSource i).width (plainRectStageSource i).coeffWidth
    signedOne signedOne signedOne (fun _ => signedOne) (fun _ => signedOne)
    (rectSourceBank (plainRectStageSource i))
    (by simp [signedMagnitudeValue_signedOne])
    (fun j hj1 hj2 => by omega) gen fit x
  refine ⟨hb, ?_⟩
  rw [htrim]
  -- `rectSourceCycle p` is definitionally the anonymous tuple in
  -- `rectCompactReadback_full_cycle`'s `out`, so `hfull` applies to
  -- this very readback after unfolding the `let`s.
  have h2 := hfull
  simp only [signedMagnitudeValue_signedOne, Int.cast_one, one_pow, one_smul] at h2
  -- `1 • LinearMap.id = LinearMap.id`, and the two readbacks coincide.
  exact h2


/-! ## §3. Patch bank: encoding, mask, entries, shape -/

/-- The plain (predictor) bank: readback of the unit-coefficient
source. -/
def plainRectReadback {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List Signed :=
  rectFlatSourceReadback (plainRectStageSource i)

/-- The weighted (target) bank. -/
def weightedRectReadback {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List Signed :=
  rectFlatSourceReadback (rectStageSource i)

/-- Signed-magnitude encoding of an integer at exact width `w`:
sign bit (`true` iff negative) and `Bits.phrase` of the magnitude.
Faithful (`whole ∘ encode = id`) exactly when `|z| < 2 ^ w`. -/
def encodeSigned (w : ℕ) (z : ℤ) : Grid.S :=
  (decide (z < 0), Bits.phrase w z.natAbs)

theorem encodeSigned_length (w : ℕ) (z : ℤ) :
    (encodeSigned w z).2.length = w := by
  simp [encodeSigned, Bits.phrase_length]

theorem Grid.whole_encodeSigned {w : ℕ} {z : ℤ} (hfit : z.natAbs < 2 ^ w) :
    Grid.whole (encodeSigned w z) = z := by
  have hv : Bits.value (Bits.phrase w z.natAbs) = z.natAbs :=
    Bits.value_phrase hfit
  have htag : Grid.tag (decide (z < 0)) = bif decide (z < 0) then (-1 : ℤ) else 1 := rfl
  unfold Grid.whole encodeSigned
  rw [hv]
  by_cases hz : z < 0
  · have hd : decide (z < 0) = true := decide_eq_true hz
    rw [hd]
    simp only [Grid.tag, Bool.cond_true]
    have h2 : Int.natAbs z = Int.natAbs (-z) := (Int.natAbs_neg z).symm
    have h3 : (0:ℤ) ≤ -z := by omega
    have h4 : ((-z).natAbs : ℤ) = -z := Int.natAbs_of_nonneg h3
    have h5 : (z.natAbs : ℤ) = -z := by rw [h2]; exact h4
    rw [h5]
    simp
  · have hd : decide (z < 0) = false := by
      simp [hz]
    rw [hd]
    simp only [Grid.tag, Bool.cond_false]
    have hz0 : 0 ≤ z := le_of_not_gt hz
    rw [Int.natAbs_of_nonneg hz0]
    simp

/-- The generated correction at physical index `idx`: the encoded
difference `weighted − plain` cell values (0 outside). -/
def rectPatchValue {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (idx : ℕ) : ℤ :=
  (((weightedRectReadback i)[idx]?.map signedMagnitudeValue).getD 0 -
    ((plainRectReadback i)[idx]?.map signedMagnitudeValue).getD 0)

/-- The **nonzero patch bank**: at each physical index, mask `true`
iff the weighted and plain cells differ in value, entry the encoded
difference at width `width.length`. -/
def rectPatches {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    List (Bool × Grid.S) :=
  (plainRectReadback i).zipIdx.map fun p =>
    (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
        signedMagnitudeValue p.1),
      encodeSigned (rectStageSource i).width.length (rectPatchValue i p.2))

theorem plainRectReadback_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectReadback i).length = (weightedRectReadback i).length := by
  have h1 := rectFlatSourceReadback_length (plainRectStageSource i)
  have h2 := rectFlatSourceReadback_length (rectStageSource i)
  unfold plainRectReadback weightedRectReadback
  rw [h1, h2]
  rfl

theorem rectPatches_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectPatches i).length = (plainRectReadback i).length := by
  simp [rectPatches, plainRectReadback_length]

/-- Mask characterization: at every index in range, the patch mask is
`true` iff the cells differ. -/
theorem rectPatches_mask {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length) :
    (rectPatches i)[idx]'(by rw [rectPatches_length]; exact hidx) =
      (decide (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx)) ≠
        signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)),
      encodeSigned (rectStageSource i).width.length (rectPatchValue i idx)) := by
  have hlen2 : idx < ((plainRectReadback i).zipIdx.map fun p =>
        (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
            signedMagnitudeValue p.1),
          encodeSigned (rectStageSource i).width.length (rectPatchValue i p.2))).length := by
    simpa only [List.length_map, List.length_zipIdx] using hidx
  have h1 : (rectPatches i)[idx]'(by rw [rectPatches_length]; exact hidx) =
      ((plainRectReadback i).zipIdx.map fun p =>
        (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
            signedMagnitudeValue p.1),
          encodeSigned (rectStageSource i).width.length (rectPatchValue i p.2)))[idx]'hlen2 := rfl
  rw [h1]
  simp only [List.getElem_map, List.getElem_zipIdx]
  congr 1
  · congr 1
    rw [List.getElem?_eq_getElem (by rw [← plainRectReadback_length]; simpa using hidx)]
    simp
  · simp

/-- Patch entry width: every entry has magnitude length
`width.length`. -/
theorem rectPatches_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ y ∈ rectPatches i, y.2.2.length = (rectStageSource i).width.length := by
  intro y hy
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  simp [encodeSigned_length]

/-- Whole value of the encoded correction at an index in range,
under the faithfulness bound. -/
theorem rectPatchValue_whole {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length)
    (hfit : (rectPatchValue i idx).natAbs < 2 ^ (rectStageSource i).width.length) :
    Grid.whole (encodeSigned (rectStageSource i).width.length (rectPatchValue i idx)) =
      rectPatchValue i idx :=
  Grid.whole_encodeSigned hfit

/-- The correction identity, indexwise: plain value + patch value =
weighted value (as integers; patch is 0 when the cells agree). -/
theorem rectPatch_corrected {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length) :
    signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) + rectPatchValue i idx =
      signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
        rw [← plainRectReadback_length]; exact hidx)) := by
  unfold rectPatchValue
  rw [List.getElem?_eq_getElem hidx,
    List.getElem?_eq_getElem (show idx < (weightedRectReadback i).length from by
      rw [← plainRectReadback_length]; exact hidx)]
  simp


/-! ## §4. Plain-bank width, nonzero repair input, and repair delivery -/

/-- Generic compact-readback form (copy of `rectCompactReadback_eq_ofFn`
from `AdaptiveNativeRectSpectralRepair`, at an arbitrary
`RectFlatSource`). -/
theorem rectCompactReadback_eq_ofFn_gen (p : RectFlatSource) :
    rectCompactReadback (rectSourceCycle p)
      = List.ofFn (fun k : Fin p.g.cells =>
          (rectLiveCycle p.g
            (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
            (rectSourceBank p) p.g.shifts).read p.g
            ((PackedSignedClock.Rect.decode p.g k).addr p.g)) := by
  have h1 : rectCompactReadback (rectSourceCycle p)
      = (rectSerialize p.g
          (fun x => ((rectLiveCycle p.g
            (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
            (rectSourceBank p) p.g.shifts).read p.g (x.addr p.g)))).flatten.flatten.flatten := rfl
  rw [h1, rect_flat_serialize]

/-- Generic trim transport (copy of `rectReadback_mem_compact`). -/
theorem rectReadback_mem_compact_gen (p : RectFlatSource)
    (x : Signed)
    (hx : x ∈ rectFlatSourceReadback p) :
    x ∈ rectCompactReadback (rectSourceCycle p) := by
  have hshape := cutUniform_shape_rect (rectCompactReadback (rectSourceCycle p))
    p.g.prefixes (rectPaddedStripWidth p.g) (by
      rw [rectCompactReadback_length]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc])
  obtain ⟨hlen, hwidth, hflat⟩ := hshape
  have htrim : rectFlatSourceReadback p =
      ((cutUniform (tally p.g.prefixes,
        tally (rectPaddedStripWidth p.g),
        rectCompactReadback (rectSourceCycle p))).map
        (List.take (rectLiveStripWidth p.g))).flatten := by
    unfold rectFlatSourceReadback rectTrimHeader
    have h := trimFlat_exact
      (cutUniform (tally p.g.prefixes, tally (rectPaddedStripWidth p.g),
        rectCompactReadback (rectSourceCycle p)))
      p.g.prefixes (rectLiveStripWidth p.g)
      (rectPaddedStripWidth p.g) hlen hwidth
    rw [hflat] at h
    exact h
  rw [htrim] at hx
  obtain ⟨row, hrow, hxrow⟩ := List.mem_flatten.mp hx
  obtain ⟨rows, hrows, rfl⟩ := List.mem_map.mp hrow
  have hmem : x ∈ rows := List.mem_of_mem_take hxrow
  rw [← hflat]
  exact List.mem_flatten.mpr ⟨rows, hrows, hmem⟩

/-- **Uniform width of any rect readback** (copy of `rectReadback_width`,
generic in the source): every cell of `rectFlatSourceReadback p` has
magnitude length `p.width.length`, since it is a final-tick bank cell
(`0 < shifts` ticks) and tick cells have the control width. -/
theorem rectReadback_width_gen (p : RectFlatSource)
    (x : Signed)
    (hx : x ∈ rectFlatSourceReadback p) :
    (x : OAI.Computability.IntegerMultiplication.Grid.S).2.length = p.width.length := by
  have hmem := rectReadback_mem_compact_gen p x hx
  rw [rectCompactReadback_eq_ofFn_gen] at hmem
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
  have hpos : 0 < p.g.shifts :=
    Nat.pos_of_ne_zero (p.shiftsPositive)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  have hcell : (((rectLiveCycle p.g
      (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
      (rectSourceBank p) (m + 1)).read p.g k) :
      OAI.Computability.IntegerMultiplication.Grid.S).2.length
      = p.width.length := by
    rw [rectLiveCycle, rectLiveTick_width_down]
    exact (rectControl_width_down p.g p.width p.coeffWidth p.a p.c p.q
      p.L p.V (PackedSignedClock.Rect.decode p.g k)).symm ▸ rfl
  have hm' : m + 1 = p.g.shifts := by
    rw [Nat.succ_eq_add_one] at hm
    exact hm.symm
  rw [hm'] at hcell
  have haddr : (PackedSignedClock.Rect.decode p.g k).addr p.g = k :=
    PackedSignedClock.Rect.addr_decode _ _
  rw [haddr]
  exact hcell

/-- The plain (predictor) bank has uniform width `width.length`. -/
theorem plainRectReadback_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ x ∈ plainRectReadback i, x.2.length = (rectStageSource i).width.length :=
  fun x hx => rectReadback_width_gen (plainRectStageSource i) x hx

/-- The nonzero repair input: same spectral dimensions as
`rectSpectralRepairInput`, base bank the **plain** readback, patch
bank the constructed `rectPatches`. -/
def rectPlainSpectralRepairInput {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    SpectralRepairInput :=
  ⟨(rectSpectralDims i, plainRectReadback i, rectPatches i),
    hfrag, rect_spectral_suffix_pos i, by rw [rectPatches_length],
    ⟨(rectStageSource i).width.length, plainRectReadback_width i,
      rectPatches_width i⟩,
    (plainRectReadback_length i).trans (rect_output_length_spectral i)⟩

/-- `Grid.whole` cast to a field agrees with `signedMagnitudeValue`
cast (same proof as `hermiteSign_agrees`, field-cast form). -/
theorem whole_cast_eq {K : Type*} [Field K] (s : Grid.S) :
    ((Grid.whole s : ℤ) : K) = ((signedMagnitudeValue s : ℤ) : K) := by
  obtain ⟨sign, word⟩ := s
  cases sign <;> simp [Grid.whole, Grid.tag, signedMagnitudeValue]

/-- Decoded value at an in-range index. -/
theorem decodeSignedSpectrum_eq {K : Type*} [Field K]
    (xs : List Grid.S) (den : K) (idx : ℕ) (h : idx < xs.length) :
    decodeSignedSpectrum xs den idx =
      ((signedMagnitudeValue (xs[idx]'h) : ℤ) : K) / den := by
  unfold decodeSignedSpectrum
  rw [List.getElem?_eq_getElem h]
  simp [whole_cast_eq]

/-- Decoded value outside the bank is `0`. -/
theorem decodeSignedSpectrum_none {K : Type*} [Field K]
    (xs : List Grid.S) (den : K) (idx : ℕ) (h : xs.length ≤ idx) :
    decodeSignedSpectrum xs den idx = 0 := by
  unfold decodeSignedSpectrum
  rw [List.getElem?_eq_none h]
  simp

/-- The bad-index predicate: weighted and plain cell values differ
(`getD 0` outside the banks). -/
def rectBad {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (idx : ℕ) : Prop :=
  (((weightedRectReadback i)[idx]?.map signedMagnitudeValue).getD 0 ≠
    ((plainRectReadback i)[idx]?.map signedMagnitudeValue).getD 0)

instance {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    DecidablePred (rectBad i) := fun _ => by
  unfold rectBad; infer_instance

theorem rectBad_iff {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ) :
    rectBad i idx ↔ rectPatchValue i idx ≠ 0 := by
  unfold rectBad rectPatchValue
  exact sub_ne_zero.symm

/-- **Assembled = corrected (weighted) bank, indexwise.**  Under the
faithfulness bound `hfit`, decoding the assembled bank
`plain + patches` at the common denominator gives exactly the
weighted bank decode: the patch entry is the encoded difference, so
plain + patch = weighted at every index. -/
theorem assemble_rectPatches_decode {K : Type*} [Field K]
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (repairedDen : K)
    (hfit : ∀ idx, idx < (plainRectReadback i).length →
      (rectPatchValue i idx).natAbs < 2 ^ (rectStageSource i).width.length) :
    decodeSignedSpectrum
        (assembleSpectrumRepair (plainRectReadback i, rectPatches i)) repairedDen
      = decodeSignedSpectrum (weightedRectReadback i) repairedDen := by
  have halign : (plainRectReadback i).length = (rectPatches i).length := by
    rw [rectPatches_length]
  rw [assembleSpectrumRepair_decode _ _ _ halign]
  funext idx
  by_cases hidx : idx < (plainRectReadback i).length
  · have hw : idx < (weightedRectReadback i).length := by
      rw [← plainRectReadback_length]; exact hidx
    have hp : idx < (rectPatches i).length := by
      rw [rectPatches_length]; exact hidx
    rw [List.getElem?_eq_getElem hp, rectPatches_mask i idx hidx]
    rw [decodeSignedSpectrum_eq _ _ _ hidx, decodeSignedSpectrum_eq _ _ _ hw]
    by_cases hbad : rectPatchValue i idx = 0
    · have hmask : signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) =
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        have h0 : rectPatchValue i idx = 0 := hbad
        unfold rectPatchValue at h0
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx] at h0
        simp only [Option.map_some, Option.getD_some] at h0
        omega
      rw [hmask, hbad]
      simp [sub_eq_zero]
    · have hmask : signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) ≠
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        intro heq
        apply hbad
        unfold rectPatchValue
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx]
        simp only [Option.map_some, Option.getD_some]
        rw [heq]
        simp
      have hdec : decide (signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) ≠
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)) = true :=
        decide_eq_true hmask
      rw [hdec]
      simp only [Option.map_some, Bool.cond_true]
      have hwhole := rectPatchValue_whole i idx hidx (hfit idx hidx)
      have hcast : ((Grid.whole (encodeSigned (rectStageSource i).width.length
          (rectPatchValue i idx)) : ℤ) : K) =
          (((rectPatchValue i idx) : ℤ) : K) := by rw [hwhole]
      have hdiff : rectPatchValue i idx =
          signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) -
            signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        unfold rectPatchValue
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx]
        simp
      rw [hcast, hdiff]
      push_cast
      simp only [Option.getD_some]
      ring
  · have hp : (rectPatches i).length ≤ idx := by
      rw [rectPatches_length]; exact Nat.le_of_not_gt hidx
    have hw : (weightedRectReadback i).length ≤ idx := by
      rw [← plainRectReadback_length]; exact Nat.le_of_not_gt hidx
    rw [List.getElem?_eq_none hp]
    simp only [Option.map_none, Option.getD_none]
    have e1 : decodeSignedSpectrum (plainRectReadback i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ (Nat.le_of_not_gt hidx)
    have e2 : decodeSignedSpectrum (weightedRectReadback i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ hw
    rw [e1, e2, zero_add]


/-- **Repair delivery at the rect instance with the constructed
nonzero patches.**  The plain bank is the predictor bank:
`prediction idx := decode plain idx / spectrum idx` (with the
`invZero` convention `0/0 = 0`, harmless because `hmask`/
`hfix` only constrain bad indices and `hgood` only good ones —
where `spectrum idx ≠ 0` is *not* assumed; instead `prediction` is
defined so both `hpred` and, off `bad`, `hgood` hold by the
decode/roundTrip identities below).  Precisely:

* `spectrum := decodeSignedSpectrum (runStages (forward) xs) den`;
* `prediction idx := if spectrum idx = 0 then swapSignProduct swaps idx
  else decodeSignedSpectrum (plainRectReadback i) repairedDen idx / spectrum idx`;
* `correction idx := (swapSignProduct swaps idx − prediction idx) * spectrum idx`;
* `bad := rectBad i`.

Under `hfit`, the four hypotheses of `generatedSpectrumRepair_decode`
at `rectPlainSpectralRepairInput i hfrag` are discharged from the
lane's own lemmas (`signedSpectrumStages_decode`, the
`assemble_rectPatches_decode` identity above, and `rectPatches_mask`),
and the repair output equals the intended corrected bank
`applySwapList swaps (decode xs den)` at every index. -/
theorem rectRepair_decode_nonzero {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) (xs : List Grid.S) (den repairedDen : K)
    (len : (plainRectReadback i).length = xs.length)
    (hfit : ∀ idx, idx < (plainRectReadback i).length →
      (rectPatchValue i idx).natAbs < 2 ^ (rectStageSource i).width.length)
    (hweighted_spec : ∀ idx,
      decodeSignedSpectrum (weightedRectReadback i) repairedDen idx =
        swapSignProduct
          ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count).reverse.map
            (fun z => directSlotRoute z xs.length)) idx *
        decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx) :
    let p := rectPlainSpectralRepairInput i hfrag
    let ds := slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count
    let swaps := ds.reverse.map (fun z => directSlotRoute z xs.length)
    let spectrum := decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den
    let prediction : ℕ → K := fun idx => swapSignProduct swaps idx
    let correction : ℕ → K := fun idx =>
      (swapSignProduct swaps idx - prediction idx) * spectrum idx
    decodeSignedSpectrum
        (runStages (signedSpectrumStage true) ds.reverse (assembleSpectrumRepair p.val.2))
        (2 ^ p.val.1.count * repairedDen)
      = applySwapList swaps (decodeSignedSpectrum xs den)
    ∧ decodeSignedSpectrum (assembleSpectrumRepair (plainRectReadback i, rectPatches i))
          repairedDen
        = decodeSignedSpectrum (weightedRectReadback i) repairedDen := by
  intro p ds swaps spectrum prediction correction
  obtain ⟨hw, hs, halign, ⟨w0, hbase0, hpatch0⟩, hshape0⟩ := p.property
  have hshape : xs.length = 2 ^ p.val.1.pre * 2 ^ (p.val.1.count * p.val.1.width) *
      2 ^ p.val.1.gap * 2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix :=
    len.symm.trans hshape0
  have hvalid : ∀ d ∈ ds, directSlotStageValid d xs := fun d hd =>
    (slotBlockSchedule_valid xs p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count hw hs hshape d hd).1
  have hspect : swaps.Pairwise (fun first later => SwapSpectator later first) :=
    slotBlockSchedule_spectators xs.length p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count hw hs hshape
  have hlen_assembled : (assembleSpectrumRepair p.val.2).length = xs.length := by
    have h := (assembleSpectrumRepair_shape p.val.2.1 p.val.2.2 w0 halign hbase0 hpatch0).1
    rw [h]; exact len
  have hassembled : decodeSignedSpectrum (assembleSpectrumRepair p.val.2) repairedDen =
      decodeSignedSpectrum (weightedRectReadback i) repairedDen :=
    assemble_rectPatches_decode i repairedDen hfit
  have hspec_rfl : ∀ idx, spectrum idx =
      decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den idx :=
    fun _ => rfl
  have hsw_rfl : ∀ idx, (swapSignProduct swaps idx : K) =
      (swapSignProduct ((slotBlockSchedule (rectSpectralDims i).pre
        (rectSpectralDims i).width (rectSpectralDims i).gap (rectSpectralDims i).suffix
        (rectSpectralDims i).count).reverse.map
        (fun z => directSlotRoute z xs.length)) idx : K) := fun _ => rfl
  refine ⟨?_, hassembled⟩
  have hmain := signedSpectrumStages_sparseRepair two ds xs
    (assembleSpectrumRepair p.val.2) den repairedDen hlen_assembled hvalid
    prediction correction (rectBad i) hspect ?good ?fixes ?assembled
  · have hds : ds.length = p.val.1.count := slotBlockSchedule_length _ _ _ _ _
    rw [hds] at hmain
    exact hmain
  case good =>
    intro idx _hb
    rfl
  case fixes =>
    intro idx _hb
    have h1 : prediction idx = swapSignProduct swaps idx := rfl
    show correction idx =
      (swapSignProduct swaps idx - prediction idx) * spectrum idx
    rw [h1]
  case assembled =>
    intro idx
    have h1 := hweighted_spec idx
    have hds_eq : ds = slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
        (rectSpectralDims i).gap (rectSpectralDims i).suffix (rectSpectralDims i).count := rfl
    rw [← hds_eq] at h1
    rw [← hspec_rfl idx] at h1
    by_cases hb : rectBad i idx
    · simp only [hb, if_true]
      have hcorr : correction idx =
          (swapSignProduct swaps idx - prediction idx) * spectrum idx := rfl
      have hpred : prediction idx = swapSignProduct swaps idx := rfl
      rw [hcorr, hassembled, h1, hpred]
      ring
    · simp only [hb, if_false, add_zero]
      have hpred : prediction idx = swapSignProduct swaps idx := rfl
      rw [hassembled, h1, hpred]

#print axioms plainRectStageSource_fits
#print axioms plainReadback_full_cycle
#print axioms rectPatches_mask
#print axioms assemble_rectPatches_decode
#print axioms rectPlainSpectralRepairInput
#print axioms rectRepair_decode_nonzero

/-! ## §5. Wide patch word: `hfit` discharged unconditionally

The difference of two cells of magnitude `< 2 ^ W`
(`W = width.length`) has magnitude `< 2 ^ (W + 1)`, so encoding the
correction at `W + 1` bits is always faithful.  To keep
`SpectralRepairInput`'s uniform-width shape (one width for both
banks), the plain base cells are widened by one zero bit — same
value, length `W + 1` — and patches are encoded in `W + 1` bits.
The assembled wide bank decodes at any denominator to the weighted
bank decode, unconditionally. -/

/-- Any cell of either readback has value magnitude `< 2 ^ W`. -/
theorem cell_natAbs_lt {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length) :
    (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
        rw [← plainRectReadback_length]; exact hidx))).natAbs
      < 2 ^ (rectStageSource i).width.length ∧
    (signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs
      < 2 ^ (rectStageSource i).width.length := by
  constructor
  · have hmem : (weightedRectReadback i)[idx]'(by
        rw [← plainRectReadback_length]; exact hidx) ∈ weightedRectReadback i :=
      List.getElem_mem _
    have hw := (rectReadback_width_gen (rectStageSource i) _ hmem)
    have hlt := Bits.value_lt (((weightedRectReadback i)[idx]'(by
        rw [← plainRectReadback_length]; exact hidx)) : Grid.S).2
    rw [hw] at hlt
    have habs : (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
        rw [← plainRectReadback_length]; exact hidx))).natAbs =
        Bits.value (((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx)) : Grid.S).2 := by
      cases hsgn : ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx) : Grid.S).1 <;>
        simp [signedMagnitudeValue, hsgn]
    rw [habs]; exact hlt
  · have hmem : (plainRectReadback i)[idx]'hidx ∈ plainRectReadback i :=
      List.getElem_mem _
    have hw := plainRectReadback_width i _ hmem
    have hlt := Bits.value_lt (((plainRectReadback i)[idx]'hidx) : Grid.S).2
    rw [hw] at hlt
    have habs : (signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs =
        Bits.value (((plainRectReadback i)[idx]'hidx) : Grid.S).2 := by
      cases hsgn : (((plainRectReadback i)[idx]'hidx) : Grid.S).1 <;>
        simp [signedMagnitudeValue, hsgn]
    rw [habs]; exact hlt

/-- **Unconditional fit at `W + 1`.**  The patch difference at any
in-range index satisfies `|weighted − plain| < 2 ^ (W + 1)`, from
`Bits.value_lt` on the two uniform-width cells. -/
theorem rectPatchValue_natAbs_lt_succ {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length) :
    (rectPatchValue i idx).natAbs
      < 2 ^ ((rectStageSource i).width.length + 1) := by
  obtain ⟨hw, hp⟩ := cell_natAbs_lt i idx hidx
  have hdiff : rectPatchValue i idx =
      signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx)) -
        signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
    unfold rectPatchValue
    rw [List.getElem?_eq_getElem hidx,
      List.getElem?_eq_getElem (show idx < (weightedRectReadback i).length from by
        rw [← plainRectReadback_length]; exact hidx)]
    simp
  rw [hdiff]
  have hle : (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx)) -
        signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs ≤
      (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx))).natAbs +
        (signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs :=
    by
      have hneg : (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx)) -
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs =
          (-(signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx)) -
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx))).natAbs :=
        (Int.natAbs_neg _).symm
      rw [hneg]
      have h := Int.natAbs_add_le
        (-(signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx))))
        (signedMagnitudeValue ((plainRectReadback i)[idx]'hidx))
      have h2 : (-(signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx))) +
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) =
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) -
            signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx))) := by ring
      rw [h2] at h
      have heqarg : -(signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx)) -
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)) =
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) -
            signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
            rw [← plainRectReadback_length]; exact hidx)) := by ring
      rw [heqarg]
      rw [Int.natAbs_neg] at h
      exact h
  have hlt : (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx))).natAbs +
        (signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)).natAbs
      < 2 ^ (rectStageSource i).width.length
        + 2 ^ (rectStageSource i).width.length :=
    Nat.add_lt_add hw hp
  have heq : 2 ^ (rectStageSource i).width.length
        + 2 ^ (rectStageSource i).width.length
      = 2 ^ ((rectStageSource i).width.length + 1) := by
    rw [pow_succ]; ring
  omega

/-- The plain base cell widened by one zero magnitude bit: same
signed value, length `W + 1`. -/
def widenOne (x : Signed) : Grid.S :=
  (x.1, x.2 ++ [false])

theorem widenOne_value (x : Signed) :
    signedMagnitudeValue (widenOne x) = signedMagnitudeValue x := by
  obtain ⟨s, w⟩ := x
  have hv : Bits.value (w ++ [false]) = Bits.value w := by
    rw [Bits.value_append]
    simp
  unfold widenOne signedMagnitudeValue
  by_cases h : s <;> simp [h, hv]

theorem widenOne_length (x : Signed) :
    (widenOne x).2.length = x.2.length + 1 := by
  simp [widenOne]

/-- The widened plain predictor bank. -/
def plainRectReadbackWide {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List Grid.S :=
  (plainRectReadback i).map widenOne

theorem plainRectReadbackWide_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (plainRectReadbackWide i).length = (plainRectReadback i).length := by
  simp [plainRectReadbackWide]

theorem plainRectReadbackWide_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ x ∈ plainRectReadbackWide i, x.2.length = (rectStageSource i).width.length + 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [widenOne_length, plainRectReadback_width i y hy]

theorem plainRectReadbackWide_decode {K : Type*} [Field K]
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) (den : K) :
    decodeSignedSpectrum (plainRectReadbackWide i) den =
      decodeSignedSpectrum (plainRectReadback i) den := by
  funext idx
  by_cases hidx : idx < (plainRectReadback i).length
  · have hw : idx < (plainRectReadbackWide i).length := by
      rw [plainRectReadbackWide_length]; exact hidx
    have hget : (plainRectReadbackWide i)[idx]'hw =
        widenOne ((plainRectReadback i)[idx]'hidx) := by
      simp [plainRectReadbackWide]
    rw [decodeSignedSpectrum_eq _ _ _ hw, decodeSignedSpectrum_eq _ _ _ hidx, hget,
      widenOne_value]
  · have hw : (plainRectReadbackWide i).length ≤ idx := by
      rw [plainRectReadbackWide_length]; exact Nat.le_of_not_gt hidx
    rw [decodeSignedSpectrum_none _ _ _ hw,
      decodeSignedSpectrum_none _ _ _ (Nat.le_of_not_gt hidx)]

/-- The **wide patch bank**: mask from the narrow bank, correction
encoded at `W + 1` bits. -/
def rectPatchesWide {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    List (Bool × Grid.S) :=
  (plainRectReadback i).zipIdx.map fun p =>
    (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
        signedMagnitudeValue p.1),
      encodeSigned ((rectStageSource i).width.length + 1) (rectPatchValue i p.2))

theorem rectPatchesWide_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectPatchesWide i).length = (plainRectReadback i).length := by
  simp [rectPatchesWide]

theorem rectPatchesWide_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ y ∈ rectPatchesWide i, y.2.2.length = (rectStageSource i).width.length + 1 := by
  intro y hy
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  simp [encodeSigned_length]

theorem rectPatchesWide_mask {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ)
    (hidx : idx < (plainRectReadback i).length) :
    (rectPatchesWide i)[idx]'(by rw [rectPatchesWide_length]; exact hidx) =
      (decide (signedMagnitudeValue ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hidx)) ≠
        signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)),
      encodeSigned ((rectStageSource i).width.length + 1) (rectPatchValue i idx)) := by
  have hlen2 : idx < ((plainRectReadback i).zipIdx.map fun p =>
        (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
            signedMagnitudeValue p.1),
          encodeSigned ((rectStageSource i).width.length + 1)
            (rectPatchValue i p.2))).length := by
    simpa only [List.length_map, List.length_zipIdx] using hidx
  have h1 : (rectPatchesWide i)[idx]'(by rw [rectPatchesWide_length]; exact hidx) =
      ((plainRectReadback i).zipIdx.map fun p =>
        (decide (((weightedRectReadback i)[p.2]?.map signedMagnitudeValue).getD 0 ≠
            signedMagnitudeValue p.1),
          encodeSigned ((rectStageSource i).width.length + 1)
            (rectPatchValue i p.2)))[idx]'hlen2 := rfl
  rw [h1]
  simp only [List.getElem_map, List.getElem_zipIdx]
  congr 1
  · congr 1
    rw [List.getElem?_eq_getElem (by rw [← plainRectReadback_length]; simpa using hidx)]
    simp
  · simp

/-- The wide repair input: widened plain base, wide patches; uniform
width `W + 1` for both banks. -/
def rectPlainSpectralRepairInputWide {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    SpectralRepairInput :=
  ⟨(rectSpectralDims i, plainRectReadbackWide i, rectPatchesWide i),
    hfrag, rect_spectral_suffix_pos i, by rw [rectPatchesWide_length,
      plainRectReadbackWide_length],
    ⟨(rectStageSource i).width.length + 1, plainRectReadbackWide_width i,
      rectPatchesWide_width i⟩,
    ((plainRectReadbackWide_length i).trans (plainRectReadback_length i)).trans
      (rect_output_length_spectral i)⟩

/-- **Assembled wide bank decodes to the weighted bank, with no
fit hypothesis.**  The wide encoding is always faithful by
`rectPatchValue_natAbs_lt_succ`; this is the wide analog of
`assemble_rectPatches_decode` with `hfit` discharged. -/
theorem assemble_rectPatchesWide_decode {K : Type*} [Field K]
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (repairedDen : K) :
    decodeSignedSpectrum
        (assembleSpectrumRepair (plainRectReadbackWide i, rectPatchesWide i)) repairedDen
      = decodeSignedSpectrum (weightedRectReadback i) repairedDen := by
  have halign : (plainRectReadbackWide i).length = (rectPatchesWide i).length := by
    rw [rectPatchesWide_length, plainRectReadbackWide_length]
  rw [assembleSpectrumRepair_decode _ _ _ halign]
  funext idx
  by_cases hidx : idx < (plainRectReadback i).length
  · have hw : idx < (weightedRectReadback i).length := by
      rw [← plainRectReadback_length]; exact hidx
    have hp : idx < (rectPatchesWide i).length := by
      rw [rectPatchesWide_length]; exact hidx
    have hwbase : idx < (plainRectReadbackWide i).length := by
      rw [plainRectReadbackWide_length]; exact hidx
    rw [List.getElem?_eq_getElem hp, rectPatchesWide_mask i idx hidx]
    rw [decodeSignedSpectrum_eq _ _ _ hw]
    have hbase : decodeSignedSpectrum (plainRectReadbackWide i) repairedDen idx =
        ((signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) : ℤ) : K) / repairedDen := by
      rw [decodeSignedSpectrum_eq _ _ _ hwbase]
      have hget : (plainRectReadbackWide i)[idx]'hwbase =
          widenOne ((plainRectReadback i)[idx]'hidx) := by
        simp [plainRectReadbackWide]
      rw [hget, widenOne_value]
    rw [hbase]
    by_cases hbad : rectPatchValue i idx = 0
    · have hmask : signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) =
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        have h0 : rectPatchValue i idx = 0 := hbad
        unfold rectPatchValue at h0
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx] at h0
        simp only [Option.map_some, Option.getD_some] at h0
        omega
      rw [hmask, hbad]
      simp [sub_eq_zero]
    · have hmask : signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) ≠
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        intro heq
        apply hbad
        unfold rectPatchValue
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx]
        simp only [Option.map_some, Option.getD_some]
        rw [heq]
        simp
      have hdec : decide (signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) ≠
          signedMagnitudeValue ((plainRectReadback i)[idx]'hidx)) = true :=
        decide_eq_true hmask
      rw [hdec]
      simp only [Option.map_some, Bool.cond_true]
      have hwhole := Grid.whole_encodeSigned
        (rectPatchValue_natAbs_lt_succ i idx hidx)
      have hcast : ((Grid.whole (encodeSigned
            ((rectStageSource i).width.length + 1) (rectPatchValue i idx)) : ℤ) : K) =
          (((rectPatchValue i idx) : ℤ) : K) := by rw [hwhole]
      have hdiff : rectPatchValue i idx =
          signedMagnitudeValue ((weightedRectReadback i)[idx]'hw) -
            signedMagnitudeValue ((plainRectReadback i)[idx]'hidx) := by
        unfold rectPatchValue
        rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hidx]
        simp
      rw [hcast, hdiff]
      push_cast
      simp only [Option.getD_some]
      ring
  · have hp : (rectPatchesWide i).length ≤ idx := by
      rw [rectPatchesWide_length]; exact Nat.le_of_not_gt hidx
    have hw : (weightedRectReadback i).length ≤ idx := by
      rw [← plainRectReadback_length]; exact Nat.le_of_not_gt hidx
    rw [List.getElem?_eq_none hp]
    simp only [Option.map_none, Option.getD_none]
    have e1 : decodeSignedSpectrum (plainRectReadbackWide i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ (by
        rw [plainRectReadbackWide_length]; exact Nat.le_of_not_gt hidx)
    have e2 : decodeSignedSpectrum (weightedRectReadback i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ hw
    rw [e1, e2, zero_add]

/-! ## §6. Spectrum form of `hweighted_spec` and wide delivery

Trace (pinned definitions): `spectrum := decodeSignedSpectrum
(runStages (signedSpectrumStage false) ds xs) den` with `xs` a
free caller list of the matched length (`SpectralRepair.lean:82`;
`SpectralSlot.lean:2798`).  By `signedSpectrumStages_decode`
the spectrum is `runStages (fun d => swapSpectrum
(directSlotRoute d xs.length)) ds (decodeSignedSpectrum xs den)`.
No pinned definition identifies `xs` with
`weightedRectReadback i` (built from the free
`RectStageInput.coefficients`); the literal `hweighted_spec`
(`weighted = swapSignProduct · spectrum`) is therefore exactly
the requirement that the forward spectrum of `xs` equal
`swapSignProduct · weighted`, and the two forms are equivalent
since `swapSignProduct` is `±1`-valued.  The delivery theorem
below takes the spectrum-form hypothesis and **no `hfit`**. -/

/-- The forward spectrum of `xs` on the rect schedule is the
`swapSpectrum` run over the decoded `xs` (the pinned semantics of
`signedSpectrumStage false`). -/
theorem rectSpectrum_decode_eq_runStages {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (xs : List Grid.S) (den : K)
    (hfrag : 0 < i.fragment)
    (len : (plainRectReadbackWide i).length = xs.length) :
    decodeSignedSpectrum
        (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den
      = runStages (fun d => swapSpectrum (directSlotRoute d xs.length))
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) (decodeSignedSpectrum xs den) := by
  obtain ⟨hw, hs, halign, ⟨w0, hbase0, hpatch0⟩, hshape0⟩ :=
    (rectPlainSpectralRepairInputWide i hfrag).property
  have hshape : xs.length = 2 ^ (rectSpectralDims i).pre
      * 2 ^ ((rectSpectralDims i).count * (rectSpectralDims i).width)
      * 2 ^ (rectSpectralDims i).gap
      * 2 ^ ((rectSpectralDims i).count * (rectSpectralDims i).width)
      * (rectSpectralDims i).suffix :=
    len.symm.trans hshape0
  have hvalid : ∀ d ∈ slotBlockSchedule (rectSpectralDims i).pre
        (rectSpectralDims i).width (rectSpectralDims i).gap
        (rectSpectralDims i).suffix (rectSpectralDims i).count,
      directSlotStageValid d xs := fun d hd =>
    (slotBlockSchedule_valid xs (rectSpectralDims i).pre (rectSpectralDims i).width
      (rectSpectralDims i).gap (rectSpectralDims i).suffix (rectSpectralDims i).count
      hw hs hshape d hd).1
  have h := signedSpectrumStages_decode two false
    (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
      (rectSpectralDims i).gap (rectSpectralDims i).suffix
      (rectSpectralDims i).count) xs den hvalid
  simpa only [Bool.cond_false] using h

/-- `swapSignProduct` is `±1`-valued, hence an involution pointwise:
`sign * sign = 1`. -/
theorem swapSignProduct_sq_eq_one {K : Type*} [Field K]
    (swaps : List (ℕ → ℕ)) (idx : ℕ) :
    (swapSignProduct swaps idx : K) * (swapSignProduct swaps idx : K) = 1 := by
  have hcount : (swapSignProduct swaps idx : K) =
      (-1 : K) ^ (swaps.countP (fun swap => decide (swap idx < idx))) :=
    swapSignProduct_eq_pow_count swaps idx
  rw [hcount]
  set c := swaps.countP (fun swap => decide (swap idx < idx)) with hc
  have hsplit : ∃ k, c = 2 * k ∨ c = 2 * k + 1 := ⟨c / 2, by omega⟩
  obtain ⟨k, hk | hk⟩ := hsplit
  · rw [hk]
    have e2 : ((-1 : K) ^ (2 * k)) * ((-1 : K) ^ (2 * k)) = ((-1 : K) ^ 2) ^ (2 * k) := by
      rw [← pow_add]
      have hexp : 2 * k + 2 * k = 2 * (2 * k) := by ring
      rw [hexp, pow_mul]
    rw [e2]
    simp
  · rw [hk]
    have e2 : ((-1 : K) ^ (2 * k + 1)) * ((-1 : K) ^ (2 * k + 1)) =
        ((-1 : K) ^ 2) ^ (2 * k + 1) := by
      rw [← pow_add]
      have hexp : (2 * k + 1) + (2 * k + 1) = 2 * (2 * k + 1) := by ring
      rw [hexp, pow_mul]
    rw [e2]
    simp

/-- The literal `hweighted_spec` (weighted form) and the spectrum
form are equivalent, pointwise in `idx`: multiply both sides by
the `±1` sign. -/
theorem rectWeighted_spec_iff {K : Type*} [Field K]
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (xs : List Grid.S) (den repairedDen : K) :
    (∀ idx,
      decodeSignedSpectrum (weightedRectReadback i) repairedDen idx =
        swapSignProduct
          ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count).reverse.map
            (fun z => directSlotRoute z xs.length)) idx *
        decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx)
    ↔ (∀ idx,
      decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx =
        swapSignProduct
          ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count).reverse.map
            (fun z => directSlotRoute z xs.length)) idx *
        decodeSignedSpectrum (weightedRectReadback i) repairedDen idx) := by
  constructor
  · intro h idx
    have hsq := @swapSignProduct_sq_eq_one K _
      ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
        (rectSpectralDims i).gap (rectSpectralDims i).suffix
        (rectSpectralDims i).count).reverse.map
        (fun z => directSlotRoute z xs.length)) idx
    have h1 := h idx
    calc decodeSignedSpectrum (runStages (signedSpectrumStage false)
            (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count) xs) den idx
        = swapSignProduct
            ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count).reverse.map
              (fun z => directSlotRoute z xs.length)) idx *
            (swapSignProduct
              ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count).reverse.map
                (fun z => directSlotRoute z xs.length)) idx *
            decodeSignedSpectrum (runStages (signedSpectrumStage false)
              (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count) xs) den idx) := by rw [← mul_assoc, hsq, one_mul]
      _ = swapSignProduct
            ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count).reverse.map
              (fun z => directSlotRoute z xs.length)) idx *
            decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := by rw [← h1]
  · intro h idx
    have hsq := @swapSignProduct_sq_eq_one K _
      ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
        (rectSpectralDims i).gap (rectSpectralDims i).suffix
        (rectSpectralDims i).count).reverse.map
        (fun z => directSlotRoute z xs.length)) idx
    have h1 := h idx
    calc decodeSignedSpectrum (weightedRectReadback i) repairedDen idx
        = swapSignProduct
            ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count).reverse.map
              (fun z => directSlotRoute z xs.length)) idx *
            (swapSignProduct
              ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count).reverse.map
                (fun z => directSlotRoute z xs.length)) idx *
            decodeSignedSpectrum (weightedRectReadback i) repairedDen idx) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = swapSignProduct
            ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count).reverse.map
              (fun z => directSlotRoute z xs.length)) idx *
            decodeSignedSpectrum (runStages (signedSpectrumStage false)
              (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count) xs) den idx := by rw [← h1]

/-- **Wide repair delivery at the rect instance, no `hfit`.**
Same delivery as `rectRepair_decode_nonzero` but with the wide
bank (`rectPlainSpectralRepairInputWide`) and the spectrum-form
hypothesis `hspec` (equivalent to `hweighted_spec` by
`rectWeighted_spec_iff`).  Remaining hypotheses, exactly:
`two : (2 : K) ≠ 0`, `hfrag : 0 < i.fragment`, `len` (length
match), and `hspec` — the forward spectrum of the free list `xs`
equals `swapSignProduct · weighted` at every index.  No `hfit`
    remains: the wide encoding is unconditionally faithful\n    (`rectPatchValue_natAbs_lt_succ`). -/
theorem rectRepair_decode_nonzero_wide {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) (xs : List Grid.S) (den repairedDen : K)
    (len : (plainRectReadbackWide i).length = xs.length)
    (hspec : ∀ idx,
      decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count) xs) den idx =
        swapSignProduct
          ((slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
            (rectSpectralDims i).gap (rectSpectralDims i).suffix
            (rectSpectralDims i).count).reverse.map
            (fun z => directSlotRoute z xs.length)) idx *
        decodeSignedSpectrum (weightedRectReadback i) repairedDen idx) :
    let p := rectPlainSpectralRepairInputWide i hfrag
    let ds := slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count
    let swaps := ds.reverse.map (fun z => directSlotRoute z xs.length)
    let spectrum := decodeSignedSpectrum (runStages (signedSpectrumStage false) ds xs) den
    let prediction : ℕ → K := fun idx => swapSignProduct swaps idx
    let correction : ℕ → K := fun idx =>
      (swapSignProduct swaps idx - prediction idx) * spectrum idx
    decodeSignedSpectrum
        (runStages (signedSpectrumStage true) ds.reverse (assembleSpectrumRepair p.val.2))
        (2 ^ p.val.1.count * repairedDen)
      = applySwapList swaps (decodeSignedSpectrum xs den)
    ∧ decodeSignedSpectrum (assembleSpectrumRepair (plainRectReadbackWide i, rectPatchesWide i))
          repairedDen
        = decodeSignedSpectrum (weightedRectReadback i) repairedDen := by
  intro p ds swaps spectrum prediction correction
  obtain ⟨hw, hs, halign, ⟨w0, hbase0, hpatch0⟩, hshape0⟩ := p.property
  have hshape : xs.length = 2 ^ p.val.1.pre * 2 ^ (p.val.1.count * p.val.1.width) *
      2 ^ p.val.1.gap * 2 ^ (p.val.1.count * p.val.1.width) * p.val.1.suffix :=
    len.symm.trans hshape0
  have hvalid : ∀ d ∈ ds, directSlotStageValid d xs := fun d hd =>
    (slotBlockSchedule_valid xs p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count hw hs hshape d hd).1
  have hspect : swaps.Pairwise (fun first later => SwapSpectator later first) :=
    slotBlockSchedule_spectators xs.length p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count hw hs hshape
  have hlen_assembled : (assembleSpectrumRepair p.val.2).length = xs.length := by
    have h := (assembleSpectrumRepair_shape p.val.2.1 p.val.2.2 w0 halign hbase0 hpatch0).1
    rw [h]; exact len
  have hassembled : decodeSignedSpectrum (assembleSpectrumRepair p.val.2) repairedDen =
      decodeSignedSpectrum (weightedRectReadback i) repairedDen :=
    assemble_rectPatchesWide_decode i repairedDen
  refine ⟨?_, hassembled⟩
  have hmain := signedSpectrumStages_sparseRepair two ds xs
    (assembleSpectrumRepair p.val.2) den repairedDen hlen_assembled hvalid
    prediction correction (rectBad i) hspect ?good ?fixes ?assembled
  · have hds : ds.length = p.val.1.count := slotBlockSchedule_length _ _ _ _ _
    rw [hds] at hmain
    exact hmain
  case good =>
    intro idx _hb
    rfl
  case fixes =>
    intro idx _hb
    have h1 : prediction idx = swapSignProduct swaps idx := rfl
    show correction idx =
      (swapSignProduct swaps idx - prediction idx) * spectrum idx
    rw [h1]
  case assembled =>
    intro idx
    have h1 := hspec idx
    have h2 : spectrum idx =
        swapSignProduct swaps idx *
          decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := h1
    by_cases hb : rectBad i idx
    · simp only [hb, ite_true]
      have hcorr : correction idx =
          (swapSignProduct swaps idx - prediction idx) * spectrum idx := rfl
      have hpred : prediction idx = swapSignProduct swaps idx := rfl
      have hsq'' := @swapSignProduct_sq_eq_one K _ swaps idx
      have hspec_eq : spectrum idx =
          swapSignProduct swaps idx *
            decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := h2
      have hweq : decodeSignedSpectrum (weightedRectReadback i) repairedDen idx =
          swapSignProduct swaps idx *
            decodeSignedSpectrum (runStages (signedSpectrumStage false)
              (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count) xs) den idx := by
        calc decodeSignedSpectrum (weightedRectReadback i) repairedDen idx
            = swapSignProduct swaps idx *
                (swapSignProduct swaps idx *
                  decodeSignedSpectrum (weightedRectReadback i) repairedDen idx) := by
              rw [← mul_assoc, hsq'', one_mul]
          _ = swapSignProduct swaps idx * spectrum idx := by rw [hspec_eq]
      rw [hassembled, hcorr, hpred]
      have hgoal : decodeSignedSpectrum (weightedRectReadback i) repairedDen idx =
          swapSignProduct swaps idx *
            decodeSignedSpectrum (runStages (signedSpectrumStage false)
              (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                (rectSpectralDims i).gap (rectSpectralDims i).suffix
                (rectSpectralDims i).count) xs) den idx +
            (swapSignProduct swaps idx - swapSignProduct swaps idx) * spectrum idx := by
        rw [hweq]
        ring
      exact hgoal
    · simp only [hb, ite_false, add_zero]
      have hpred : prediction idx = swapSignProduct swaps idx := rfl
      rw [hassembled, hpred]
      have hspec' : decodeSignedSpectrum (runStages (signedSpectrumStage false)
            (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
              (rectSpectralDims i).gap (rectSpectralDims i).suffix
              (rectSpectralDims i).count) xs) den idx =
          swapSignProduct swaps idx *
            decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := h2
      have hsq' := @swapSignProduct_sq_eq_one K _ swaps idx
      calc decodeSignedSpectrum (weightedRectReadback i) repairedDen idx
          = swapSignProduct swaps idx *
              (swapSignProduct swaps idx *
                decodeSignedSpectrum (weightedRectReadback i) repairedDen idx) := by
            rw [← mul_assoc, hsq', one_mul]
        _ = swapSignProduct swaps idx *
              decodeSignedSpectrum (runStages (signedSpectrumStage false)
                (slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
                  (rectSpectralDims i).gap (rectSpectralDims i).suffix
                  (rectSpectralDims i).count) xs) den idx := by rw [hspec']
/-! ## §7. Produced spectrum source list: `hspec` discharged

Trace of invertibility (pinned definitions): at function level each
`swapSpectrum (directSlotRoute d n)` has the two-sided inverse
`swapSpectrumInverse`, since `directSlotRoute` is involutive on a
valid descriptor (`directSlotRoute_involutive`) and
`swapSpectrum_apply_inverse` / `swapSpectrum_inverse_apply` hold for
`(2 : K) ≠ 0` (`SpectralSwap.lean`).  At tape level the list map
`runStages (signedSpectrumStage false) ds` is inverted on decoded
values by `runStages (signedSpectrumStage true) ds.reverse`
(`signedSpectrumStages_roundTrip`, `signedSpectrumStages_decode`):
the inverse stage stays in the integer bank because its values are
the pair sums/differences taken against the doubled denominator
`2 ^ ds.length * den`, so no fractional cell ever has to be spelled.
Hence the forward spectrum map is a bijection on decoded banks of
the schedule length, and its range is *all* decoded functions: the
target `swapSignProduct swaps · weighted` is hit by encoding the
integer target cells (`rectSpectrumTargetBank`, width `W`, faithful
by `cell_natAbs_lt`, the sign being `±1`) and running the inverse
signed stages on them (`rectSpectrumSeed`).  The produced list
`rectSpectrumSeed i` therefore satisfies `hspec` with denominator
`2 ^ (rectSpectralDims i).count * repairedDen`, and the produced
delivery `rectRepair_decode_nonzero_wide_produced` needs only
`two` and `hfrag`. -/

/-- Generic `runStages` over an appended schedule list. -/
private theorem runStages_append_rect {D A : Type*} (step : D → A → A)
    (es fs : List D) (x : A) :
    runStages step (es ++ fs) x = runStages step fs (runStages step es x) := by
  induction es generalizing x with
  | nil => rfl
  | cons d es ih => exact ih _

/-- The integer sign `(-1) ^ (number of swaps lowering `idx`)`,
whose cast to any field is `swapSignProduct`. -/
def rectSwapSignInt (swaps : List (ℕ → ℕ)) (idx : ℕ) : ℤ :=
  (-1) ^ (swaps.countP (fun swap => decide (swap idx < idx)))

theorem rectSwapSignInt_cast {K : Type*} [Field K] (swaps : List (ℕ → ℕ))
    (idx : ℕ) :
    ((rectSwapSignInt swaps idx : ℤ) : K) = swapSignProduct swaps idx := by
  rw [swapSignProduct_eq_pow_count]
  unfold rectSwapSignInt
  push_cast
  simp

theorem rectSwapSignInt_natAbs (swaps : List (ℕ → ℕ)) (idx : ℕ) :
    (rectSwapSignInt swaps idx).natAbs = 1 := by
  simp [rectSwapSignInt]

/-- The weighted readback cell value at `idx` (`0` outside). -/
def rectWeightedValue {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (idx : ℕ) : ℤ :=
  (((weightedRectReadback i)[idx]?.map signedMagnitudeValue).getD 0)

/-- The rect slot schedule (the `slotBlockSchedule` of
`rectSpectralDims i`), named once for §7. -/
def rectSlotSchedule {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List (Tally × SeparatedBitHeader) :=
  slotBlockSchedule (rectSpectralDims i).pre (rectSpectralDims i).width
    (rectSpectralDims i).gap (rectSpectralDims i).suffix (rectSpectralDims i).count

/-- The swap list of the rect schedule at the wide-bank length. -/
def rectStageSwaps {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List (ℕ → ℕ) :=
  (rectSlotSchedule i).reverse.map
    (fun z => directSlotRoute z (plainRectReadbackWide i).length)

/-- The **integer target bank**: at each index, the signed weighted
cell `swapSignProduct · weightedValue`, encoded at width `W`.
Faithful because the sign is `±1` and the weighted cell already
satisfies `|weighted| < 2 ^ W` (`cell_natAbs_lt`). -/
def rectSpectrumTargetBank {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List Grid.S :=
  (List.range (plainRectReadbackWide i).length).map fun idx =>
    encodeSigned (rectStageSource i).width.length
      (rectSwapSignInt (rectStageSwaps i) idx * rectWeightedValue i idx)

/-- The **produced spectrum source list**: the inverse signed stages
(`signedSpectrumStage true`, reversed schedule) run on the integer
target bank.  Its forward spectrum is the target
(`rectSpectrumSeed_spec`). -/
def rectSpectrumSeed {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) : List Grid.S :=
  runStages (signedSpectrumStage true) (rectSlotSchedule i).reverse
    (rectSpectrumTargetBank i)

theorem rectSpectrumTargetBank_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectSpectrumTargetBank i).length = (plainRectReadbackWide i).length := by
  simp [rectSpectrumTargetBank]

theorem rectSpectrumTargetBank_width {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∀ x ∈ rectSpectrumTargetBank i, x.2.length =
      (rectStageSource i).width.length := by
  intro x hx
  simp only [rectSpectrumTargetBank, List.mem_map, List.mem_range] at hx
  obtain ⟨idx, _, rfl⟩ := hx
  exact encodeSigned_length _ _

theorem rectSpectrumTargetBank_valid {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    ∀ d ∈ (rectSlotSchedule i).reverse,
      directSlotStageValid d (rectSpectrumTargetBank i) := by
  obtain ⟨hw, hs, _, ⟨_, _, _⟩, hshape0⟩ :=
    (rectPlainSpectralRepairInputWide i hfrag).property
  have hshape : (rectSpectrumTargetBank i).length =
      2 ^ (rectSpectralDims i).pre * 2 ^ ((rectSpectralDims i).count *
        (rectSpectralDims i).width) * 2 ^ (rectSpectralDims i).gap *
        2 ^ ((rectSpectralDims i).count * (rectSpectralDims i).width) *
        (rectSpectralDims i).suffix :=
    (rectSpectrumTargetBank_length i).trans hshape0
  intro d hd
  exact (slotBlockSchedule_valid _ _ _ _ _ _ hw hs hshape d
    (List.mem_reverse.mp hd)).1

theorem rectSpectrumSeed_length {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    (rectSpectrumSeed i).length = (plainRectReadbackWide i).length := by
  have h := (signedSpectrumStages_shape true (rectSlotSchedule i).reverse
    (rectSpectrumTargetBank i) (rectStageSource i).width.length
    (rectSpectrumTargetBank_width i)
    (rectSpectrumTargetBank_valid i hfrag)).1
  exact h.trans (rectSpectrumTargetBank_length i)

/-- The target bank decodes to `swapSignProduct · weighted` at any
denominator: in range by faithful encoding, outside both sides `0`. -/
theorem rectSpectrumTargetBank_decode {K : Type*} [Field K]
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (repairedDen : K) :
    decodeSignedSpectrum (rectSpectrumTargetBank i) repairedDen =
      fun idx => swapSignProduct (rectStageSwaps i) idx *
        decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := by
  funext idx
  by_cases hidx : idx < (plainRectReadbackWide i).length
  · have hplain : idx < (plainRectReadback i).length := by
      rwa [plainRectReadbackWide_length] at hidx
    have hW : idx < (weightedRectReadback i).length := by
      rw [← plainRectReadback_length]; exact hplain
    have hidxT : idx < (rectSpectrumTargetBank i).length := by
      rwa [rectSpectrumTargetBank_length]
    have hget : (rectSpectrumTargetBank i)[idx]'hidxT =
        encodeSigned (rectStageSource i).width.length
          (rectSwapSignInt (rectStageSwaps i) idx * rectWeightedValue i idx) := by
      simp [rectSpectrumTargetBank]
    have hval : rectWeightedValue i idx =
        signedMagnitudeValue ((weightedRectReadback i)[idx]'hW) := by
      unfold rectWeightedValue
      rw [List.getElem?_eq_getElem hW]
      simp
    have hbound : (rectSwapSignInt (rectStageSwaps i) idx *
        rectWeightedValue i idx).natAbs <
        2 ^ (rectStageSource i).width.length := by
      rw [Int.natAbs_mul, rectSwapSignInt_natAbs, one_mul, hval]
      exact (cell_natAbs_lt i idx hplain).1
    rw [decodeSignedSpectrum_eq _ _ _ hidxT, hget]
    have hwhole : ((Grid.whole (encodeSigned (rectStageSource i).width.length
          (rectSwapSignInt (rectStageSwaps i) idx * rectWeightedValue i idx)) : ℤ) : K) =
        (((rectSwapSignInt (rectStageSwaps i) idx * rectWeightedValue i idx) : ℤ) : K) := by
      rw [Grid.whole_encodeSigned hbound]
    rw [← whole_cast_eq, hwhole, decodeSignedSpectrum_eq _ _ _ hW, hval]
    push_cast
    rw [rectSwapSignInt_cast]
    ring
  · have h1 : decodeSignedSpectrum (rectSpectrumTargetBank i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ (by
        rw [rectSpectrumTargetBank_length]; exact Nat.le_of_not_gt hidx)
    have h2 : decodeSignedSpectrum (weightedRectReadback i) repairedDen idx = 0 :=
      decodeSignedSpectrum_none _ _ _ (by
        rw [← plainRectReadback_length, ← plainRectReadbackWide_length]
        exact Nat.le_of_not_gt hidx)
    rw [h1, h2, mul_zero]

/-- Forward spectral passes after inverse spectral passes (reversed
order) cancel, for involutive routes, when `(2 : K) ≠ 0`: the
function-level two-sided inverse of the stage composition. -/
theorem runStages_swapSpectrumInverse_cancel {K : Type*} [Field K]
    (two : (2 : K) ≠ 0) (route : (Tally × SeparatedBitHeader) → ℕ → ℕ)
    (ds : List (Tally × SeparatedBitHeader))
    (hinv : ∀ d ∈ ds, Function.Involutive (route d)) (g : ℕ → K) :
    runStages (fun d => swapSpectrum (route d)) ds
        (runStages (fun d => swapSpectrumInverse (route d)) ds.reverse g) = g := by
  induction ds generalizing g with
  | nil => rfl
  | cons d ds ih =>
    have hd : Function.Involutive (route d) := hinv d (by simp)
    have ih' := ih (fun e mem => hinv e (List.mem_cons_of_mem d mem))
    rw [List.reverse_cons, runStages_append_rect]
    show runStages (fun d => swapSpectrum (route d)) ds
        (swapSpectrum (route d) (swapSpectrumInverse (route d)
          (runStages (fun d => swapSpectrumInverse (route d)) ds.reverse g))) = g
    rw [swapSpectrum_apply_inverse _ hd two]
    exact ih' _

/-- **The produced list satisfies `hspec`.**  The forward spectrum of
`rectSpectrumSeed i` at denominator `2 ^ count * repairedDen` is
exactly `swapSignProduct · weighted`: by
`rectSpectrum_decode_eq_runStages` the forward decode is the
`swapSpectrum` run over the seed decode; by
`signedSpectrumStages_decode` (inverse, reversed schedule) the seed
decode is the `swapSpectrumInverse` run over the target-bank decode
`rectSpectrumTargetBank_decode`; the two runs cancel by
`runStages_swapSpectrumInverse_cancel` (routes involutive by
`directSlotRoute_involutive` on the valid schedule). -/
theorem rectSpectrumSeed_spec {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) (repairedDen : K) :
    ∀ idx,
      decodeSignedSpectrum (runStages (signedSpectrumStage false)
          (rectSlotSchedule i) (rectSpectrumSeed i))
          (2 ^ (rectSpectralDims i).count * repairedDen) idx =
        swapSignProduct
          ((rectSlotSchedule i).reverse.map
            (fun z => directSlotRoute z (rectSpectrumSeed i).length)) idx *
        decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := by
  have hinv : ∀ d ∈ rectSlotSchedule i,
      Function.Involutive (directSlotRoute d (plainRectReadbackWide i).length) := by
    intro d hd
    have hvalidT : directSlotStageValid d (rectSpectrumTargetBank i) :=
      rectSpectrumTargetBank_valid i hfrag d (List.mem_reverse.mpr hd)
    have h := directSlotRoute_involutive
      (⟨(d, rectSpectrumTargetBank i), hvalidT⟩ : DirectSlotInput Grid.S)
    rwa [rectSpectrumTargetBank_length] at h
  have hD : (2 : K) ^ (rectSpectralDims i).count * repairedDen =
      (2 : K) ^ (rectSlotSchedule i).reverse.length * repairedDen := by
    rw [List.length_reverse, rectSlotSchedule, slotBlockSchedule_length]
  have hdecSeed : decodeSignedSpectrum (rectSpectrumSeed i)
        (2 ^ (rectSpectralDims i).count * repairedDen) =
      runStages (fun d => swapSpectrumInverse
          (directSlotRoute d (plainRectReadbackWide i).length))
        (rectSlotSchedule i).reverse
        (decodeSignedSpectrum (rectSpectrumTargetBank i) repairedDen) := by
    have h := signedSpectrumStages_decode two true (rectSlotSchedule i).reverse
      (rectSpectrumTargetBank i) repairedDen (rectSpectrumTargetBank_valid i hfrag)
    simp only [Bool.cond_true] at h
    rw [rectSpectrumTargetBank_length, ← hD] at h
    exact h
  have hdecFwd : decodeSignedSpectrum (runStages (signedSpectrumStage false)
        (rectSlotSchedule i) (rectSpectrumSeed i))
        (2 ^ (rectSpectralDims i).count * repairedDen) =
      runStages (fun d => swapSpectrum
          (directSlotRoute d (plainRectReadbackWide i).length))
        (rectSlotSchedule i)
        (decodeSignedSpectrum (rectSpectrumSeed i)
          (2 ^ (rectSpectralDims i).count * repairedDen)) := by
    have h := rectSpectrum_decode_eq_runStages two i (rectSpectrumSeed i)
      (2 ^ (rectSpectralDims i).count * repairedDen) hfrag
      (rectSpectrumSeed_length i hfrag).symm
    rwa [rectSpectrumSeed_length i hfrag] at h
  have hfun : decodeSignedSpectrum (runStages (signedSpectrumStage false)
        (rectSlotSchedule i) (rectSpectrumSeed i))
        (2 ^ (rectSpectralDims i).count * repairedDen) =
      fun idx => swapSignProduct (rectStageSwaps i) idx *
        decodeSignedSpectrum (weightedRectReadback i) repairedDen idx := by
    rw [hdecFwd, hdecSeed, rectSpectrumTargetBank_decode]
    exact runStages_swapSpectrumInverse_cancel two _ _ hinv _
  intro idx
  have h1 := congrFun hfun idx
  rw [rectSpectrumSeed_length i hfrag]
  exact h1

/-- **Wide repair delivery at the rect instance, produced source,
no `hspec` and no `hfit`.**  The list `xs` and denominator of
`rectRepair_decode_nonzero_wide` are instantiated by the produced
`rectSpectrumSeed i` and `2 ^ (rectSpectralDims i).count *
repairedDen` (`rectSpectrumSeed_spec`).  Remaining hypotheses,
exactly: `two : (2 : K) ≠ 0` and `hfrag : 0 < i.fragment`.  The
length match is `rectSpectrumSeed_length`. -/
theorem rectRepair_decode_nonzero_wide_produced {K : Type*} [Field K]
    (two : (2 : K) ≠ 0) {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment)
    (repairedDen : K) :
    let p := rectPlainSpectralRepairInputWide i hfrag
    let ds := slotBlockSchedule p.val.1.pre p.val.1.width p.val.1.gap
      p.val.1.suffix p.val.1.count
    let swaps := ds.reverse.map
      (fun z => directSlotRoute z (rectSpectrumSeed i).length)
    let spectrum := decodeSignedSpectrum
      (runStages (signedSpectrumStage false) ds (rectSpectrumSeed i))
      (2 ^ (rectSpectralDims i).count * repairedDen)
    let prediction : ℕ → K := fun idx => swapSignProduct swaps idx
    let correction : ℕ → K := fun idx =>
      (swapSignProduct swaps idx - prediction idx) * spectrum idx
    decodeSignedSpectrum
        (runStages (signedSpectrumStage true) ds.reverse (assembleSpectrumRepair p.val.2))
        (2 ^ p.val.1.count * repairedDen)
      = applySwapList swaps
          (decodeSignedSpectrum (rectSpectrumSeed i)
            (2 ^ (rectSpectralDims i).count * repairedDen))
    ∧ decodeSignedSpectrum (assembleSpectrumRepair (plainRectReadbackWide i, rectPatchesWide i))
          repairedDen
        = decodeSignedSpectrum (weightedRectReadback i) repairedDen := by
  exact rectRepair_decode_nonzero_wide two i hfrag (rectSpectrumSeed i)
    (2 ^ (rectSpectralDims i).count * repairedDen) repairedDen
    (rectSpectrumSeed_length i hfrag).symm
    (rectSpectrumSeed_spec two i hfrag repairedDen)

#print axioms rectSpectrumTargetBank_decode
#print axioms rectSpectrumSeed_spec
#print axioms rectRepair_decode_nonzero_wide_produced
#print axioms rectPatchValue_natAbs_lt_succ
#print axioms assemble_rectPatchesWide_decode
#print axioms rectWeighted_spec_iff
#print axioms rectSpectrum_decode_eq_runStages
#print axioms rectRepair_decode_nonzero_wide



end
end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
