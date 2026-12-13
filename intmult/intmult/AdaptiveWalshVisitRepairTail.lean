/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRationalBank
import AdaptiveWalshScheduledRepairedCore
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! # The scheduled repair tail on a general parent bank

Execute `scheduledRepairTailWith` at a general `p : Parent` on four arbitrary
banks `px p3x pl l₂`, with the actual rounded signed MACs at the exact rational
coefficients `-1, -1, -(2:ℚ)⁻¹, 1`, and charge everything to `volume volume`.

Each step is `parentRationalMac_bounded` (from `AdaptiveWalshVisitRationalBank`)
at one of the four constant `HermiteFraction`s encoding `-1`, `-(2:ℚ)⁻¹`, `1`
(the canonical `exactFraction` encodings, verified below by `rfl`/`norm_num`).
Their `coeffWidth`s are `5, 6, 5`, so each step's clocks are
`≤ 1000000 * volume * 49` (time) and `≤ 1000000 * volume * 7` (space).

The input layout is `send ((p.words p3x, p.words px), (p.words fz, p.words pz))`
with `fz = l₂`, `pz = pl` (the argument order of `scheduledRepairTailWith` is
`(px p3x pl l₂)`; its body computes `d = mac (-1) p3x px`,
`c = mac (-1) l₂ pl`, `r = mac (-(2:ℚ)⁻¹) c d`, then `mac 1 r px`, so `px`
is read twice).  Each fork duplicates the four-bank input, runs both branches
with the other input or result parked, and injects the fixed coefficient.
The raw input costs at most `4 * volume + 3` cells. -/

set_option maxHeartbeats 8000000

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open WalshGeneratedPhysical LevelRecursion

noncomputable section

/-- Input family: a positive-depth parent and the four tail banks, in the
layout of the theorem statement: `p3x, px` first, then `fz = l₂`, `pz = pl`. -/
abbrev TailInput := Σ p : Parent, p.Bank × p.Bank × p.Bank × p.Bank

/-- The four tail banks. -/
private abbrev tailPx (i : TailInput) : i.1.Bank := i.2.2.1
private abbrev tailP3x (i : TailInput) : i.1.Bank := i.2.1
private abbrev tailPl (i : TailInput) : i.1.Bank := i.2.2.2.2
private abbrev tailL2 (i : TailInput) : i.1.Bank := i.2.2.2.1

/-- The exact rounded signed MAC bank at an encoded coefficient `q`:
the accumulator bank plus `q` times the source bank, pointwise. -/
private def tailMac (q : HermiteFraction) (acc src : ∀ i : TailInput, i.1.Bank) :
    ∀ i : TailInput, i.1.Bank :=
  fun i => fun j => walshGrainMulAdd q (acc i j) (src i j)

/-- The three constant coefficients of the tail, as encoded fractions:
the canonical encodings of `-1`, `-(2:ℚ)⁻¹`, `1`. -/
private def fracNegOne : HermiteFraction := ((true, [true, false]), [true, false])
private def fracNegHalf : HermiteFraction := ((true, [true, false]), [false, true, false])
private def fracOne : HermiteFraction := ((false, [true, false]), [true, false])

/-- The canonical encoding of an exact rational (as in
`AdaptiveWalshGeneratedNodeIdentity.exactFraction`, which is `private` there;
redeclared here with the same body). -/
def encFraction (x : ℚ) : HermiteFraction :=
  ((decide (x.num < 0), Bits.phrase (x.num.natAbs + 1) x.num.natAbs),
    Bits.phrase (x.den + 1) x.den)

private theorem enc_neg_one : encFraction (-1 : ℚ) = fracNegOne := rfl
private theorem enc_neg_half : encFraction (-(2 : ℚ)⁻¹) = fracNegHalf := by
  show ((decide ((-(2 : ℚ)⁻¹).num < 0),
    Bits.phrase ((-(2 : ℚ)⁻¹).num.natAbs + 1) (-(2 : ℚ)⁻¹).num.natAbs),
    Bits.phrase ((-(2 : ℚ)⁻¹).den + 1) (-(2 : ℚ)⁻¹).den) = _
  norm_num [Bits.phrase, fracNegHalf]
private theorem enc_one : encFraction (1 : ℚ) = fracOne := rfl

private theorem fracNegOne_width : coeffWidth fracNegOne = 5 := by
  unfold coeffWidth fracNegOne; simp
private theorem fracNegHalf_width : coeffWidth fracNegHalf = 6 := by
  unfold coeffWidth fracNegHalf; simp
private theorem fracOne_width : coeffWidth fracOne = 5 := by
  unfold coeffWidth fracOne; simp

/-- One rounded MAC step at a constant coefficient of width `≤ 6`, on the
`TailInput` family, renormalised to `(volume, volume)` by `BoundedTask.bound`
with the uniform factors `100000000` (time) and `10000000` (space). -/
private theorem macStep (q : HermiteFraction) (hq : coeffWidth q ≤ 6)
    (acc src : ∀ i : TailInput, i.1.Bank) :
    BoundedTask (fun i : TailInput => i.1.volume) (fun i : TailInput => i.1.volume)
      (fun i : TailInput => send (q, i.1.words (acc i), i.1.words (src i)))
      (fun i : TailInput => send (i.1.words (tailMac q acc src i))) := by
  have step : BoundedTask
      (fun i : TailInput => 1000000 * i.1.volume * (coeffWidth q + 1) * (coeffWidth q + 1))
      (fun i : TailInput => 1000000 * i.1.volume * (coeffWidth q + 1))
      (fun i : TailInput => send (q, i.1.words (acc i), i.1.words (src i)))
      (fun i : TailInput => send (i.1.words (tailMac q acc src i))) := by
    have run := parentRationalMac_bounded.on
      (fun i : TailInput => (⟨i.1, q, acc i, src i⟩ : MacInput))
    refine run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_)
    rfl
  refine step.bound 100000000 10000000 ?_ ?_
  · intro i
    have h7 : coeffWidth q + 1 ≤ 7 := by omega
    have h49 : (coeffWidth q + 1) * (coeffWidth q + 1) ≤ 49 := by
      calc (coeffWidth q + 1) * (coeffWidth q + 1) ≤ 7 * 7 := Nat.mul_le_mul h7 h7
        _ ≤ 49 := by norm_num
    have step2 : 1000000 * ((coeffWidth q + 1) * (coeffWidth q + 1)) ≤ 49000000 := by
      have h := Nat.mul_le_mul_left 1000000 h49
      exact h.trans (by norm_num)
    have step1 : 1000000 * i.1.volume * (coeffWidth q + 1) * (coeffWidth q + 1)
        = (1000000 * ((coeffWidth q + 1) * (coeffWidth q + 1))) * i.1.volume := by ring
    have step3 : (1000000 * ((coeffWidth q + 1) * (coeffWidth q + 1))) * i.1.volume
        ≤ 49000000 * i.1.volume :=
      Nat.mul_le_mul_right _ step2
    have hv : i.1.volume ≤ i.1.volume + 1 := by omega
    have step4 : 49000000 * i.1.volume ≤ 49000000 * (i.1.volume + 1) :=
      Nat.mul_le_mul_left _ hv
    have step5 : 49000000 * (i.1.volume + 1) ≤ 100000000 * (i.1.volume + 1) := by
      norm_num
    have hle : (1000000 * ((coeffWidth q + 1) * (coeffWidth q + 1))) * i.1.volume
        ≤ 100000000 * (i.1.volume + 1) :=
      step3.trans (step4.trans step5)
    rw [step1] at *
    omega
  · intro i
    have h7 : coeffWidth q + 1 ≤ 7 := by omega
    have hle : 1000000 * i.1.volume * (coeffWidth q + 1)
        ≤ 1000000 * i.1.volume * 7 :=
      Nat.mul_le_mul le_rfl h7
    have hv : i.1.volume ≤ i.1.volume + 1 := by omega
    have step : 1000000 * i.1.volume * 7 ≤ 1000000 * 7 * (i.1.volume + 1) := by
      calc 1000000 * i.1.volume * 7 = (1000000 * 7) * i.1.volume :=
            Nat.mul_right_comm _ _ _
        _ ≤ (1000000 * 7) * (i.1.volume + 1) := Nat.mul_le_mul_left _ hv
    have step2 : 1000000 * 7 * (i.1.volume + 1) ≤ 10000000 * (i.1.volume + 1) := by
      norm_num
    have hfin : 1000000 * i.1.volume * (coeffWidth q + 1)
        ≤ 10000000 * (i.1.volume + 1) := hle.trans (step.trans step2)
    omega

/-- The intermediate banks of the tail, unfolding `scheduledRepairTailWith`
at the four exact coefficients. -/
private def tailD : ∀ i : TailInput, i.1.Bank :=
  tailMac fracNegOne tailP3x tailPx
private def tailC : ∀ i : TailInput, i.1.Bank :=
  tailMac fracNegOne tailL2 tailPl
private def tailR : ∀ i : TailInput, i.1.Bank :=
  tailMac fracNegHalf tailC tailD
def tailOut : ∀ i : TailInput, i.1.Bank :=
  tailMac fracOne tailR tailPx

/-- Pointwise, `tailMac q acc src` is the rounded MAC at the encoded
coefficient of `q`'s value, when `q = encFraction r`. -/
private theorem tailMac_enc (r : ℚ) (acc src : ∀ i : TailInput, i.1.Bank) :
    tailMac (encFraction r) acc src =
      fun i => fun j => walshGrainMulAdd (encFraction r) (acc i j) (src i j) := rfl

/-- The output bank is exactly `scheduledRepairTailWith` at the actual
rounded signed MACs `(-1, -1, -(2:ℚ)⁻¹, 1)`, applied pointwise, with the
canonical coefficient encoding. -/
theorem tailOut_eq :
    ∀ i : TailInput, tailOut i =
      scheduledRepairTailWith
        (fun (q : ℚ) (a b : i.1.Bank) => fun j =>
          walshGrainMulAdd (encFraction q) (a j) (b j))
        (tailPx i) (tailP3x i) (tailPl i) (tailL2 i) := by
  intro i
  unfold scheduledRepairTailWith tailOut tailR tailC tailD
  rw [← enc_neg_one, ← enc_neg_half, ← enc_one]
  rfl

private abbrev Raw := (List Dusk.Pair × List Dusk.Pair) × (List Dusk.Pair × List Dusk.Pair)
private def raw (i : TailInput) : Raw :=
  ((i.1.words (tailP3x i),i.1.words (tailPx i)), (i.1.words (tailL2 i),i.1.words (tailPl i)))
private def vol (i : TailInput) := i.1.volume
private def Holds (x : ∀ i : TailInput, i.1.Bank) :=
  BoundedTask vol vol (fun i => send (raw i)) (fun i => send (i.1.words (x i)))

private theorem raw_le (i : TailInput) : size (raw i) ≤ 4*vol i + 3 := by
  unfold raw vol
  simp only [size_prod]
  have a := i.1.words_le (tailP3x i)
  have b := i.1.words_le (tailPx i)
  have c := i.1.words_le (tailL2 i)
  have d := i.1.words_le (tailPl i)
  omega

private theorem leaf (f : Raw → List Dusk.Pair) (hf : Easy f)
    (x : ∀ i : TailInput, i.1.Bank) (hx : ∀ i, f (raw i) = i.1.words (x i)) : Holds x := by
  have t := ((BoundedTask.of_time hf).on raw).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i => congrArg send (hx i))
  refine t.bound 4 8 ?_ ?_ <;> intro i <;> have h := raw_le i
  · change size (raw i) + 1 ≤ _; omega
  · change size (raw i) + size (raw i) + 1 ≤ _; omega

private theorem combine (q : HermiteFraction) (hq : coeffWidth q ≤ 6)
    {x y : ∀ i : TailInput, i.1.Bank} (hx : Holds x) (hy : Holds y) : Holds (tailMac q x y) := by
  have dup : Easy (fun z : Raw => (z,z)) := by fun_prop
  have inject : Easy (fun z : List Dusk.Pair × List Dusk.Pair => (q,z)) :=
    (Easy.const q).pair Easy.identity
  have a := (BoundedTask.of_time dup).on raw
  have b := BoundedTask.left hx (fun i => send (raw i))
  have c := BoundedTask.right hy (fun i => send (i.1.words (x i)))
  let pair (i : TailInput) := (i.1.words (x i),i.1.words (y i))
  have d := (BoundedTask.of_time inject).on pair
  have e := macStep q hq x y
  refine ((((a.compose b).compose c).compose d).compose e).bound 20 20 ?_ ?_ <;> intro i
  all_goals
    have h := raw_le i
    have u : size (i.1.words (x i)) ≤ vol i := i.1.words_le _
    have v : size (i.1.words (y i)) ≤ vol i := i.1.words_le _
    have w : size (pair i) ≤ 2*vol i+1 := by simp only [pair,size_prod]; omega
  · change size (raw i) + vol i + (size (i.1.words (x i)) + vol i) + size (pair i) + vol i + 1 ≤ _
    omega
  · change max (max (max (max (size (raw i)+size (raw i)) (vol i+size (raw i)))
        (vol i + size (i.1.words (x i)))) (size (pair i)+size (pair i))) (vol i) + 1 ≤ _
    omega

theorem scheduledRepairTailParent_bounded :
    BoundedTask (fun i : TailInput => i.1.volume) (fun i : TailInput => i.1.volume)
      (fun i : TailInput => send ((i.1.words i.2.1, i.1.words i.2.2.1),
        (i.1.words i.2.2.2.1, i.1.words i.2.2.2.2)))
      (fun i : TailInput => send (i.1.words (tailOut i))) := by
  have a := leaf (fun z => z.1.1) (by fun_prop) tailP3x (fun _ => rfl)
  have b := leaf (fun z => z.1.2) (by fun_prop) tailPx (fun _ => rfl)
  have c := leaf (fun z => z.2.1) (by fun_prop) tailL2 (fun _ => rfl)
  have d := leaf (fun z => z.2.2) (by fun_prop) tailPl (fun _ => rfl)
  have h : coeffWidth fracNegOne ≤ 6 := by rw [fracNegOne_width]; omega
  exact combine fracOne (by rw [fracOne_width]; omega)
    (combine fracNegHalf fracNegHalf_width.le (combine fracNegOne h c d) (combine fracNegOne h a b)) b

#print axioms scheduledRepairTailParent_bounded
#print axioms tailOut_eq
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
