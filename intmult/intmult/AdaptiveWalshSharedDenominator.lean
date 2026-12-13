/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshCenteredFold
import AdaptiveWalshLiveSampleBank
import AdaptiveWalshTapeQuerySign

/-! # The generated common denominator of the centered sparse fold

`AdaptiveWalshCenteredFold` accumulated the centered numerators over a denominator
word that was an **input**.  This file removes that input:

1. it **generates** the shared denominator on tape from the three live tallies —
   the per-degree dyadic scale `d`, the window degree (which *is* the payload tally of
   the packed header, `4 * walshWindowRadius k = walshWindowDegree k`), and the live
   sample precision — by
   `walshSparseSharedDenominator`, a `Poly` cell whose value is
   `2 ^ d * (walshWindowDegree k)! * 2 ^ precision` (`…_value`);
2. it proves the two denominator facts the fold needs, on the **actual** gathered rows:
   * every emitted predictor word has denominator value `(walshWindowDegree k)!`
     (`walshSparseGather_predictor_den`), because the emitted predictor is
     `walshPredictorFromWindow`, i.e. the existing `walshPredictorTape` whose denominator
     is `degree!` (`predictorTapeFund_value`, re-exported here as
     `walshPredictorTape_den`);
   * every positional fixed-point sample has denominator value `2 ^ precision`
     (`walshSparseGather_sample_den`, `walshLiveRowSamples_den`): the live bank is a
     positional bank of `walshLiveSampleFraction den w`, whose denominator *is* `den`;
     rows past the record bank would be the neutral pad, and `hlen` excludes them.
     No padded sample is ever read as a live one here;
3. it **discharges `hrow`** of `walshSparseCenteredCorrection_value_of_terms` on the
   gathered rows, so the centered correction's value is
   `∑_i tag_i ^ l / 2 ^ d * (p_i - z) * x_i` with a *generated* common denominator;
4. it records the **representation** bound of the accumulator (magnitude length, and the
   `2 ^ length` value ceiling via `Grid.zone`), separated from the tape-time account;
5. it states the composed program `walshCenteredFold` (gather, then fold) and its value
   theorem, with the fold half as a single `Poly` cell `walshCenteredFoldCell_poly`.

## What is *not* claimed

* `Poly walshSparseGather` is **not** proved: the fold half is a `Poly` cell and the
  gather half is charged in `AdaptiveWalshSparseCompose.walshSparseGather_bounded`, so the
  composition is `BoundedTask.compose` away, but the missing ingredient is a `Dom size`
  bound on `walshRepairBankScale` (a sub-polynomial estimate in the bank's own length).
* The value theorem is a statement about the *emitted* triples with a **generated**
  denominator; it is the sparse part of `walshPredictorMoment_split`.  The signed base
  `z * ∑_j j^l x_j` is still not produced here, the sum is not combined with it, and
  nothing is rounded, reduced, or fitted into a `Record`.  In particular this is **not**
  `yPx` at the fixed-point conversion ABI.
* The window degree and the sample precision reach the plan as **tallies**: the caller
  supplies `tally (walshWindowDegree k)` and `tally (fractionBits k)`, not the numerals
  and not the words.  Producing those tallies from a single `tally k` is a separate
  arithmetic cell (the same `Carry`-level accounting that builds
  `walshRepairBankHeader`), not done here.

The centering bit is also generated, from the live sign word, by
`walshCenteringBit` (the parity cell that `walshTapeQuerySign` already computes), so the
sign of the centering is not supplied either.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint

open private repairScanPayload walshRepairBankHeader_dom from AdaptiveWalshTapeRepairRows
open private predictorTapeFund predictorTapeFund_value predictorTally_eq predictorTapeInit
  from AdaptiveWalshTapePredictor
open private walshPredictorInputFromSigns predictorWindowHeader
  from AdaptiveWalshTapePredictorSigns
open private querySign from AdaptiveWalshHermite

/-! ## 1. The emitted predictor's denominator is `walshWindowDegree k !` -/

/-- **The predictor tape's denominator is `degree!`.**  The degree is the length of the
unary degree tally; the denominator word is built by `Carry.times0` alone, so its value
does not depend on the sign data. -/
theorem walshPredictorTape_den (p : WalshPredictorTapeInput) :
    Bits.value (walshPredictorTape p).2 = p.1.2.length.factorial := by
  obtain ⟨-, -, hden, -⟩ := predictorTapeFund_value p.1.1 p.1.2.length
  have hden' : Bits.value (predictorTapeFund (p.1.2, predictorTapeInit p.1.1)).2.1.2 =
      p.1.2.length.factorial := by
    rw [predictorTally_eq p.1.2, tally_length]
    exact hden
  simpa only [walshPredictorTape] using hden'

/-- The same for the sign-driven predictor cell. -/
theorem walshPredictorInputFromSigns_degree (start : Grid.S) (d : ℕ) (signs shifts : Word) :
    (walshPredictorInputFromSigns ((start, tally d), (signs, shifts))).1.2 = tally d := rfl

theorem walshPredictorFromSigns_den (start : Grid.S) (d : ℕ) (signs shifts : Word) :
    Bits.value (walshPredictorFromSigns ((start, tally d), (signs, shifts))).2 =
      d.factorial := by
  have h := walshPredictorTape_den (walshPredictorInputFromSigns ((start, tally d), (signs, shifts)))
  rw [walshPredictorInputFromSigns_degree, tally_length] at h
  exact h

/-- The window cell keeps the degree: its denominator is `degree!`. -/
theorem walshPredictorFromWindow_den {k : ℕ} (word shift : Word) :
    Bits.value (walshPredictorFromWindow
        (tally (4 * walshWindowRadius k), (word, shift))).2 =
      (walshWindowDegree k).factorial := by
  rw [walshPredictorFromWindow]
  exact (walshPredictorFromSigns_den _ _ word shift).trans (by rw [walshWindowDegree])

/-- **Every emitted repair predictor has denominator value `(walshWindowDegree k)!`**,
for every shift row — the value does not depend on the row. -/
theorem generatedWalshRepairPredictorAt_denWord (k : ℕ) (word : Word)
    (r : Fin (walshShiftCount k)) :
    Bits.value (generatedWalshRepairPredictorAt (k, word) r).2 =
      (walshWindowDegree k).factorial := by
  unfold generatedWalshRepairPredictorAt
  exact walshPredictorFromWindow_den word (generatedWalshShiftRow ⟨k, r⟩)

/-! ## 2. The generated shared denominator `2 ^ d * degree! * 2 ^ precision` -/

/-- **The `degree!` word, generated from the degree tally alone** by running the very
predictor tape that produces the emitted words, at a fixed dummy input.  Nothing is
supplied: the cell reads the tally. -/
def walshPredictorDenWord (deg : Tally) : Word :=
  (walshPredictorTape (((false, []), deg), false)).2

theorem walshPredictorDenWord_value (deg : Tally) :
    Bits.value (walshPredictorDenWord deg) = deg.length.factorial :=
  walshPredictorTape_den (((false, []), deg), false)

theorem walshPredictorDenWord_poly : Poly walshPredictorDenWord := by
  have h : Poly (fun deg : Tally => walshPredictorTape (((false, []), deg), false)) :=
    (by fun_prop : Poly (fun deg : Tally => (((false, []), deg), false))).compose
      walshPredictorTape_poly
  exact h.sndCompose

/-- The shared denominator word: the dyadic scale `2 ^ d` times the predictor
denominator `degree!` times the live sample denominator `2 ^ precision`, all built by
`Carry.times0` from tallies. -/
def walshSparseSharedDenominator (p : (Tally × Tally) × Tally) : Word :=
  Carry.times0 (fill false p.1.1 ++ [true],
    Carry.times0 (walshPredictorDenWord p.1.2, walshLiveSampleDenominator p.2))

theorem walshSparseSharedDenominator_value (p : (Tally × Tally) × Tally) :
    Bits.value (walshSparseSharedDenominator p) =
      2 ^ p.1.1.length * p.1.2.length.factorial * 2 ^ p.2.length := by
  unfold walshSparseSharedDenominator
  rw [Carry.tm_value, Carry.tm_value, walshDyadicDen_value, walshPredictorDenWord_value,
    walshLiveSampleDenominator_value]
  ring

theorem walshSparseSharedDenominator_valid (p : (Tally × Tally) × Tally) :
    0 < Bits.value (walshSparseSharedDenominator p) := by
  rw [walshSparseSharedDenominator_value]
  positivity

theorem walshSparseSharedDenominator_poly : Poly walshSparseSharedDenominator := by
  have weight : Poly (fun p : (Tally × Tally) × Tally =>
      walshDyadicMomentWeight p.1.1 (p.1.2, ([] : Word))) :=
    (by fun_prop : Poly (fun p : (Tally × Tally) × Tally =>
      (p.1.1, (p.1.2, ([] : Word))))).compose walshDyadicMomentWeight_poly
  have dyadic : Poly (fun p : (Tally × Tally) × Tally =>
      (walshDyadicMomentWeight p.1.1 (p.1.2, ([] : Word))).2) := weight.sndCompose
  have fact : Poly (fun p : (Tally × Tally) × Tally => walshPredictorDenWord p.1.2) :=
    (by fun_prop : Poly (fun p : (Tally × Tally) × Tally => p.1.2)).compose
      walshPredictorDenWord_poly
  have prec : Poly (fun p : (Tally × Tally) × Tally => walshLiveSampleDenominator p.2) :=
    (by fun_prop : Poly (fun p : (Tally × Tally) × Tally => p.2)).compose
      walshLiveSampleDenominator_easy.poly
  have assembled : Poly (fun p : (Tally × Tally) × Tally =>
      ((walshDyadicMomentWeight p.1.1 (p.1.2, ([] : Word))).2,
        Carry.times0 (walshPredictorDenWord p.1.2, walshLiveSampleDenominator p.2))) :=
    dyadic.pair ((fact.pair prec).compose Carry.polyTime)
  have h : Poly (fun p : (Tally × Tally) × Tally =>
      Carry.times0 ((walshDyadicMomentWeight p.1.1 (p.1.2, ([] : Word))).2,
        Carry.times0 (walshPredictorDenWord p.1.2, walshLiveSampleDenominator p.2))) :=
    assembled.compose Carry.polyTime
  show Poly (fun p : (Tally × Tally) × Tally =>
    Carry.times0 (fill false p.1.1 ++ [true],
      Carry.times0 (walshPredictorDenWord p.1.2, walshLiveSampleDenominator p.2)))
  exact h

/-! ## 3. The live sample bank carries one denominator, and no pads are read -/

/-- **Every entry of the live positional bank has the common denominator word**, as
soon as the record bank covers the requested rows: entries past the record bank would be
the neutral pad, and `hlen` says there are none. -/
theorem walshLiveRowSamples_den (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) (hlen : n.length ≤ bank.length) :
    ∀ q ∈ walshLiveRowSamples n den part bank, q.2 = den := by
  intro q hq
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hq
  by_cases hlt : r < n.length
  · rw [walshLiveRowSamples_getElem?_lt n den part bank hlt] at hr
    by_cases hb : r < bank.length
    · rw [dite_eq_left hb] at hr
      simp only [Option.some.injEq] at hr
      rw [← hr]
      rfl
    · rw [dite_eq_right hb] at hr
      omega
  · rw [walshLiveRowSamples_getElem?_ge n den part bank (by omega)] at hr
    simp at hr

/-- The live banks of one component, with the fixed point precision: every row is a live
fraction at the common denominator. -/
theorem walshLiveRowSamples_den_record (k : ℕ) (part : Bool) (bank : List Dusk.Pair)
    (hlen : walshShiftCount k ≤ bank.length) :
    ∀ q ∈ walshLiveRowSamples (tally (walshShiftCount k))
      (walshLiveSampleDenominator (tally (fractionBits k))) part bank,
      q.2 = walshLiveSampleDenominator (tally (fractionBits k)) :=
  walshLiveRowSamples_den _ _ _ _ (by simpa using hlen)

/-! ## 4. The centering bit, generated from the live sign word -/

/-- The centering bit: the parity of the sign word, read off the existing sign cell.
`b = true` means "subtract one", i.e. the query sign is `+1`. -/
def walshCenteringBit (w : Word) : Bool := !((walshTapeQuerySign w).1.1)

theorem walshCenteringBit_poly : Poly walshCenteringBit := by
  have sign : Poly (fun w : Word => (walshTapeQuerySign w).1.1) :=
    walshTapeQuerySign_poly.fstCompose.fstCompose
  have neg : Poly (fun b : Bool => !b) := (Easy.finite (fun b : Bool => !b)).poly
  have h : Poly (fun w : Word => !((walshTapeQuerySign w).1.1)) := sign.compose neg
  show Poly (fun w : Word => !((walshTapeQuerySign w).1.1))
  exact h

/-- **The centering bit's value is minus the query sign**: `(if b then -1 else 1) = -z`,
which is exactly the `hbit` hypothesis of `walshCenteredPredictor_value_sub`. -/
theorem walshCenteringBit_value {m : ℕ} (sign : Fin m → ZMod 2) :
    (if walshCenteringBit (List.ofFn (fun i => sign i == 1)) then (-1 : ℚ) else 1) =
      -(querySign sign : ℚ) := by
  have hz := (walshTapeQuerySign_correct sign).2
  have hsign : walshTapeQuerySign (List.ofFn (fun i => sign i == 1)) =
      ((((walshTapeQuerySign (List.ofFn (fun i => sign i == 1))).1.1, [true]) : Grid.S), [true]) := by
    unfold walshTapeQuerySign
    rfl
  have hbit : ∀ b : Bool, hermiteFractionValue (((b, [true]) : Grid.S), [true]) =
      (if b then (-1 : ℚ) else 1) := by
    intro b
    cases b <;> simp [hermiteFractionValue, Grid.whole, Grid.tag, Bits.value]
  have key : (if walshCenteringBit (List.ofFn (fun i => sign i == 1)) then (-1 : ℚ) else 1) =
      -hermiteFractionValue (walshTapeQuerySign (List.ofFn (fun i => sign i == 1))) := by
    rw [hsign, hbit]
    unfold walshCenteringBit
    cases h : (walshTapeQuerySign (List.ofFn (fun i => sign i == 1))).1.1 <;> simp
  rw [key, hz]


/-! ## 5. The gathered rows' denominators, and `hrow` discharged -/

/-- **Every emitted predictor of the composed gather has denominator value
`(walshWindowDegree k)!`.** -/
theorem walshSparseGather_predictor_den {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    ∀ q ∈ walshSparseGather ((tally k, walshSignWord sign), bank),
      Bits.value q.2.1.2 = (walshWindowDegree k).factorial := by
  intro q hq
  rw [walshSparseGather_eq_ofFn sign bank hb, List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  exact generatedWalshRepairPredictorAt_denWord k (walshSignWord sign) _

/-- **Every positional fixed-point sample of the composed gather has denominator value
`2 ^ fractionBits k`.**  The emitted row index is inside the packed bank, so the sample
read is a *stored* live fraction and never the neutral pad. -/
theorem walshSparseGather_sample_den {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k))) :
    ∀ q ∈ walshSparseGather ((tally k, walshSignWord sign), bank),
      Bits.value q.2.2.2 = 2 ^ (fractionBits k) := by
  intro q hq
  rw [walshSparseGather_eq_ofFn sign bank hb, List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  have hr : (walshTapeRepairEmbedding k sign i).val < bank.length := by
    rw [hb]
    exact (walshTapeRepairEmbedding k sign i).isLt
  have hmem : bank[(walshTapeRepairEmbedding k sign i).val] ∈ bank := List.getElem_mem hr
  have hden := hsmp _ hmem
  rw [Iter.search bank walshRepairPadSample _ hr, hden, walshLiveSampleDenominator_value,
    tally_length]

/-- The per-row facts the centered fold needs, bundled for one gathered triple: the
predictor is valid and integer-valued, the predictor's denominator is `degree!` and the
sample's denominator is `2 ^ precision`. -/
theorem walshSparseGather_row_data {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (q : WalshSparseTriple) (hq : q ∈ walshSparseGather ((tally k, walshSignWord sign), bank)) :
    hermiteFractionValid q.2.1 ∧ (∃ z : ℤ, hermiteFractionValue q.2.1 = (z : ℚ)) ∧
      Bits.value q.2.1.2 = (walshWindowDegree k).factorial ∧
      Bits.value q.2.2.2 = 2 ^ (fractionBits k) := by
  rw [walshSparseGather_eq_ofFn sign bank hb, List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  have hmem : ((walshPackedRowTag k (walshTapeRepairEmbedding k sign i),
      generatedWalshRepairPredictorAt (k, walshSignWord sign) (walshTapeRepairEmbedding k sign i),
      Iter.pick walshRepairPadSample
        (bank, tally (walshTapeRepairEmbedding k sign i).val)) :
      WalshSparseTriple) ∈
      walshSparseGather ((tally k, walshSignWord sign), bank) := by
    rw [walshSparseGather_eq_ofFn sign bank hb, List.mem_ofFn]
    exact ⟨i, rfl⟩
  exact ⟨generatedWalshRepairPredictorAt_valid k sign _,
    generatedWalshRepairPredictorAt_value_int k sign _,
    walshSparseGather_predictor_den sign bank hb _ hmem,
    walshSparseGather_sample_den sign bank hb hsmp _ hmem⟩

/-- The shared denominator, read as a rational: `2 ^ d * degree! * 2 ^ precision`. -/
theorem walshSparseSharedDenominator_rat (d : ℕ) (k : ℕ) :
    (Bits.value (walshSparseSharedDenominator
        ((tally d, tally (walshWindowDegree k)), tally (fractionBits k))) : ℚ) =
      2 ^ d * ((walshWindowDegree k).factorial : ℚ) * 2 ^ (fractionBits k) := by
  rw [walshSparseSharedDenominator_value, tally_length, tally_length, tally_length]
  push_cast
  ring

/-- **`hrow` discharged on the gathered live rows.**  With the shared denominator
generated from the per-degree scale, the window degree and the live sample precision, the
accumulated numerator of every gathered row is exactly the common denominator times that
row's centered summand.  The three factors come from the tape: the scale word's length,
the emitted predictor's canonical denominator, and the stored sample's precision. -/
theorem walshSparseCenteredGather_hrow {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) (Z : ℚ)
    (hbit : (if walshCenteringBit (walshSignWord sign) then (-1 : ℚ) else 1) = -Z) :
    ∀ r ∈ walshSparseGather ((tally k, walshSignWord sign), bank),
      (Grid.whole (walshSparseCenteredNumerator
          (((tally d, tally l), walshCenteringBit (walshSignWord sign)), r)) : ℚ) =
        (Bits.value (walshSparseSharedDenominator
            ((tally d, tally (walshWindowDegree k)), tally (fractionBits k))) : ℚ) *
          walshCenteredRowTerm (tally d, tally l) Z r := by
  intro r hr
  obtain ⟨hvalid, ⟨z, hz⟩, hpden, hsden⟩ :=
    walshSparseGather_row_data sign bank hb hsmp r hr
  have hcross : Grid.whole r.2.1.1 = z * (Bits.value r.2.1.2 : ℤ) :=
    hermiteFractionValue_int_cross _ hvalid hz
  -- the centered numerator, as an integer
  have hC : Grid.whole
      (walshCenteredPredictor (walshCenteringBit (walshSignWord sign)) r.2.1).1 =
      (z + (if walshCenteringBit (walshSignWord sign) then (-1 : ℤ) else 1)) *
        (Bits.value r.2.1.2 : ℤ) := by
    rw [walshCenteredPredictor_whole, hcross]
    by_cases hB : walshCenteringBit (walshSignWord sign) = true <;> simp [hB] <;> ring
  -- the sample's value
  have hsval : hermiteFractionValue r.2.2 = (Grid.whole r.2.2.1 : ℚ) / 2 ^ (fractionBits k) := by
    rw [hermiteFractionValue, hsden]
    push_cast
    ring
  -- the weight
  have hweight : Grid.whole (walshDyadicMomentWeight (tally d) (tally l, r.1)).1 =
      (Bits.value r.1 : ℤ) ^ l := by
    have h := walshMomentWeight_whole (tally l) r.1
    rw [tally_length] at h
    exact h
  rw [walshSparseCenteredNumerator_whole, hweight, hC, hpden, walshCenteredRowTerm,
    tally_length, tally_length, hz, hsval, walshSparseSharedDenominator_rat]
  push_cast
  rw [hbit]
  field_simp
  ring

/-! ## 6. The fold itself: the composed gather + fold program -/

/-- The plan data of the composed program: the per-degree `(d, l)` tallies and the
window-degree and precision tallies.  Every number is a `Tally`: no numeral, no word and
no denominator is supplied. -/
abbrev WalshCenteredPlan := (Tally × Tally) × (Tally × Tally)

/-- The generated common denominator of the composed program, from its own tallies. -/
def walshCenteredFoldDen (p : WalshCenteredPlan) : Word :=
  walshSparseSharedDenominator ((p.1.1, p.2.1), p.2.2)

theorem walshCenteredFoldDen_value (d l deg prec : ℕ) :
    Bits.value (walshCenteredFoldDen
        ((tally d, tally l), (tally deg, tally prec))) = 2 ^ d * deg.factorial * 2 ^ prec := by
  unfold walshCenteredFoldDen
  rw [walshSparseSharedDenominator_value, tally_length, tally_length, tally_length]

theorem walshCenteredFoldDen_poly : Poly walshCenteredFoldDen :=
  (by fun_prop : Poly (fun p : WalshCenteredPlan => ((p.1.1, p.2.1), p.2.2))).compose
    walshSparseSharedDenominator_poly

/-- The composed program's input: the plan tallies, then the whole gather input (`k` tally
with the sign word, and the live positional bank). -/
abbrev WalshCenteredFoldInput := WalshCenteredPlan × ((Tally × Word) × WalshSampleBank)

/-- The fold cell's input: the plan tallies, then the gather input's counters together
with the **already gathered** exceptional rows.  This is the half that is a single tape
cell; the other half is `walshSparseGather` itself. -/
abbrev WalshCenteredCellInput := WalshCenteredPlan × ((Tally × Word) × List WalshSparseTriple)

/-- The centered numerator of every gathered triple, at one common tagging: one visit per
emitted row, exactly the step `polyPush` charges. -/
def walshCenteredFoldNumerators
    (p : ((Tally × Tally) × Bool) × List WalshSparseTriple) : List Grid.S :=
  polyPush walshSparseCenteredNumerator p

theorem walshCenteredFoldNumerators_poly : Poly walshCenteredFoldNumerators :=
  Poly.push (((tally 0, tally 0), false)) (default : WalshSparseTriple)
    walshSparseCenteredNumerator_poly

/-- The accumulated numerator over the gathered rows. -/
def walshCenteredFoldNumeratorSum
    (p : ((Tally × Tally) × Bool) × List WalshSparseTriple) : Grid.S :=
  walshSparseCenteredNumeratorSum (walshCenteredFoldNumerators p, ((false, []) : Grid.S))

theorem walshCenteredFoldNumeratorSum_poly : Poly walshCenteredFoldNumeratorSum :=
  (walshCenteredFoldNumerators_poly.pair (Easy.const ((false, []) : Grid.S)).poly).compose
    walshSparseCenteredNumeratorSum_poly

/-- **The fold cell**: weight each gathered triple by `tag ^ l / 2 ^ d`, center the
predictor by the generated query sign, and accumulate the numerators as integers at the
generated common denominator `2 ^ d * degree! * 2 ^ precision`.  One `Poly` cell. -/
def walshCenteredFoldCell (p : WalshCenteredCellInput) : HermiteFraction :=
  (walshCenteredFoldNumeratorSum ((p.1.1, walshCenteringBit p.2.1.2), p.2.2),
    walshCenteredFoldDen p.1)

theorem walshCenteredFoldCell_poly : Poly walshCenteredFoldCell := by
  have bit : Poly (fun p : WalshCenteredCellInput => walshCenteringBit p.2.1.2) :=
    (by fun_prop : Poly (fun p : WalshCenteredCellInput => p.2.1.2)).compose walshCenteringBit_poly
  have sum : Poly (fun p : WalshCenteredCellInput =>
      walshCenteredFoldNumeratorSum ((p.1.1, walshCenteringBit p.2.1.2), p.2.2)) :=
    (((by fun_prop : Poly (fun p : WalshCenteredCellInput => p.1.1)).pair bit).pair
      (by fun_prop : Poly (fun p : WalshCenteredCellInput => p.2.2))).compose
        walshCenteredFoldNumeratorSum_poly
  have den : Poly (fun p : WalshCenteredCellInput => walshCenteredFoldDen p.1) :=
    (by fun_prop : Poly (fun p : WalshCenteredCellInput => p.1)).compose walshCenteredFoldDen_poly
  exact sum.pair den

/-- **The composed centered fold**: run the sparse gather, then the fold cell.  This is a
plain composition of two tape cells; the gather half is charged in
`AdaptiveWalshSparseCompose.walshSparseGather_bounded`, the fold half is the `Poly` cell
`walshCenteredFoldCell_poly`.  Composing the two *bounded* claims is
`BoundedTask.compose`, and the only ingredient it still wants is `Poly walshSparseGather`
itself, i.e. a `Dom size` bound on the generator scale `walshRepairBankScale`; the bank's
own length is `walshShiftCount k` and the row width is `≤ walshShiftCount k`, so that
bound is a sub-polynomial estimate and is **not** proved here. -/
def walshCenteredFold (p : WalshCenteredFoldInput) : HermiteFraction :=
  walshCenteredFoldCell (p.1, (p.2.1, walshSparseGather p.2))

/-- The composed fold is the common-denominator correction of the tagged gathered rows. -/
theorem walshCenteredFold_eq_correction (p : WalshCenteredFoldInput) :
    walshCenteredFold p =
      walshSparseCenteredCorrection (walshCenteredFoldDen p.1)
        ((walshSparseGather p.2).map (fun q => ((p.1.1, walshCenteringBit p.2.1.2), q))) := by
  unfold walshCenteredFold walshCenteredFoldCell walshCenteredFoldNumeratorSum
    walshCenteredFoldNumerators walshSparseCenteredCorrection walshSparseCenteredNumerators
    polyPush
  rw [List.map_map]
  rfl

/-- **The composed fold's value is the centered sparse sum.**  This is the sparse part of
`walshPredictorMoment_split`'s right-hand side, produced by an actual run: the emitted
predictor denominators, the stored sample precision and the per-degree scale all feed the
generated common denominator, and no `hrow` remains. -/
theorem walshCenteredFold_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) :
    hermiteFractionValue
        (walshCenteredFold (((tally d, tally l),
          (tally (walshWindowDegree k), tally (fractionBits k))),
          (tally k, walshSignWord sign), bank)) =
      ((walshSparseGather ((tally k, walshSignWord sign), bank)).map
        (fun q => walshCenteredRowTerm (tally d, tally l) (querySign sign : ℚ) q)).sum := by
  have hbit : (if walshCenteringBit (walshSignWord sign) then (-1 : ℚ) else 1) =
      -(querySign sign : ℚ) := by
    rw [walshSignWord]
    exact walshCenteringBit_value sign
  have hden : (Bits.value (walshSparseSharedDenominator
      ((tally d, tally (walshWindowDegree k)), tally (fractionBits k))) : ℚ) ≠ 0 := by
    rw [walshSparseSharedDenominator_rat]
    positivity
  have h := walshSparseCenteredCorrection_value_of_terms
    (walshSparseSharedDenominator ((tally d, tally (walshWindowDegree k)), tally (fractionBits k)))
    (tally d, tally l) (walshCenteringBit (walshSignWord sign))
    (walshSparseGather ((tally k, walshSignWord sign), bank)) (querySign sign : ℚ) hden
    (walshSparseCenteredGather_hrow sign bank hb hsmp d l (querySign sign : ℚ) hbit)
  rw [walshCenteredFold_eq_correction]
  simpa only [walshCenteredFoldDen] using h

/-! ## 7. The accumulator's width: linear in the emitted rows, no product growth -/

/-- The signed product never widens past the sum of the two numerator widths, so no
`Grid` level ever carries a product of denominators. -/
theorem hermiteSignedMul_dept (a b : Grid.S) :
    (hermiteSignedMul (a, b)).2.length = a.2.length + b.2.length := by
  cases a.1 <;> cases b.1 <;> simp [hermiteSignedMul, Carry.tm_length]

/-- The per-row centered numerator's width is the sum of the three factor widths. -/
theorem walshSparseCenteredNumerator_dept (dl : Tally × Tally) (b : Bool)
    (q : WalshSparseTriple) :
    (walshSparseCenteredNumerator ((dl, b), q)).2.length =
      (walshDyadicMomentWeight dl.1 (dl.2, q.1)).1.2.length +
        ((walshCenteredPredictor b q.2.1).1.2.length + q.2.2.1.2.length) := by
  unfold walshSparseCenteredNumerator
  rw [hermiteSignedMul_dept, hermiteSignedMul_dept]

/-- **The accumulator's magnitude is the *sum* of the row magnitudes**, exactly:
the fold of `Grid.plus` adds one to the width per step and never multiplies. -/
theorem walshCenteredFoldNumeratorSum_dept
    (p : ((Tally × Tally) × Bool) × List WalshSparseTriple) :
    (walshCenteredFoldNumeratorSum p).2.length ≤
      (p.2.map (fun q => (walshSparseCenteredNumerator (p.1, q)).2.length + 1)).sum := by
  have h := gridFold_length (walshCenteredFoldNumerators p) ((false, []) : Grid.S)
  have hz : ((false, []) : Grid.S).2.length = 0 := rfl
  have hmap : (walshCenteredFoldNumerators p).map (fun x => x.2.length + 1) =
      p.2.map (fun q => (walshSparseCenteredNumerator (p.1, q)).2.length + 1) := by
    unfold walshCenteredFoldNumerators polyPush
    rw [List.map_map]
    rfl
  simp only [walshCenteredFoldNumeratorSum, walshSparseCenteredNumeratorSum, hmap,
    List.length_nil, Nat.zero_add] at h ⊢
  omega

/-- If every emitted row's centered numerator has width at most `L - 1`, the accumulated
magnitude has width at most `rows * L`: **linear in the number of emitted rows**, which is
the representation bound.  This is *not* a tape-time claim: the walk itself still visits
every stored row (`AdaptiveWalshSparseCompose.walshSparseGather_bounded`). -/
theorem walshCenteredFoldNumeratorSum_dept_le
    (p : ((Tally × Tally) × Bool) × List WalshSparseTriple) (L : ℕ)
    (hL : ∀ q ∈ p.2, (walshSparseCenteredNumerator (p.1, q)).2.length + 1 ≤ L) :
    (walshCenteredFoldNumeratorSum p).2.length ≤ p.2.length * L := by
  refine (walshCenteredFoldNumeratorSum_dept p).trans ?_
  have hle : (p.2.map (fun q => (walshSparseCenteredNumerator (p.1, q)).2.length + 1)).sum
      ≤ (p.2.map (fun _ => L)).sum :=
    List.sum_le_sum (fun q hq => hL q hq)
  have hsum : (p.2.map (fun _ : WalshSparseTriple => L)).sum = p.2.length * L := by
    induction p.2 with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.succ_mul]
      omega
  omega

/-- **The accumulator's value ceiling**: the accumulated numerator is smaller in absolute
value than `2 ^ (rows * L)`, so the represented value is that over the generated common
denominator.  A *representation* bound; the tape-time account is separate. -/
theorem walshCenteredFoldNumeratorSum_abs
    (p : ((Tally × Tally) × Bool) × List WalshSparseTriple) (L : ℕ)
    (hL : ∀ q ∈ p.2, (walshSparseCenteredNumerator (p.1, q)).2.length + 1 ≤ L) :
    |Grid.whole (walshCenteredFoldNumeratorSum p)| < 2 ^ (p.2.length * L) :=
  (Grid.zone _).trans_le (by
    have h := walshCenteredFoldNumeratorSum_dept_le p L hL
    exact_mod_cast (Nat.pow_le_pow_right (n := 2) (by norm_num : 0 < 2) h :
      (2 : ℕ) ^ (walshCenteredFoldNumeratorSum p).2.length ≤ (2 : ℕ) ^ (p.2.length * L)))

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
