/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreeGenerated
import AdaptiveWalshPredictorScale

/-! # The p-weighted per-degree sweep cell, from the live predictor words only

At `aa63235` the predictor was shown to be an *integer* and the per-record scaling
cell was shown exact and `Poly`.  This file builds the cell that the per-degree sweep
actually needs, and it does so **without any `p`-bank**: a predictor-weighted check
sum splits into the plain (predictor-free) check sum times one constant, plus a
*sparse* correction supported on the exceptional rows the live scan already emits.

## The fact that removes the p-bank

Off the exceptional rows the pinned predictor is one constant `z = querySign sign`.
The live scan (`generatedWalshRepairPredictors`) emits a predictor word only for the
rows `walshTapeRepairPositions k sign` — at most `walshRepairChecks k` of them — and
every other row has the same value.  This is exactly the support hypothesis the
pinned solver already carries: `binaryHermiteCorrection` receives it as `hsupp` and
`AdaptiveWalshHermite.walshCompactHermite` derives it from the embedding's rows.
So

`∑ j, j ^ l * (p j * x̂ j) = z * ∑ j, j ^ l * x̂ j
   + ∑ k < s, (e k) ^ l * (p (e k) - z) * x̂ (e k)`

(`walshPredictorMoment_split`, pure algebra, no Walsh content).  The first summand is
the moment the per-degree sweep already computes with `p = 1`; the second has `s ≤
walshRepairChecks k` terms, each of which is a *difference* of two emitted predictor
values against one sample.

## The fused cell

`walshFusedPerDegreeCoeff d l (tag, predictor)` multiplies the existing per-degree
dyadic weight (`walshDyadicMomentWeight (tally d) (tally l, tag)`, value `j ^ l / 2 ^ d`
by `walshDyadicMomentWeight_value`) by that column's *emitted predictor word* using
`hermiteFractionMul`.  Consequences proved below:

* the value is *exactly* `(j ^ l / 2 ^ d) * z` — there is no rounding
  (`walshFusedPerDegreeCoeff_value`, `…_value_tag`);
* the cell is `Poly` (`walshFusedPerDegreeCoeff_poly`), so it is a tape cell, not a
  reference function;
* validity is inherited (`walshFusedPerDegreeCoeff_valid`);
* the stored denominator **retains** both the dyadic `2 ^ d` and the predictor's
  `degree !` (`hermiteFractionMul_den`), and the *value* is already fully scaled —
  nothing is divided out and no separate unscale pass is needed at this cell.

## Scope

No `p`-bank, no `yPx`, no sample bank, no supplied weight bank: the predictor is the
*wire* the live scan produces and the weights are generated from the degree tally.
Only `Poly`-ness, values, validity, the sparse support count and magnitude are
claimed — no `BoundedTask` assembly, no fit guard, no repair accuracy and no margin.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code (send)
open OAI.Computability.IntegerMultiplication.Bits (Word phrase size_word)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

/-! ## 1. The sparse split of a predictor-weighted moment

Pure algebra: a family that is constant off a finite support splits into that
constant times the plain sum, plus a correction carried by the support. -/

/-- **The sparse split.**  If `p` agrees with `z` off the range of an embedding `e`
of `Fin s` (`s` the number of exceptional rows), then the predictor-weighted
Vandermonde sum at degree `l` is `z` times the plain sum plus a correction over the
`s` exceptional rows. -/
theorem walshPredictorMoment_split {R s : ℕ} (p w : Fin R → ℚ) (z : ℚ)
    (e : Fin s ↪ Fin R) (hsupp : ∀ j ∉ Set.range e, p j = z) (l : ℕ) :
    (∑ j : Fin R, ((j.val : ℚ) ^ l) * (p j * w j))
      = z * (∑ j : Fin R, ((j.val : ℚ) ^ l) * w j)
        + ∑ k : Fin s, (((e k).val : ℚ) ^ l) * (p (e k) - z) * w (e k) := by
  have hsplit : ∀ j : Fin R, ((j.val : ℚ) ^ l) * (p j * w j)
      = ((j.val : ℚ) ^ l) * (z * w j) + ((j.val : ℚ) ^ l) * ((p j - z) * w j) := by
    intro j
    ring
  calc (∑ j : Fin R, ((j.val : ℚ) ^ l) * (p j * w j))
      = ∑ j : Fin R,
          (((j.val : ℚ) ^ l) * (z * w j) + ((j.val : ℚ) ^ l) * ((p j - z) * w j)) :=
        Finset.sum_congr rfl fun j _ => hsplit j
    _ = z * (∑ j : Fin R, ((j.val : ℚ) ^ l) * w j)
          + ∑ j : Fin R, ((j.val : ℚ) ^ l) * ((p j - z) * w j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = z * (∑ j : Fin R, ((j.val : ℚ) ^ l) * w j)
          + ∑ k : Fin s, (((e k).val : ℚ) ^ l) * (p (e k) - z) * w (e k) := by
        congr 1
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin R)),
            j ∉ Finset.univ.filter (fun j => j ∈ Set.range e) →
              ((j.val : ℚ) ^ l) * ((p j - z) * w j) = 0 := by
          intro j _ hj
          have hp : p j = z := hsupp j (by simpa using hj)
          rw [hp, sub_self, zero_mul, mul_zero]
        have hfilter : (∑ j : Fin R, ((j.val : ℚ) ^ l) * ((p j - z) * w j))
            = ∑ j ∈ Finset.univ.filter (fun j => j ∈ Set.range e),
                ((j.val : ℚ) ^ l) * ((p j - z) * w j) :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
        have himg : (Finset.univ.filter (fun j : Fin R => j ∈ Set.range e))
            = Finset.univ.image e := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Set.mem_range]
        rw [hfilter, himg, Finset.sum_image (fun a _ b _ hab => e.injective hab)]
        simp only [mul_assoc]

/-! ## 2. The fused per-degree coefficient cell

The per-degree sweep consumes `walshEmittedScaledCoeff d l j`, whose value is
`j ^ l / 2 ^ d` (`walshEmittedScaledCoeff_value`).  The predictor-weighted cell is
that cell multiplied by the column's *emitted predictor word*.  The tape function
takes both the dyadic scale and the degree as **tallies** (`Codec ℕ` does not exist
in this library; `tally` is how a numeral rides on the tape). -/

/-- **The fused per-degree coefficient cell**, as a tape function: the existing
per-degree dyadic weight cell (`walshDyadicMomentWeight`, `Poly`, one word
extension) composed with the library's signed fraction product against the column's
emitted predictor word. -/
def walshFusedPerDegreeCell (p : (Tally × Tally) × (Word × HermiteFraction)) :
    HermiteFraction :=
  hermiteFractionMul (walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1), p.2.2)

/-- The same cell at numeral scale `d` and degree `l`. -/
def walshFusedPerDegreeCoeff (d l : ℕ) (q : Word × HermiteFraction) : HermiteFraction :=
  walshFusedPerDegreeCell ((tally d, tally l), q)

/-- **Its value is exact.**  The per-degree dyadic weight times the predictor's value;
the `2 ^ d` stays in the stored denominator and nothing is rounded. -/
theorem walshFusedPerDegreeCell_value (s t : Tally) (x : Word) (q : HermiteFraction) :
    hermiteFractionValue (walshFusedPerDegreeCell ((s, t), (x, q)))
      = (hermiteFractionValue (walshDyadicMomentWeight s (t, x))) *
        (hermiteFractionValue q) := by
  rw [walshFusedPerDegreeCell, hermiteFractionMul_value]

/-- At numeral scale the fused value is `j ^ l / 2 ^ d` times the predictor value. -/
theorem walshFusedPerDegreeCoeff_value (d l : ℕ) (q : Word × HermiteFraction) :
    hermiteFractionValue (walshFusedPerDegreeCoeff d l q)
      = ((Bits.value q.1 : ℚ) ^ l / 2 ^ d) * (hermiteFractionValue q.2) := by
  rw [walshFusedPerDegreeCoeff, walshFusedPerDegreeCell_value, walshDyadicMomentWeight_value,
    tally_length, tally_length]

/-- At a packed row tag the value is the pinned emitted coefficient
(`walshEmittedScaledCoeff_value`) times the predictor value. -/
theorem walshFusedPerDegreeCoeff_value_tag {k d l : ℕ}
    (j : Fin (walshShiftCount k)) (q : HermiteFraction) :
    hermiteFractionValue (walshFusedPerDegreeCoeff d l (walshPackedRowTag k j, q))
      = ((j.val : ℚ) ^ l / 2 ^ d) * (hermiteFractionValue q) := by
  rw [walshFusedPerDegreeCoeff_value, walshPackedRowTag_value]

/-- The fused cell is valid whenever the predictor word is. -/
theorem walshFusedPerDegreeCell_valid (s t : Tally) (x : Word) (q : HermiteFraction)
    (hq : hermiteFractionValid q) :
    hermiteFractionValid (walshFusedPerDegreeCell ((s, t), (x, q))) :=
  hermiteFractionMul_valid _ _ (walshDyadicMomentWeight_valid _ _) hq

/-- **The cell is a polynomial tape function.**  It is the existing generated
per-degree cell composed with the library's signed fraction product, so the whole
p-weighted coefficient row is polynomial in the compact code. -/
theorem walshFusedPerDegreeCell_poly :
    Poly (fun p : (Tally × Tally) × (Word × HermiteFraction) =>
      walshFusedPerDegreeCell p) := by
  have pre : Poly (fun p : (Tally × Tally) × (Word × HermiteFraction) =>
      (p.1.1, (p.1.2, p.2.1))) := by fun_prop
  have cell : Poly (fun p : (Tally × Tally) × (Word × HermiteFraction) =>
      walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1)) :=
    pre.compose walshDyadicMomentWeight_poly
  have pred : Poly (fun p : (Tally × Tally) × (Word × HermiteFraction) => p.2.2) := by
    fun_prop
  have pair : Poly (fun p : (Tally × Tally) × (Word × HermiteFraction) =>
      (walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1), p.2.2)) :=
    cell.pair pred
  exact pair.compose hermiteFractionMul_poly

/-- **The stored denominator is the product of the two denominator values**: the
dyadic `2 ^ d` and the predictor's denominator both stay.  Nothing is cancelled, so
the cell needs no separate unscale pass. -/
theorem walshFusedPerDegreeCell_den (s t : Tally) (x : Word) (q : HermiteFraction) :
    Bits.value (walshFusedPerDegreeCell ((s, t), (x, q))).2
      = 2 ^ s.length * Bits.value q.2 := by
  have h : walshFusedPerDegreeCell ((s, t), (x, q))
      = hermiteFractionMul (walshDyadicMomentWeight s (t, x), q) := rfl
  rw [h, hermiteFractionMul_den]
  change Bits.value (fill false s ++ [true]) * Bits.value q.2 = 2 ^ s.length * Bits.value q.2
  rw [walshDyadicDen_value]



open private querySign from AdaptiveWalshHermite

/-- The number of nonconstant predictor rows is the scan's own exceptional-row count,
which is the repair check budget. -/
theorem walshPredictorSupport_length (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshTapeRepairPositions k sign).length ≤ walshRepairChecks k :=
  walshTapeRepairPositions_fit k sign

/-- **The honest cost of the correction.**  The supporting sweep has at most
`walshRepairChecks k` rows, i.e. `walshQueryCount k ^ 3` times fewer cells than the
full shift row — this is the charge per (row, degree) of the sparse route. -/
theorem walshPredictorSupport_cost (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshTapeRepairPositions k sign).length * walshQueryCount k ^ 3 ≤ walshShiftCount k :=
  (Nat.mul_le_mul_right _ (walshTapeRepairPositions_fit k sign)).trans
    (Nat.div_mul_le_self _ _)

/-- **The pinned predictor-weighted moment splits.**  Entrywise at one address, the
predictor-weighted Vandermonde sum at degree `l` is `querySign sign` times the plain
sum (which is the moment the per-degree sweep already computes with `p = 1`) plus a
correction over at most `walshRepairChecks k` exceptional rows.

The plain summand is what `walshEmittedScaledCoeff` (`Poly`, generated) produces; the
correction rows are the scan's own positions `walshTapeRepairEmbedding`. -/
theorem walshRepairChecks_source_split {A h : ℕ} (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (x : Fin (walshShiftCount k) → Addr A h → ℚ)
    (addr : Addr A h) (l : ℕ) :
    (∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j * walshCheckSample x j addr))
      = (querySign sign : ℚ) *
          (∑ j : Fin (walshShiftCount k), ((j.val : ℚ) ^ l) * walshCheckSample x j addr)
        + ∑ i : Fin (walshTapeRepairPositions k sign).length,
            (((walshTapeRepairEmbedding k sign i).val : ℚ) ^ l) *
              (generatedWalshRepairPredictorValue k sign (walshTapeRepairEmbedding k sign i)
                - (querySign sign : ℚ)) *
              walshCheckSample x (walshTapeRepairEmbedding k sign i) addr :=
  walshPredictorMoment_split (fun j => generatedWalshRepairPredictorValue k sign j)
    (fun j => walshCheckSample x j addr) (querySign sign : ℚ)
    (walshTapeRepairEmbedding k sign) (walshPredictorSupport k sign) l

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
