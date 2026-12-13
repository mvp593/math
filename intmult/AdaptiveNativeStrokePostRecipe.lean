/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePostRight
import AdaptiveNativeStrokePostLeft
import AdaptiveNativeStrokeDose
import AdaptiveNativePriceStep

/-! # Post strides as `Poly` tally recipes (slim36, post)

Per chapters 03 (§3: scalar operations on tallies) and 04 of
`intmult-handoff/completion-proof`, this file constructs the effective
control for the physical post instructions:

* `rightExponent : Tally × Tally × Tally → Tally` is `Poly`, namely
  `(m, aIndex, j) ↦ tally ((m - j - 1) + aIndex)`, assembled only from
  the checked tally leaves `subTally` (truncated subtraction) and
  `addTally` (append) of `AdaptiveNativePriceStep`.
* On actual indices `j : Fin m` and `a : Axis p k` with
  `aIndex = (axisIndex p k a).val`,
  `(2^f)^(rightExponent (tally m, tally aIndex, tally j.val)).length
    = StrokePostRight.strideRight j a`
  (that stride is `(2^f)^(m-1-j.val) * front a f`, and
  `front a f = (2^f)^aIndex`).
* The actual post-left stride equals the Dose stride at `.inr j`:
  `StrokePostLeft.stridePostLeft j a f G
    = StrokeDose.stride (.inr j) a f G`.
* The exponent is bounded:
  `(rightExponent (tally m, tally (axisIndex p k a).val, tally j.val)).length
    ≤ 2 * hammingReserve p k + 2 * m`.

All parameters `p k f m G`, indices `j`, axes `a`, and tally inputs vary
freely; nothing is specialised or hardcoded.  No downstream imports, no
WalshVisit.  No `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice

noncomputable section

variable {p k f m G : ℕ}

/-! ## The right exponent tally circuit -/

/-- Exponent circuit `(m, aIndex, j) ↦ ((m - j) - 1) + aIndex` on
tallies: truncated subtraction (twice, the second by the constant tally
`tally 1`) followed by addition (append). -/
def rightExponent (q : Tally × Tally × Tally) : Tally :=
  addTally (subTally (subTally (q.1, q.2.2), tally 1), q.2.1)

/-- **`rightExponent` is `Poly`**: it is built only from the `Poly`
tally leaves `subTally`/`addTally` with tuple projections and a constant. -/
theorem rightExponent_poly : Poly rightExponent := by
  unfold rightExponent
  fun_prop

/-- Length of the exponent tally on arbitrary tallies. -/
theorem rightExponent_length (x y z : Tally) :
    (rightExponent (x, y, z)).length = (x.length - z.length - 1) + y.length := by
  have h1 : (tally 1).length = 1 := tally_length 1
  simp only [rightExponent, subTally, addTally, List.length_append, List.length_drop, h1]

/-- Exact tally value on tally inputs. -/
theorem rightExponent_tally (mm aa jj : ℕ) :
    rightExponent (tally mm, tally aa, tally jj) = tally ((mm - jj - 1) + aa) := by
  apply tally_eq_of_length
  rw [rightExponent_length]
  simp

/-- Length of the exponent tally on tally inputs. -/
theorem rightExponent_length_tally (mm aa jj : ℕ) :
    (rightExponent (tally mm, tally aa, tally jj)).length = mm - 1 - jj + aa := by
  rw [rightExponent_tally, tally_length]
  omega

/-! ## Exact post-right stride -/

/-- Generic power form: on tally inputs with `jj < mm` the exponent
tally gives `(2^f)^mmExponent = (2^f)^(mm-1-jj) * (2^f)^aa`. -/
theorem pow_rightExponent (_hjj : jj < mm) (aa : ℕ) :
    (2 ^ f) ^ (rightExponent (tally mm, tally aa, tally jj)).length
      = (2 ^ f) ^ (mm - 1 - jj) * (2 ^ f) ^ aa := by
  rw [rightExponent_length_tally, pow_add]

/-- **Exact post-right stride**: for actual `j : Fin m` and actual axis
`a`, with `aIndex = (axisIndex p k a).val`,
`(2^f)^(rightExponent (tally m, tally aIndex, tally j.val)).length
  = StrokePostRight.strideRight (f := f) j a`. -/
theorem pow_rightExponent_strideRight (j : Fin m) (a : AdaptiveTape.AstraPivot.Axis p k) :
    (2 ^ f) ^
        (rightExponent
          (tally m, tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
            tally j.val)).length
      = AdaptiveTape.NativeSite.AstraMint.StrokePostRight.strideRight (f := f) j a := by
  rw [pow_rightExponent j.isLt]
  rfl

/-! ## Post-left stride equals the Dose stride at `.inr j` -/

/-- **Actual post-left stride = Dose stride (`.inr j`)**: both are
`(2^f)^(m-1-j.val) * G * (2^f)^m * front a f`. -/
theorem stridePostLeft_eq_dose_stride (j : Fin m)
    (a : AdaptiveTape.AstraPivot.Axis p k) (G : ℕ) :
    AdaptiveTape.NativeSite.AstraMint.StrokePostLeft.stridePostLeft j a f G
      = AdaptiveTape.NativeSite.AstraMint.StrokeDose.stride (.inr j) a f G := by
  rfl

/-! ## Exponent bound -/

/-- Generic exponent bound: for `jj < mm` and `aa < H`,
the exponent length is at most `2 * H + 2 * mm`. -/
theorem rightExponent_length_le (hjj : jj < mm) (haa : aa < H) :
    (rightExponent (tally mm, tally aa, tally jj)).length ≤ 2 * H + 2 * mm := by
  rw [rightExponent_length_tally]
  omega

/-- **Actual exponent bound**: for actual `j : Fin m` and actual axis
`a`, the exponent length is at most
`2 * hammingReserve p k + 2 * m`, since `j.val < m` and
`(axisIndex p k a).val < hammingReserve p k`. -/
theorem rightExponent_length_le_actual (j : Fin m)
    (a : AdaptiveTape.AstraPivot.Axis p k) :
    (rightExponent
      (tally m, tally (AdaptiveTape.AstraPivot.axisIndex p k a).val,
        tally j.val)).length
      ≤ 2 * OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k + 2 * m :=
  rightExponent_length_le j.isLt (AdaptiveTape.AstraPivot.axisIndex p k a).isLt

#print axioms rightExponent_poly
#print axioms rightExponent_tally
#print axioms pow_rightExponent_strideRight
#print axioms stridePostLeft_eq_dose_stride
#print axioms rightExponent_length_le_actual

end
end AdaptiveTape.StrokeMinor.AdaptiveNativeStrokePostRecipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
