/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElemPredict
import AdaptiveNativeLargeFormula
import AdaptiveNativeLargeRadix

/-!
# Native large gate tree (completion-proof chapters 03 and 04)

For `m ≥ 2`, let `g = largeG m` and `R = largeR m` as in
`AdaptiveNativeLargeFormula`.  The predictor
`AdaptiveTape.NativePairLoop.Path.Formula.predictor β start g`
(from chapter 03's affine-pencil formula) satisfies, by
`predictor_bounds` and the crude power comparison
`large_formula_le` of chapter 04:

* it is valid,
* its grade is at most `g` (since `g ≥ 1`), and
* its `treeSize` is at most `R ^ 12`.

For any phase-radix specification, the stage-radix product
`largeRadixProd` over this predictor is therefore positive, and
`Nat.clog 2` of it is at most `3 * R ^ 12 * Nat.clog 2 g`, by
`largeRadixProd_pos_and_clog_le` and monotonicity in both
`treeSize` and `grade`.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path

/-- The large predictor at `g = largeG m` is valid, has grade at most
`g`, and has `treeSize ≤ (largeR m) ^ 12`. -/
theorem large_predictor_bounds {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ) :
    (Formula.predictor β start (largeG m)).valid ∧
      (Formula.predictor β start (largeG m)).grade ≤ largeG m ∧
      (Formula.predictor β start (largeG m)).treeSize ≤ (largeR m) ^ 12 := by
  obtain ⟨hvalid, hgrade, hsize⟩ :=
    Formula.predictor_bounds β start (largeG m)
  have hg1 : 1 ≤ largeG m := by
    unfold largeG
    omega
  refine ⟨hvalid, ?_, ?_⟩
  · exact le_trans hgrade (by simp [hg1])
  · exact le_trans hsize (large_formula_le hm)

/-- Large-radix product over the large predictor: positive, with
`Nat.clog 2` bounded by `3 * (largeR m) ^ 12 * Nat.clog 2 (largeG m)`. -/
theorem large_predictor_radix {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ)
    {phaseRadix : ℕ → ℕ} (hspec : PhaseRadixSpec phaseRadix) :
    0 < largeRadixProd phaseRadix (Formula.predictor β start (largeG m)) ∧
      Nat.clog 2 (largeRadixProd phaseRadix
          (Formula.predictor β start (largeG m)))
        ≤ 3 * (largeR m) ^ 12 * Nat.clog 2 (largeG m) := by
  obtain ⟨hvalid, hgrade, hsize⟩ := large_predictor_bounds hm β start
  obtain ⟨hpos, hclog⟩ :=
    largeRadixProd_pos_and_clog_le hspec
      (Formula.predictor β start (largeG m)) hvalid
  refine ⟨hpos, le_trans hclog ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hsize)
    (Nat.clog_mono_right 2 hgrade)

#print axioms large_predictor_bounds
#print axioms large_predictor_radix

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
