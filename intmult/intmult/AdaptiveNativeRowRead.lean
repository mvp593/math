/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# Exact readback of one native row (`nextRow`) on polynomial encodings

Per chapters 03 (explicit monic division by successive leading-term
subtraction) and 04 (certify the native recurrence on the actual packet
codec) of `intmult-handoff/completion-proof`, this file proves that the
row operation `nextRow` from `AdaptiveNativePolyABI`, applied to
`(tally p, enc n g, enc n f)` with both `natDegrees < n`, is exactly
`enc n (leadingTermStep g f)`.

The proof reuses the exact readbacks `leadT_ofFn` (leading indices),
`atT_readback` (leading coefficient), `shiftT_readback` (shifted divisor
coefficients), `zipStep_getElem` (pointwise `stepTally`) and
`stepTally_readback` / `stepCoeffNat_eq_val_coeff_monicStep` (the scalar
step is the coefficient of the monic subtraction).  When
`g.natDegree ≤ f.natDegree` the guard `active` fires and the subtraction
matches `leadingTermStep`; otherwise the guard is false and both sides
are `enc n f`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code

variable {p : ℕ} [Fact p.Prime]

/-- **`nextRow` readback**: for polynomials `g f` over `ZMod p` with
`g.natDegree < n` and `f.natDegree < n`,
`nextRow (tally p, enc n g, enc n f) = enc n (leadingTermStep g f)`. -/
theorem nextRow_enc {n : ℕ} {g f : (ZMod p)[X]}
    (hg : g.natDegree < n) (hf : f.natDegree < n) :
    nextRow (tally p, enc n g, enc n f) =
      enc n (NativeMatrix.leadingTermStep g f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hleadg : leadT (enc n g) = tally g.natDegree := by
    simpa [enc] using leadT_ofFn (p := p) g hg
  have hleadf : leadT (enc n f) = tally f.natDegree := by
    simpa [enc] using leadT_ofFn (p := p) f hf
  have hlen : ∀ h : (ZMod p)[X], (enc n h).length = n := fun h => by simp [enc]
  -- The guard fires exactly when `g.natDegree ≤ f.natDegree`.
  have hactive : active (tally p, enc n g, enc n f) = true ↔
      g.natDegree ≤ f.natDegree := by
    unfold active
    simp only [decide_eq_true_eq]
    rw [hleadg, hleadf, tally_length, tally_length, tally_length, hlen g, hlen f]
    constructor
    · intro h; exact h.2.2
    · intro h; exact ⟨hp, rfl, h⟩
  -- Leading coefficient tally of `enc n f`.
  have hlc : lcT (enc n f) = tally f.leadingCoeff.val := by
    have hstep : lcT (enc n f) = atT (enc n f, tally f.natDegree) := by
      simp only [lcT, hleadf]
    rw [hstep]
    have h := atT_readback (p := p) f hf (i := f.natDegree)
    rw [coeff_natDegree] at h
    simpa [enc] using h
  -- Difference tally is `tally (f.natDegree - g.natDegree)`.
  have hdiff : diffT (enc n g) (enc n f) = tally (f.natDegree - g.natDegree) := by
    unfold diffT
    rw [hleadf, hleadg]
    exact subTally_tally f.natDegree g.natDegree
  by_cases hle : g.natDegree ≤ f.natDegree
  · -- Active case: one explicit leading-term subtraction.
    have hact : active (tally p, enc n g, enc n f) = true := hactive.mpr hle
    have hstep : NativeMatrix.leadingTermStep g f =
        f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g := by
      unfold NativeMatrix.leadingTermStep
      rw [ite_eq_left hle]
    unfold nextRow
    rw [ite_eq_left hact, hlc, hdiff, hstep]
    apply List.ext_getElem
    · simp [zipStep_length, shiftT_length, enc]
    · intro i hi hi'
      have hin : i < n := by simpa [enc] using hi'
      rw [zipStep_getElem]
      have hfi : (enc n f)[i]'(by
            rw [zipStep_length] at hi
            exact lt_of_lt_of_le hi (Nat.min_le_left _ _)) =
          tally (f.coeff i).val := by
        simp [enc]
      have hsi : (shiftT (tally (f.natDegree - g.natDegree), enc n g))[i]'(by
            rw [zipStep_length] at hi
            exact lt_of_lt_of_le hi (Nat.min_le_right _ _)) =
          tally (shiftedCoeffVal f g i) := by
        simpa [enc] using shiftT_readback (p := p) f g i hin
      rw [hfi, hsi, (stepTally_readback (p := p) f g i).1,
        NativeMatrix.stepCoeffNat_eq_val_coeff_monicStep]
      simp [enc]
  · -- Inactive case: both sides are `enc n f`.
    have hlt : f.natDegree < g.natDegree := not_le.mp hle
    have hact : active (tally p, enc n g, enc n f) = false := by
      by_contra hne
      have ht : active (tally p, enc n g, enc n f) = true :=
        Bool.not_eq_false _ |>.mp hne
      exact hle (hactive.mp ht)
    unfold nextRow
    rw [ite_eq_right (by simp [hact]),
      NativeMatrix.leadingTermStep_eq_self_of_natDegree_lt hlt]

#print axioms nextRow_enc

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
