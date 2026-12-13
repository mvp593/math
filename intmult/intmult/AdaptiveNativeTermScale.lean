/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathSem

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

/-- The single scalar factor in radix-one digit coordinates `(0, 0)`,
carrying the coefficient word `a`. -/
def scalarFactor (a : Word) : Factor :=
  (a, tally 0, tally 0)

/-- Limits with radix one in both the prefix and digit axes, suffix
volume `n`, and one permitted step. -/
def scalarLimits (n k w steps : ℕ) (p : Word) (hp : p.length ≤ w) : Limits :=
  ⟨n, k, w, 1, steps, p, hp⟩

/-- A control consisting of the single scalar factor `(a, 0, 0)`, with
prefix tally `1`, digit tally `1`, and suffix tally `n` (so the shape
volume is `1 * 1 * n = n`). -/
def scalarControl (n : ℕ) (p a : Word) : Control :=
  ([scalarFactor a], p, tally 1, tally 1, tally n)

/-- The scalar control is `Legal` whenever `n > 0`, the coefficient word
fits the width bound, and at least one step is permitted. -/
theorem scalarControl_legal {n k w steps : ℕ} {p a : Word}
    (hp : p.length ≤ w) (ha : a.length ≤ w) (hn : 0 < n) (hsteps : 1 ≤ steps) :
    Legal (scalarLimits n k w steps p hp) (scalarControl n p a) := by
  constructor
  · rfl
  · simp [scalarControl, tally_length]
  · simp [scalarControl, tally_length]
  · simp [scalarControl, tally_length, hn]
  · simp [scalarControl, scalarLimits, tally_length]
  · simp [scalarControl, scalarLimits, tally_length]
  · simp [scalarControl, scalarLimits, hsteps]
  · intro f hf
    simp only [scalarControl, List.mem_singleton] at hf
    subst hf
    refine ⟨ha, ?_, ?_⟩ <;> simp [scalarFactor, scalarControl, tally_length]

/-- The shape of the scalar control has prefix `1`, digit radix `1`,
and suffix `n`. -/
theorem scalarControl_shape {n k w steps : ℕ} {p a : Word}
    (hp : p.length ≤ w) (hc : Legal (scalarLimits n k w steps p hp)
      (scalarControl n p a)) :
    (shape hc).P = 1 ∧ (shape hc).b = 1 ∧ (shape hc).S = n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [shape, scalarControl, tally_length]

/-- Decoding the scalar control over `ZMod M` gives the single enabled
pair `((0, 0), wordValZ M a)`: source digit `0`, output digit `0`, and
scalar the coefficient word read in `ZMod M`. No other pair occurs, so
this is the `A₀` (identity-coefficient) contribution of a scalar leaf:
the affine coefficient `a` itself, with no digit change. -/
theorem decodedOf_scalarControl {M n k w steps : ℕ} [Fact M.Prime]
    {p a : Word} (hp : p.length ≤ w)
    (hc : Legal (scalarLimits n k w steps p hp) (scalarControl n p a))
    [NeZero (shape hc).b] :
    decodedOf (M := M) (scalarControl n p a) hc
      = [(0, 0, wordValZ M a)] := by
  have h0 : ∀ x : Fin (shape hc).b, x = 0 := by
    intro x
    apply Fin.ext
    have hb := (scalarControl_shape hp hc).2.1
    have hlt : x.val < 1 := hb ▸ x.isLt
    simp only [Fin.val_zero]
    omega
  simp only [decodedOf, legalFactors, scalarControl, scalarFactor,
    decodedFactors, decodeFactor, tally_length, List.map_cons, List.map_nil,
    List.attach_cons, List.map_singleton]
  refine congrArg (· :: []) ?_
  refine Prod.ext (Fin.ext ?s) (Prod.ext (Fin.ext ?t) rfl) <;> simp

/-- **Scalar (`A₀`) term semantics.** For `n > 0` (via legality), the flat
operator of the single-factor radix-one control at any word coordinate
`t` acts on every coordinate `j : Fin n` by pointwise multiplication by
the `ZMod M` value of the scalar word `a` — the identity-coefficient
(`A₀`) action of a constant scalar leaf. -/
theorem operator_scalarControl_apply {M n k w steps : ℕ} [Fact M.Prime]
    {p a : Word} (hp : p.length ≤ w)
    (hc : Legal (scalarLimits n k w steps p hp) (scalarControl n p a))
    (t : ℕ) (y : Fin n → ZMod M) (j : Fin n) :
    operator (M := M) (scalarControl n p a) hc t y j
      = wordValZ M a * y j := by
  obtain ⟨hP, hb, hS⟩ := scalarControl_shape hp hc
  have hneB : NeZero (shape hc).b := ⟨by rw [hb]; norm_num⟩
  have hneP : NeZero (shape hc).P := ⟨by rw [hP]; norm_num⟩
  have h0P : ∀ x : Fin (shape hc).P, x = 0 := by
    intro x
    apply Fin.ext
    have hlt : x.val < 1 := hP ▸ x.isLt
    simp only [Fin.val_zero]
    omega
  have h0b : ∀ x : Fin (shape hc).b, x = 0 := by
    intro x
    apply Fin.ext
    have hlt : x.val < 1 := hb ▸ x.isLt
    simp only [Fin.val_zero]
    omega
  unfold operator
  rw [decodedOf_scalarControl hp hc]
  obtain ⟨⟨⟨pp, hh⟩, rr⟩, hj⟩ :=
    idx_surjective (Fin.cast (shape_volume hc).symm j)
  have hpp := h0P pp
  have hhh := h0b hh
  subst hpp; subst hhh
  rw [← hj, toFlat_idx, runPairs_singleton]
  simp only [ite_true, zero_add]
  have hFin : Fin.cast (shape_volume hc) (idx 0 0 rr) = j := by
    apply Fin.ext
    show (idx 0 0 rr).val = j.val
    exact congrArg Fin.val hj
  exact congrArg (wordValZ M a * ·) (congrArg y hFin)

#print axioms scalarControl_legal
#print axioms decodedOf_scalarControl
#print axioms operator_scalarControl_apply

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
