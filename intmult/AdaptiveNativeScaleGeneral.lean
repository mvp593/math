/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeTermScale

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

/-- **Generalized scalar legality** for an arbitrary `l : Limits` (not the
fixed `scalarLimits`): the single-factor control
`scalarControl l.n l.p a` is legal under `l` whenever `0 < l.n`,
`1 ≤ l.b`, `1 ≤ l.steps`, and the coefficient word fits `l.w`.
Here `l.hp : l.p.length ≤ l.w` supplies the prime word and its width. -/
theorem scalarControl_legal_gen {l : Limits} {a : Word}
    (ha : a.length ≤ l.w) (hn : 0 < l.n) (hb : 1 ≤ l.b) (hsteps : 1 ≤ l.steps) :
    Legal l (scalarControl l.n l.p a) := by
  constructor
  · rfl
  · simp [scalarControl, tally_length]
  · simp [scalarControl, tally_length]
  · simp [scalarControl, tally_length, hn]
  · simp [scalarControl, tally_length]
  · simp [scalarControl, tally_length, hb]
  · simp [scalarControl, tally_length, hsteps]
  · intro f hf
    simp only [scalarControl, List.mem_singleton] at hf
    subst hf
    refine ⟨ha, ?_, ?_⟩ <;> simp [scalarFactor, scalarControl, tally_length]

/-- Variant of `scalarControl_legal_gen` with the scalar parameters `n, p`
kept explicit, subject only to `n = l.n` and `p = l.p`. -/
theorem scalarControl_legal_gen' {l : Limits} {n : ℕ} {p a : Word}
    (hn_eq : n = l.n) (hp_eq : p = l.p)
    (ha : a.length ≤ l.w) (hn : 0 < l.n) (hb : 1 ≤ l.b) (hsteps : 1 ≤ l.steps) :
    Legal l (scalarControl n p a) := by
  subst hn_eq
  subst hp_eq
  exact scalarControl_legal_gen ha hn hb hsteps

/-- The shape of `scalarControl n p a` under any legal `l` has prefix `1`,
digit radix `1`, and suffix `n`. -/
theorem scalarControl_shape_gen {l : Limits} {n : ℕ} {p a : Word}
    (hc : Legal l (scalarControl n p a)) :
    (shape hc).P = 1 ∧ (shape hc).b = 1 ∧ (shape hc).S = n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [shape, scalarControl, tally_length]

/-- Decoding the scalar control over `ZMod M` under any legal `l` gives the
single enabled pair `((0, 0), wordValZ M a)`. -/
theorem decodedOf_scalarControl_gen {M : ℕ} [Fact M.Prime] {l : Limits}
    {n : ℕ} {p a : Word} (hc : Legal l (scalarControl n p a))
    [NeZero (shape hc).b] :
    decodedOf (M := M) (scalarControl n p a) hc
      = [(0, 0, wordValZ M a)] := by
  have h0 : ∀ x : Fin (shape hc).b, x = 0 := by
    intro x
    apply Fin.ext
    have hb := (scalarControl_shape_gen hc).2.1
    have hlt : x.val < 1 := hb ▸ x.isLt
    simp only [Fin.val_zero]
    omega
  simp only [decodedOf, legalFactors, scalarControl, scalarFactor,
    decodedFactors, decodeFactor, tally_length, List.map_cons, List.map_nil,
    List.attach_cons, List.map_singleton]
  refine congrArg (· :: []) ?_
  refine Prod.ext (Fin.ext ?s) (Prod.ext (Fin.ext ?t) rfl) <;> simp

/-- **Generalized scalar (`A₀`) term semantics** for arbitrary `l : Limits`:
given any legality proof `hc : Legal l (scalarControl n p a)`, the flat
operator at any word coordinate `t` acts on every coordinate `j : Fin l.n`
by pointwise multiplication by `wordValZ M a`. No fixed `scalarLimits`,
nor explicit bounds on `l`, are needed once `hc` is given. -/
theorem operator_scalarControl_apply_gen {M : ℕ} [Fact M.Prime] {l : Limits}
    {n : ℕ} {p a : Word} (hc : Legal l (scalarControl n p a))
    (t : ℕ) (y : Fin l.n → ZMod M) (j : Fin l.n) :
    operator (M := M) (scalarControl n p a) hc t y j
      = wordValZ M a * y j := by
  obtain ⟨hP, hb, hS⟩ := scalarControl_shape_gen hc
  haveI : NeZero (shape hc).b := ⟨by rw [hb]; norm_num⟩
  haveI : NeZero (shape hc).P := ⟨by rw [hP]; norm_num⟩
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
  rw [decodedOf_scalarControl_gen hc]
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

/-- **Arbitrary-limits scalar semantics from bounds**: for any `l : Limits`
with `0 < l.n`, `1 ≤ l.b`, `1 ≤ l.steps`, and `a.length ≤ l.w`, the flat
operator of `scalarControl l.n l.p a` (legal by `scalarControl_legal_gen`)
acts on every `j : Fin l.n` by multiplication by `wordValZ M a`. -/
theorem operator_scalarControl_apply_of_limits {M : ℕ} [Fact M.Prime]
    {l : Limits} {a : Word}
    (ha : a.length ≤ l.w) (hn : 0 < l.n) (hb : 1 ≤ l.b) (hsteps : 1 ≤ l.steps)
    (t : ℕ) (y : Fin l.n → ZMod M) (j : Fin l.n) :
    operator (M := M) (scalarControl l.n l.p a)
        (scalarControl_legal_gen ha hn hb hsteps) t y j
      = wordValZ M a * y j :=
  operator_scalarControl_apply_gen
    (scalarControl_legal_gen ha hn hb hsteps) t y j

#print axioms scalarControl_legal_gen
#print axioms scalarControl_legal_gen'
#print axioms scalarControl_shape_gen
#print axioms decodedOf_scalarControl_gen
#print axioms operator_scalarControl_apply_gen
#print axioms operator_scalarControl_apply_of_limits

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
