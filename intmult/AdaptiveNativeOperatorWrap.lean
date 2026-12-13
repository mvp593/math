/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathWrap
import AdaptiveNativePathSem

/-!
# The `wrapControl` flat operator is the cyclic predecessor

For `c = wrapControl l P b S` (the control whose factor list is
`clockWrapFactors (tally b)`, see `AdaptiveNativePathWrap`), the flat
operator `operator c hc t` of `AdaptiveNativePathSem` — applied to an
*arbitrary* `y : Fin l.n → ZMod M`, with no buffer/`Full x`
representability hypothesis — sends the coordinate addressed by the
`idx` triple `(p, h, r)` to the coordinate addressed by
`(p, clockPred h, r)`, the preceding digit cyclically.

The proof goes through the decoded factor list, not through a tick:
`decodedOf (wrapControl l P b S) hc` is exactly
`AdaptiveNativeClockWrap.clockWrap` over `ZMod M` (on legal factors
`decodeFactor` agrees with `decodeClockFactor`, and
`decode_clockWrapFactors_zmod` decodes the generated factors), and
then `runPairs_clockWrap_zero` is the cyclic predecessor.  Addressed
via the `idx` triple (`Fin.cast (shape_volume hc) (idx p h r)` is the
`Fin l.n` coordinate of the flat triple `(p, h, r)`).
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

variable {l : Limits} {P b S : ℕ} {M : ℕ} [Fact M.Prime]

/-- The `b`-component of the shape of the wrapped control is `b`:
the dimension tallies of `wrapControl l P b S` are
`tally P, tally b, tally S`. -/
theorem shape_wrapControl_b (hc : Legal l (wrapControl l P b S)) :
    (shape hc).b = b := by
  simp [shape, wrapControl]

/-- The dimension components of the wrapped control's shape are
`P, b, S` (the `P`/`S` parts are recorded for completeness). -/
theorem shape_wrapControl_P (hc : Legal l (wrapControl l P b S)) :
    (shape hc).P = P := by
  simp [shape, wrapControl]

theorem shape_wrapControl_S (hc : Legal l (wrapControl l P b S)) :
    (shape hc).S = S := by
  simp [shape, wrapControl]

/-- **Decoded factors of the wrapped control are the clock wrap.**
`decodedOf (wrapControl l P b S) hc` (i.e. `decodedFactors` of the
legal factors of the wrapped control, over `ZMod M`) is exactly
`AdaptiveNativeClockWrap.clockWrap` at digit radix `(shape hc).b`:
the input digits ascend and each is paired with its successor
cyclically, at coefficient `1`.  This is
`Action.decodedFactors_clockWrap` transported from an `Action`'s
attached factors to `legalFactors` of the control, via
`legalFactors_map_val` (the underlying factor list is
`clockWrapFactors (tally b)`) and `decodeFactor_eq_decodeClockFactor`. -/
theorem decodedOf_wrapControl_eq_clockWrap (hb : 0 < b)
    (hc : Legal l (wrapControl l P b S)) [NeZero (shape hc).b] :
    decodedOf (M := M) (wrapControl l P b S) hc
      = AdaptiveNativeClockWrap.clockWrap (K := ZMod M) (b := (shape hc).b) := by
  have hbshape : (shape hc).b = b := shape_wrapControl_b hc
  haveI : NeZero (shape hc).b := ⟨by rw [hbshape]; exact Nat.pos_iff_ne_zero.mp hb⟩
  have h1 : decodedFactors (M := M) (legalFactors (wrapControl l P b S) hc)
      = (legalFactors (wrapControl l P b S) hc).map
          (fun hf => decodeClockFactor (shape hc).hb (ZMod M) hf.1) := by
    unfold decodedFactors
    exact List.map_congr_left (fun hf _ => decodeFactor_eq_decodeClockFactor hf)
  have h2 : (legalFactors (wrapControl l P b S) hc).map
        (fun hf => decodeClockFactor (shape hc).hb (ZMod M) hf.1)
      = ((legalFactors (wrapControl l P b S) hc).map Subtype.val).map
          (decodeClockFactor (shape hc).hb (ZMod M)) := by
    rw [List.map_map]
    rfl
  rw [decodedOf, h1, h2, legalFactors_map_val]
  show (clockWrapFactors (tally b)).map
      (decodeClockFactor (shape hc).hb (ZMod M)) = _
  rw [show tally b = tally (shape hc).b from congrArg tally hbshape.symm]
  exact decode_clockWrapFactors_zmod

/-- **The `wrapControl` operator is the cyclic predecessor on an
arbitrary flat vector.**  For every `y : Fin l.n → ZMod M` (no
representability hypothesis: `y` need not be the flat read of any
`Full l x` buffer), every `t`, and every `idx` triple
`(p, h, r)` at the wrapped control's shape, the operator sends the
coordinate `(p, h, r)` to the coordinate `(p, clockPred h, r)` —
the preceding digit cyclically (`clockPred h = h - 1 mod b`, so
`h = 0` reads the last digit `b - 1`):
`operator … t y (cast (idx p h r)) = y (cast (idx p (clockPred h) r))`. -/
theorem operator_wrapControl_idx (hb : 0 < b)
    (hc : Legal l (wrapControl l P b S)) [NeZero (shape hc).b] (t : ℕ)
    (y : Fin l.n → ZMod M)
    (p : Fin (shape hc).P) (h : Fin (shape hc).b) (r : Fin (shape hc).S) :
    operator (M := M) (wrapControl l P b S) hc t y
        (Fin.cast (shape_volume hc) (idx p h r))
      = y (Fin.cast (shape_volume hc)
          (idx p (AdaptiveNativeClockWrap.clockPred h) r)) := by
  have hbshape : (shape hc).b = b := shape_wrapControl_b hc
  haveI : NeZero (shape hc).b := ⟨by rw [hbshape]; exact Nat.pos_iff_ne_zero.mp hb⟩
  have hcast : Fin.cast (shape_volume hc).symm
        (Fin.cast (shape_volume hc) (idx p h r)) = idx p h r := by simp
  unfold operator
  rw [hcast, decodedOf_wrapControl_eq_clockWrap hb hc, toFlat_idx,
    AdaptiveNativeClockWrap.runPairs_clockWrap_zero]
  rfl

/-- Pointwise form over all flat coordinates: at every
`j : Fin l.n`, decomposing `j` along the (shape-volume cast of the)
`idx` bijection, the wrapped operator reads `y` at the same triple
with the digit replaced by its cyclic predecessor.  Stated via
existence of the triple for `j`, with the value forced by
`operator_wrapControl_idx`. -/
theorem operator_wrapControl_apply (hb : 0 < b)
    (hc : Legal l (wrapControl l P b S)) [NeZero (shape hc).b] (t : ℕ)
    (y : Fin l.n → ZMod M) (j : Fin l.n) :
    ∃ (p : Fin (shape hc).P) (h : Fin (shape hc).b) (r : Fin (shape hc).S),
      j = Fin.cast (shape_volume hc) (idx p h r) ∧
      operator (M := M) (wrapControl l P b S) hc t y j
        = y (Fin.cast (shape_volume hc)
            (idx p (AdaptiveNativeClockWrap.clockPred h) r)) := by
  obtain ⟨⟨⟨p, h⟩, r⟩, hj⟩ :=
    idx_surjective (P := (shape hc).P) (b := (shape hc).b) (S := (shape hc).S)
      (Fin.cast (shape_volume hc).symm j)
  have hj' : idx p h r = Fin.cast (shape_volume hc).symm j := hj
  have hjj : j = Fin.cast (shape_volume hc) (idx p h r) := by
    rw [hj']
    simp
  refine ⟨p, h, r, hjj, ?_⟩
  rw [hjj]
  exact operator_wrapControl_idx hb hc t y p h r

#print axioms decodedOf_wrapControl_eq_clockWrap
#print axioms operator_wrapControl_idx
#print axioms operator_wrapControl_apply

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
