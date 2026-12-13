/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativeActionWrap

/-!
# Path wrap: the wrapped clock tick at the `Path` ABI

Given `l : Limits` and positive `P b S` with `P * b * S = l.n`,
`b ≤ l.b`, `b ≤ l.steps`, `1 ≤ l.w`, the wrapped clock action is the
`Legal l` control whose factor list is generated from the compact
`(tally b, l.p)` — never from the large spectators `P, S` — by
`clockWrapFactors`, and whose dimension tallies are `tally P, tally b,
tally S`.  For every `Full l x` and prime `M = value l.p`, its tick
(`tick (wrapControl …, x)`) reads at word coordinate `t < l.k`,
output digit `h`, prefix `p`, suffix `r` exactly the source word at
the predecessor digit `clockPred h` (`Action.dstBank_out_clockWrap`).

The factor list is `Poly`-generated from `tally b` alone
(`poly_clockWrapFactors`); the full control is `Poly`-generated from
the compact pair `(tally b, l.p)` (`wrapControl_poly`).  No cost is
charged as a polynomial in the spectator volume `P * S`.

Note: `import AdaptiveNativeWrapMint` cannot coexist in one
environment with `import AdaptiveNativePathABI`: both declare
`AdaptiveTape.NativePairLoop.meter_mono` (canonical `WrapMint` vs.
canonical `PairRoute` transitively imported by `PathABI` via
`FlatRun`), and Lean rejects the second import in either order
(see `check.log`, `testimport.log`).  This file therefore imports
only `ActionWrap` (which transitively gives `PairFactors`), and
reproduces the mint's content directly: `poly_clockWrapFactors`
generates the factors on the `b`-tally alone, at cost depending only
on `b` (the same statement as `wrapMint_bounded`'s generation
stage, without tape clocks).  The exact gap is the missing import
line for `AdaptiveNativeWrapMint`, blocked by the declared-name
clash above, and the absence of a `BoundedTask`/`BoundedFits` clock
statement (only `Poly` generation is claimed).
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open NativeTileSizes

noncomputable section

/-- The wrapped clock control for dimensions `P, b, S` over the prime
word `l.p`: factors `clockWrapFactors (tally b)`, prime word `l.p`,
dimension tallies `tally P, tally b, tally S`. -/
def wrapControl (l : Limits) (P b S : ℕ) : Control :=
  (clockWrapFactors (tally b), l.p, tally P, tally b, tally S)

/-- Every factor of the wrapped clock list is legal for the shape
`⟨P, b, S, l.k, l.w, hb, hS⟩` (which matches `shape` of the legal
control below): coefficient word `wordOne` (length `1 ≤ l.w`), input
digit `< b`, output digit `< b`. -/
theorem wrapFactors_legal (l : Limits) (P b S : ℕ) (hb : 0 < b) (hS : 0 < S)
    (hw : 1 ≤ l.w) :
    ∀ f ∈ clockWrapFactors (tally b),
      legal ⟨P, b, S, l.k, l.w, hb, hS⟩ f :=
  fun f hf =>
    clockWrapFactors_legal hb ⟨P, b, S, l.k, l.w, hb, hS⟩ rfl
      (by simpa [wordOne_length] using hw) f hf

/-- The wrapped clock control is `Legal l` under the stated hypotheses:
positive `P b S` with `P * b * S = l.n`, `b ≤ l.b`, `b ≤ l.steps`,
`1 ≤ l.w`. -/
theorem wrapControl_legal (l : Limits) {P b S : ℕ}
    (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hble : b ≤ l.b) (hsteps : b ≤ l.steps)
    (hw : 1 ≤ l.w) :
    Legal l (wrapControl l P b S) := by
  have hlen : (clockWrapFactors (tally b)).length = b :=
    clockWrapFactors_length hb
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [wrapControl] using hP
  · simpa [wrapControl] using hb
  · simpa [wrapControl] using hS
  · simpa [wrapControl] using hvol
  · simpa [wrapControl] using hble
  · simp only [wrapControl]
    omega
  · intro f hf
    have hleg := wrapFactors_legal l P b S hb hS hw f hf
    simpa [wrapControl, legal] using hleg

/-- The wrapped clock is a `Request`: the legal control together with
any `Full l x`. -/
def wrapRequest (l : Limits) {P b S : ℕ}
    (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hble : b ≤ l.b) (hsteps : b ≤ l.steps)
    (hw : 1 ≤ l.w) (x : Buffer) (hx : Full l x) : Request :=
  ⟨(l, wrapControl l P b S, x),
    wrapControl_legal l hP hb hS hvol hble hsteps hw, hx⟩

/-- The wrapped clock's underlying `Action` has shape `(P, b, S, l.k,
l.w)` and the clock-wrap factor list on `tally b`. -/
theorem wrap_shape_factors (l : Limits) {P b S : ℕ}
    (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hble : b ≤ l.b) (hsteps : b ≤ l.steps)
    (hw : 1 ≤ l.w) (x : Buffer) (hx : Full l x) :
    (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i
        = ⟨P, b, S, l.k, l.w, hb, hS⟩ ∧
      (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).fs
        = clockWrapFactors
            (tally
              (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b) := by
  have htally : (tally P).length = P ∧ (tally b).length = b ∧ (tally S).length = S :=
    ⟨by simp [tally], by simp [tally], by simp [tally]⟩
  refine ⟨?_, ?_⟩
  · show shape (wrapControl_legal l hP hb hS hvol hble hsteps hw) = _
    unfold shape
    simp [wrapControl, htally]
  · show clockWrapFactors (tally b) = _
    simp [action, wrapRequest, wrapControl, shape]

/-- **Exact flat tick reading of the wrapped clock.**  For the legal
wrapped control above, any `Full l x`, prime `M = value l.p`, word
coordinate `t < l.k`, prefix `p`, output digit `h`, suffix `r`: the
`t`-th word of `tick (wrapControl …, x)` at flat ordinal
`(p*b + h)*S + r`, read over `ZMod M`, equals the source word of `x`
at output digit `clockPred h` (same `p`, `t`, `r`).  This is
`Action.dstBank_out_clockWrap` transported along `tick_eq`. -/
theorem wrap_tick_read (l : Limits) {P b S : ℕ} [NeZero b]
    (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hble : b ≤ l.b) (hsteps : b ≤ l.steps)
    (hw : 1 ≤ l.w) (x : Buffer) (hx : Full l x)
    {M : ℕ} [Fact M.Prime] (hval : OAI.Computability.IntegerMultiplication.Bits.value l.p = M)
    {t : ℕ} (ht : t < l.k) (p : Fin P) (h : Fin b) (r : Fin S) :
    @AdaptiveNativePairedValue.dstBank M P b S (tick (wrapControl l P b S, x)) t p h r =
      @AdaptiveNativePairedValue.srcBank M P b S x t p
        (AdaptiveNativeClockWrap.clockPred h) r := by
  have hshape := (wrap_shape_factors l hP hb hS hvol hble hsteps hw x hx).1
  have hp_eq : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.P = P := by
    rw [hshape]
  have hb_eq : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b = b := by
    rw [hshape]
  have hS_eq : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.S = S := by
    rw [hshape]
  have hk_eq : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.k = l.k := by
    rw [hshape]
  haveI : NeZero (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b :=
    ⟨by rw [hb_eq]; exact Nat.pos_iff_ne_zero.mp hb⟩
  have hfs : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).fs
      = clockWrapFactors
          (tally (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b) := by
    rw [hb_eq]
    rfl
  have hval' : OAI.Computability.IntegerMultiplication.Bits.value
      (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).p = M := hval
  have ht' : t < (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.k := by
    rw [hk_eq]; exact ht
  have hread := (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).dstBank_out_clockWrap
    hval' hfs ht'
    (⟨p.val, by rw [hp_eq]; exact p.isLt⟩ : Fin (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.P)
    (⟨h.val, by rw [hb_eq]; exact h.isLt⟩ : Fin (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b)
    (⟨r.val, by rw [hS_eq]; exact r.isLt⟩ : Fin (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.S)
  have htick := tick_eq (wrapRequest l hP hb hS hvol hble hsteps hw x hx)
  have hsrc : (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).src = x := rfl
  rw [show tick (wrapControl l P b S, x)
      = (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).out from htick]
  rw [hsrc] at hread
  simp only [AdaptiveNativePairedValue.dstBank, AdaptiveNativePairedValue.srcBank,
    AdaptiveNativeDigitOrdinal.idx_val, hp_eq, hb_eq, hS_eq] at hread ⊢
  have hcp : (AdaptiveNativeClockWrap.clockPred (⟨h.val, by rw [hb_eq]; exact h.isLt⟩ : Fin (action (wrapRequest l hP hb hS hvol hble hsteps hw x hx)).i.b)).val
      = (AdaptiveNativeClockWrap.clockPred h).val := by
    simp only [AdaptiveNativeClockWrap.clockPred_val]
    rw [hb_eq]
  simpa [hcp] using hread

/-- **Generation from the compact pair only.**  The wrapped clock
control is `Poly`-generated from the compact input `(tally b, l.p)`:
the factor list comes from `clockWrapFactors` applied to `tally b`
(`poly_clockWrapFactors`) and the dimension tallies are `tally P,
tally b, tally S`.  The input size is `O(size (tally b) + size l.p)`,
independent of the spectator volume `P * S` except for the explicit
dimension tallies `tally P, tally S` which are part of the control
header — not a polynomial cost in `P * S`. -/
theorem wrapControl_poly (l : Limits) (P b S : ℕ) :
    Poly (fun q : Tally × Word =>
      (clockWrapFactors q.1, q.2, tally P, q.1, tally S)) := by
  have h1 : Poly (fun q : Tally × Word => clockWrapFactors q.1) :=
    OAI.Computability.IntegerMultiplication.Code.Poly.compose
      Easy.fst.poly poly_clockWrapFactors
  have h2 : Poly (fun q : Tally × Word => q.2) := Easy.snd.poly
  have h3 : Poly (fun q : Tally × Word => q.1) := Easy.fst.poly
  have h4 : Poly (fun q : Tally × Word => tally P) :=
    OAI.Computability.IntegerMultiplication.Code.Poly.const (tally P)
  have h5 : Poly (fun q : Tally × Word => tally S) :=
    OAI.Computability.IntegerMultiplication.Code.Poly.const (tally S)
  exact OAI.Computability.IntegerMultiplication.Code.Poly.pair h1
    (OAI.Computability.IntegerMultiplication.Code.Poly.pair h2
      (OAI.Computability.IntegerMultiplication.Code.Poly.pair h4
        (OAI.Computability.IntegerMultiplication.Code.Poly.pair h3 h5)))

/-- The compact generation, stated on the control itself:
`wrapControl l P b S` is the `Poly` image of `(tally b, l.p)`. -/
theorem wrapControl_eq_poly_image (l : Limits) (P b S : ℕ) :
    wrapControl l P b S
      = (fun q : Tally × Word =>
          (clockWrapFactors q.1, q.2, tally P, q.1, tally S)) (tally b, l.p) :=
  rfl

#print axioms wrapControl_legal
#print axioms wrap_tick_read
#print axioms wrapControl_poly
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
