/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDenseRead
import AdaptiveNativeDenseJoint
import AdaptiveNativeDenseLookup
import AdaptiveNativeAstraMintAtlas

/-!
# Dense phase block (`denseRow`) on the native tape

Chapters 03–04 of `intmult-handoff/completion-proof` fix the dense
joint phase block: the joint index ranges over `Fin (b * d)` with
`d = phaseRadixAt p b`, the block is diagonal in the first clock
(`finProdFinEquiv`), and its entries are the words stored in the dense
tensor.  This file assembles that block as a polynomial tape operation:

* `denseInnerT` unpacks a joint input `(context, q, h)` with
  `jointT` (`AdaptiveNativeDenseJoint`), reads the emitted tensor word
  with `wordLookupT` (`AdaptiveNativeDenseLookup`) on the diagonal
  clock, and returns `[]` off it (`bif`);
* `denseRow f (pt, bt)` returns `(phaseTally (pt, bt), table)` where
  the table is gathered by `tabulate2T` (`AdaptiveNativeRowTab`,
  transitively imported) over the joint range given by
  `mulTally (bt, phaseTally (pt, bt))`, at context
  `(f (pt, bt), phaseTally (pt, bt))`.

`denseRow_poly` is inherited from `Poly f`.  `denseRow_tally` states
that on `(tally p, tally b)` for prime `p` and positive `b`, when
`f (tally p, tally b) = tensor p b hb`, the result is exactly
`NativeSite.AstraMint.phaseRow hp hb`; the entrywise step is
`phaseOnlyWordMatrix_phaseWords_tensor_lookup`
(`AdaptiveNativeDenseRead`).

No downstream or WalshVisit imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLarge AdaptiveTape.NativePrice
open AdaptiveTape.NativeSite AdaptiveTape.NativePairLoop.Path

open AdaptiveTape.NativeSite in
/-- The dense inner entry: joint-unpack `(q, h)` against the phase
radix `d` in the context `(data, d)`, look the tensor word up on the
diagonal clock, and return `[]` off it. -/
def denseInnerT :
    (List (List (List Word)) × Tally) × Tally × Tally → Word :=
  fun s =>
    bif (jointT (s.1.2, s.2.1, s.2.2)).1 then
      wordLookupT (s.1.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.2.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.2.2)
    else []

/-- **`denseInnerT` is `Poly`**: the joint unpacking is `jointT_poly`
composed with projections, the readback is `wordLookupT_poly`
composed with the projections emitted by `jointT`, and the off-clock
branch is the constant `[]`; combine with `Poly.choose`. -/
theorem denseInnerT_poly : Poly denseInnerT := by
  have hjtprep : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
      (s.1.2, s.2.1, s.2.2)) := by fun_prop
  have hjt : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
      jointT (s.1.2, s.2.1, s.2.2)) :=
    hjtprep.compose jointT_poly
  have hbool : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
      (jointT (s.1.2, s.2.1, s.2.2)).1) :=
    hjt.fstCompose
  have hlookup : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
      wordLookupT (s.1.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.2.1,
        (jointT (s.1.2, s.2.1, s.2.2)).2.2.2)) := by
    have hprep : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
        (s.1.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.2.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.2.2)) :=
      (by fun_prop : Poly (fun s : (List (List (List Word)) × Tally) × Tally × Tally =>
        s.1.1)).pair
        (hjt.sndCompose.fstCompose.pair
          (hjt.sndCompose.sndCompose.fstCompose.pair
            hjt.sndCompose.sndCompose.sndCompose))
    exact hprep.compose wordLookupT_poly
  have heq : denseInnerT = (fun s :
        (List (List (List Word)) × Tally) × Tally × Tally =>
      bif (jointT (s.1.2, s.2.1, s.2.2)).1 then
        wordLookupT (s.1.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.2.1,
          (jointT (s.1.2, s.2.1, s.2.2)).2.2.2)
      else []) := rfl
  rw [heq]
  exact Poly.choose hbool hlookup (by fun_prop)

/-- **The dense phase row**: from `(pt, bt)` and the dense tensor
generator `f`, return the phase tally and the `b * d`-joint table
(`d = phaseTally (pt, bt)`) of tensor words, gathered by
`tabulate2T` over `denseInnerT` at the context `(f (pt, bt), d)`. -/
def denseRow (f : Tally × Tally → List (List (List Word)))
    (q : Tally × Tally) : AdaptiveTape.NativeSite.AstraMint.PhaseRow :=
  (phaseTally q,
    tabulate2T denseInnerT
      ((f q, phaseTally q), mulTally (q.2, phaseTally q),
        mulTally (q.2, phaseTally q)))

/-- **`denseRow` is `Poly`** given `Poly f`: pair `phaseTally_poly`
with `tabulate2T_poly denseInnerT_poly` after preparing the context
`(f q, phaseTally q)` and the joint bound
`mulTally (bt, phaseTally q)` (`mulTally_poly`). -/
theorem denseRow_poly {f : Tally × Tally → List (List (List Word))}
    (hf : Poly f) : Poly (denseRow f) := by
  have hd : Poly phaseTally := phaseTally_poly
  have hN : Poly (fun q : Tally × Tally => mulTally (q.2, phaseTally q)) :=
    ((by fun_prop : Poly (fun q : Tally × Tally => q.2)).pair hd).compose
      mulTally_poly
  have hctx : Poly (fun q : Tally × Tally =>
      ((f q, phaseTally q) : List (List (List Word)) × Tally)) :=
    hf.pair hd
  have htable : Poly (fun q : Tally × Tally =>
      tabulate2T denseInnerT
        ((f q, phaseTally q), mulTally (q.2, phaseTally q),
          mulTally (q.2, phaseTally q))) :=
    (hctx.pair (hN.pair hN)).compose (tabulate2T_poly denseInnerT_poly)
  have heq : denseRow f = (fun q : Tally × Tally =>
      (phaseTally q,
        tabulate2T denseInnerT
          ((f q, phaseTally q), mulTally (q.2, phaseTally q),
            mulTally (q.2, phaseTally q)))) := rfl
  rw [heq]
  exact hd.pair htable

/-- **`denseRow` on tallies is the AstraMint phase row**: for prime
`p`, positive `b`, and `f (tally p, tally b) = tensor p b hb`,
`denseRow f (tally p, tally b)` equals
`NativeSite.AstraMint.phaseRow hp hb`.  Entrywise this is
`phaseOnlyWordMatrix_phaseWords_tensor_lookup` at
`lookup := wordLookupT`, whose readback hypothesis is
`wordLookupT_readback` on the nested `List.ofFn` tensor. -/
theorem denseRow_tally {p b : ℕ} [Fact p.Prime] [NeZero p] [NeZero b]
    (hp : p.Prime) (hb : 0 < b)
    {f : Tally × Tally → List (List (List Word))}
    (hf : f (tally p, tally b) = tensor p b hb) :
    denseRow f (tally p, tally b) =
      AdaptiveTape.NativeSite.AstraMint.phaseRow hp hb := by
  have hdpos : 0 < phaseRadixAt p b := phaseRadixAt_pos hp hb
  have hd : phaseTally (tally p, tally b) = tally (phaseRadixAt p b) :=
    phaseTally_tally hp hb
  have hN : mulTally ((tally p, tally b).2, tally (phaseRadixAt p b)) =
      tally (b * phaseRadixAt p b) := by
    simp [mulTally_tally]
  have hlook : ∀ (i : Fin b) (j' j : Fin (phaseRadixAt p b)),
      wordLookupT (tensor p b hb, tally i.val, tally j'.val, tally j.val)
        = zmodWord (phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val j' j) := by
    intro i j' j
    exact wordLookupT_readback
      (fun i' j'' k' => zmodWord
        (phaseMatrix (p := p) (strippedRadix_pos hp hb) i'.val j'' k')) i j' j
  have hrow : AdaptiveTape.NativeSite.AstraMint.phaseRow hp hb =
      (tally (phaseRadixAt p b),
        List.ofFn (fun Q : Fin (b * phaseRadixAt p b) =>
          List.ofFn (fun H : Fin (b * phaseRadixAt p b) =>
            phaseOnlyWordMatrix
              (phaseWords (fun i : Fin b =>
                phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val)) Q H))) := rfl
  rw [hrow]
  unfold denseRow
  rw [hd, hf, hN, tabulate2T_tally]
  congr 1
  congr 1
  funext Q
  congr 1
  funext H
  have hj := jointT_tally hb hdpos Q H
  have hentry := phaseOnlyWordMatrix_phaseWords_tensor_lookup hp hb
    wordLookupT hlook Q H
  show denseInnerT ((tensor p b hb, tally (phaseRadixAt p b)),
      tally Q.val, tally H.val) = _
  unfold denseInnerT
  rw [hj]
  exact hentry.symm

#print axioms denseInnerT_poly
#print axioms denseRow_poly
#print axioms denseRow_tally

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
