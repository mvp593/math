/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookSum
import AdaptiveNativeStrokeWordSum

/-! Coefficient-weighted bank sum (chapters 03-04): per-term scalar
evaluator composed with `StrokeWordSum.addBank` and `BookSum.fast`.
All parameters vary; no hardcoded `m`/`p`. -/
namespace AdaptiveTape.StrokeMinor.ScaleUse
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.BookSum
open AdaptiveTape.NativeLiveFrame.Radices

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {I : Type} {R N m p len n : I → ℕ} [∀ i, NeZero (p i)]
  (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
  (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
  (hn : ∀ i, 0 < n i) (width : Dom R n)
  (coeff : ∀ i, Fin (n i) → ZMod (p i))
  (bankTerm : ∀ i, Fin (n i) → Fin (len i) → ZMod (p i)) (seedBank : ∀ i, Fin (len i) → ZMod (p i))

include hp hodd hpm hm hlen in
/-- One-step weighted accumulation on `BookSum.Index` contexts: the
abstract scalar evaluator turns `(tally p, tally coeff.val,
residueBuffer term)` into `residueBuffer (coeff • term)`, and
`StrokeWordSum.addBank` adds it to the kept accumulator bank. -/
theorem step_weighted
    (hscale : Fast (fun a : BookSum.Index n (fun i => Fin (len i) → ZMod (p i)) => R a.1)
      (fun a => N a.1)
      (fun a => (tally (p a.1), tally ((coeff a.1 a.2.1).val), residueBuffer (bankTerm a.1 a.2.1)))
      (fun a => residueBuffer (coeff a.1 a.2.1 • bankTerm a.1 a.2.1))) :
    Fast (fun a : BookSum.Index n (fun i => Fin (len i) → ZMod (p i)) => R a.1)
      (fun a => N a.1)
      (fun a => ((tally (p a.1), tally ((coeff a.1 a.2.1).val), residueBuffer (bankTerm a.1 a.2.1)),
        residueBuffer a.2.2))
      (fun a => residueBuffer (a.2.2 + coeff a.1 a.2.1 • bankTerm a.1 a.2.1)) := by
  have hadd := StrokeWordSum.addBank (I := BookSum.Index n
      (fun i => Fin (len i) → ZMod (p i)))
    (R := fun a => R a.1) (N := fun a => N a.1) (m := fun a => m a.1)
    (p := fun a => p a.1) (len := fun a => len a.1)
    (fun a => hp a.1) (fun a => hodd a.1) (fun a => hpm a.1)
    (hm.map (fun a : BookSum.Index n (fun i => Fin (len i) → ZMod (p i)) => a.1))
    (fun a => hlen a.1)
    (fun a => a.2.2) (fun a => coeff a.1 a.2.1 • bankTerm a.1 a.2.1)
  have fitsIn : Fits (fun a : BookSum.Index n (fun i => Fin (len i) → ZMod (p i)) => R a.1)
      (fun a => N a.1)
      (fun a => ((tally (p a.1), tally ((coeff a.1 a.2.1).val), residueBuffer (bankTerm a.1 a.2.1)),
        residueBuffer a.2.2)) :=
    hscale.start.pair (hadd.start.easy Easy.snd.fstCompose)
  have tallyF := Fast.easy fitsIn Easy.fst.fstCompose
  have accF := Fast.easy fitsIn Easy.snd
  have scaledF := (Fast.easy fitsIn Easy.fst).thenDo hscale
  exact (tallyF.pair (accF.pair scaledF)).thenDo hadd

include hp hodd hpm hm hlen hn width in
/-- **Weighted bank sum.** From the per-term headers, coefficients and
term banks, plus the initial seed bank, `Fast R N` computes
`residueBuffer (seed + Σ j, coeff j • term j)`. -/
theorem weighted_fast
    (hscale : Fast (fun a : BookSum.Index n (fun i => Fin (len i) → ZMod (p i)) => R a.1)
      (fun a => N a.1)
      (fun a => (tally (p a.1), tally ((coeff a.1 a.2.1).val), residueBuffer (bankTerm a.1 a.2.1)))
      (fun a => residueBuffer (coeff a.1 a.2.1 • bankTerm a.1 a.2.1))) :
    Fast R N
      (fun i => (List.ofFn (fun j => (tally (p i), tally ((coeff i j).val),
        residueBuffer (bankTerm i j))), residueBuffer (seedBank i)))
      (fun i => residueBuffer (seedBank i + ∑ j, coeff i j • bankTerm i j)) :=
  BookSum.fast hn
    (fun i j => (tally (p i), tally ((coeff i j).val), residueBuffer (bankTerm i j)))
    (fun _ s => residueBuffer s)
    (fun i j => coeff i j • bankTerm i j)
    seedBank width
    (step_weighted hp hodd hpm hm hlen coeff bankTerm hscale)

#print axioms step_weighted
#print axioms weighted_fast
end
end AdaptiveTape.StrokeMinor.ScaleUse
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
