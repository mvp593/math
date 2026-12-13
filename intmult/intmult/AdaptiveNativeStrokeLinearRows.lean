/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScaleRows
import AdaptiveNativeStrokeScaleUse

namespace AdaptiveTape.StrokeMinor.LinearRows
open NativeSite.AstraMint NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

/-- A row of the dense inverse minor is a genuine closed bank task. No
oracle for a field multiplier, coefficient action, or running sum. -/
theorem weighted {I : Type} {R N m p len n : I → ℕ} [∀ i, NeZero (p i)]
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (hn : ∀ i, 0 < n i) (width : Dom R n)
    (coeff : ∀ i, Fin (n i) → ZMod (p i))
    (term : ∀ i, Fin (n i) → Fin (len i) → ZMod (p i)) (seed : ∀ i, Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => (List.ofFn (fun j => (tally (p i),tally (coeff i j).val,
        residueBuffer (term i j))),residueBuffer (seed i)))
      (fun i => residueBuffer (seed i + ∑ j, coeff i j • term i j)) := by
  apply ScaleUse.weighted_fast hp hodd hpm hm hlen hn width coeff term seed
  let J := BookSum.Index n (fun i => Fin (len i) → ZMod (p i))
  let fst := fun a : J => a.1
  exact ScaleRows.scaleBank (I := J) (R := R ∘ fst) (N := N ∘ fst) (m := m ∘ fst)
    (p := p ∘ fst) (len := len ∘ fst) (fun a => hp a.1) (fun a => hodd a.1)
    (fun a => hpm a.1) (hm.map fst) (fun a => hlen a.1)
    (fun a => coeff a.1 a.2.1) (fun a => term a.1 a.2.1) ((StrokeWordSum.pDomR hm hpm).map fst)

#print axioms weighted
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
