/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDenseDot
import AdaptiveNativeStrokeSharedRows

namespace AdaptiveTape.StrokeMinor.LinearRows
open NativeSite.AstraMint NativeLiveFrame.Radices NativeLabelWire
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

theorem denseMatrix {I : Type} {R N m p len n : I → ℕ} [∀ i, NeZero (p i)] {D : I → Type}
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (hn : ∀ i, 0 < n i) (width : Dom R n)
    (rows : ∀ i, List (D i)) (height : Dom R (fun i => (rows i).length))
    (coeff : ∀ i, D i → Fin (n i) → ZMod (p i)) (term : ∀ i, Fin (n i) → Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => (List.ofFn (fun j => residueBuffer (term i j)),
      (rows i).map fun d => List.ofFn (fun j => (tally (p i),tally (coeff i d j).val))))
      (fun i => (rows i).map fun d => residueBuffer (∑ j, coeff i d j • term i j)) := by
  have fit := (denseDot hp hodd hpm hm hlen hn width (fun _ _ => 0) term).start.easy Easy.snd
  refine Fast.sharedRows rows (fun i d => List.ofFn fun j => (tally (p i),tally (coeff i d j).val))
    (fun i d => residueBuffer (∑ j, coeff i d j • term i j)) height fit ?_
  have step := denseDot (I := Sigma D) (p := fun u => p u.1) (N := fun u => N u.1)
    (len := fun u => len u.1) (fun u => hp u.1) (fun u => hodd u.1) (fun u => hpm u.1)
    (hm.map Sigma.fst) (fun u => hlen u.1) (fun u => hn u.1) (width.map Sigma.fst)
    (fun u => coeff u.1 u.2) (fun u => term u.1)
  have flip : Easy (fun q : Banks × Factors => (q.2,q.1)) := by fun_prop
  exact (Fast.easy ((step.start.easy Easy.snd).pair (step.start.easy Easy.fst)) flip).thenDo step

#print axioms denseMatrix
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
