/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeKeyList
import AdaptiveNativeStrokeTaggedCall

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint NativeSite.AstraMint.StrokeMicro
noncomputable section
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 512
variable {I C A : Type} [Codec C] {R N p k f m G S P V : I → ℕ}

/-- The physical issue ABI, computed by two consecutive shared-header maps.
The two maps are over the actual list of instructions and over the actual
scan list of each instruction. Neither map is over a supplied code book. -/
theorem issueList {D : I → Type} (l : ∀ i, List (D i))
    (steps : ∀ i, D i → List (Scan (p i) (k i) (f i) (m i)))
    (slots : ∀ i, D i → List (Tally × Tally)) (ctx : I → C)
    (hp : ∀ i, 0 < P i) (pos : ∀ i, 0 < N i) (hm : ∀ i, 2 ≤ m i)
    (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i)
    (hv : ∀ i, P i * N i ≤ V i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m)
    (len : Dom R (fun i => (l i).length))
    (span : Dom (fun j : Sigma D => R j.1) (fun j => (steps j.1 j.2).length))
    (hc : Fits R V ctx)
    (ht : Fits (fun j : Sigma D => R j.1) (fun j => V j.1) (fun j => slots j.1 j.2)) :
    Fast R V (fun i => ((ctx i,registers (P i) (N i) (f i) (G i) (S i)),
      (l i).map (fun a => (slots i a,(steps i a).map encode))))
      (fun i => (l i).map (fun a => ((ctx i,slots i a),
        (steps i a).map (decoded (P i) (N i) (G i) (S i))))) := by
  have reg := registers_fits R hp pos hm cap
  have regV := (Fast.easy reg Easy.identity).enlarge hv
  have scan := keyList (fun j : Sigma D => steps j.1 j.2) (fun j => hp j.1)
    (fun j => pos j.1) (fun j => hm j.1) (fun j => cap j.1)
    (hw.map Sigma.fst) (hd.map Sigma.fst) span
  have lifted := scan.enlarge (M := fun j => V j.1) (fun j => hv j.1)
  have run := lifted.issueTag (hc.pull Sigma.fst) ht
  exact Fast.sharedRows l (fun i a => (slots i a,(steps i a).map encode))
    (fun i a => ((ctx i,slots i a),(steps i a).map (decoded (P i) (N i) (G i) (S i))))
    len (hc.pair regV.start) run

#print axioms issueList
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
