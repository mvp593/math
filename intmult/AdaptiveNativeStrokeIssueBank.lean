/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIssueList
import AdaptiveNativeStrokeRankedRows

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint NativeSite.AstraMint.StrokeMicro
noncomputable section
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 512
variable {I C : Type} [Codec C] {R N p k f m G S P V : I → ℕ}

/-- The physical issue bank with the three nested maps (branches, gates,
scans). Each charged expansion is shared with the original context and
the registers, and the bank retains the source ranks in destination order. -/
theorem issueBank {D U : I → Type} (l : ∀ i, List (D i)) (rank : ∀ i, D i → Tally)
    (code : ∀ i, D i → List (U i))
    (steps : ∀ i, U i → List (Scan (p i) (k i) (f i) (m i)))
    (slots : ∀ i, U i → List (Tally × Tally)) (ctx : I → C)
    (hp : ∀ i, 0 < P i) (pos : ∀ i, 0 < N i) (hm : ∀ i, 2 ≤ m i)
    (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i)
    (hv : ∀ i, P i * N i ≤ V i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m)
    (len : Dom R (fun i => (l i).length))
    (size : Dom (fun j : Sigma D => R j.1) (fun j => (code j.1 j.2).length))
    (span : Dom (fun j : Sigma U => R j.1) (fun j => (steps j.1 j.2).length))
    (hc : Fits R V ctx)
    (tags : Fits (fun j : Sigma D => R j.1) (fun j => V j.1) (fun j => rank j.1 j.2))
    (ht : Fits (fun j : Sigma U => R j.1) (fun j => V j.1) (fun j => slots j.1 j.2)) :
    Fast R V (fun i => ((ctx i,registers (P i) (N i) (f i) (G i) (S i)),
      (l i).map (fun d => (rank i d,(code i d).map (fun a => (slots i a,(steps i a).map encode))))))
      (fun i => (l i).map (fun d => (rank i d,(code i d).map (fun a => ((ctx i,slots i a),
        (steps i a).map (decoded (P i) (N i) (G i) (S i))))))) := by
  let proj : (Σ j : Sigma D, U j.1) → Sigma U := fun j => ⟨j.1.1,j.2⟩
  have reg := ((Fast.easy (registers_fits R hp pos hm cap) Easy.identity).enlarge hv).start
  have row := issueList (I := Sigma D) (D := fun j => U j.1)
    (fun j => code j.1 j.2) (fun j => steps j.1) (fun j => slots j.1) (fun j => ctx j.1)
    (fun j => hp j.1) (fun j => pos j.1) (fun j => hm j.1) (fun j => cap j.1)
    (fun j => hv j.1) (hw.map Sigma.fst) (hd.map Sigma.fst) size (span.map proj)
    (hc.pull Sigma.fst) (ht.pull proj)
  exact Fast.rankedRows l rank
    (fun i d => (code i d).map (fun a => (slots i a,(steps i a).map encode)))
    (fun i d => (code i d).map (fun a => ((ctx i,slots i a),
      (steps i a).map (decoded (P i) (N i) (G i) (S i))))) len (hc.pair reg) tags row

#print axioms issueBank
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
