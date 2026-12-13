/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedFoldSemantics

/-! A reusable structural invariant for the actual generated-weight bank
fold. Under the same three magnitude inequalities consumed by the signed
update, every prefix preserves canonical signed representation. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def generatedLagrangeScanMagnitudeBounds (data : GeneratedLagrangeScanData)
    (state : GeneratedLagrangeAccumulator) (node : Tally) : Prop :=
  let weight := interpolationSignedDecode
    (generatedLagrangeWeight
      (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))
  let sample := Iter.pick (default : Word) (data.2, node)
  let product := longShortWordMul (state.1, sample, weight.2)
  value state.2.2 < 2 ^ state.1.length ∧
    value product < 2 ^ state.1.length ∧
    value state.2.2 + value product < 2 ^ state.1.length

theorem generatedLagrangeScanFold_canonical_of_bounds
    (data : GeneratedLagrangeScanData)
    (initial : GeneratedLagrangeAccumulator) (nodes : List Tally)
    (hinitial : signedMagnitudeCanonical initial.2)
    (hbounds : ∀ (pre : List Tally) (node : Tally), node ∈ nodes →
      generatedLagrangeScanMagnitudeBounds data
        (generatedLagrangeScanFold pre data initial) node) :
    signedMagnitudeCanonical (generatedLagrangeScanFold nodes data initial).2 := by
  have extend : ∀ (pre suffix : List Tally),
      (∀ node ∈ suffix, node ∈ nodes) →
      signedMagnitudeCanonical (generatedLagrangeScanFold pre data initial).2 →
      signedMagnitudeCanonical (generatedLagrangeScanFold (pre ++ suffix) data initial).2 := by
    intro pre suffix
    induction suffix generalizing pre with
    | nil =>
        intro _ hcanonical
        simpa [generatedLagrangeScanFold] using hcanonical
    | cons node rest ih =>
        intro hmem hcanonical
        have hnode : node ∈ nodes := hmem node (by simp)
        have hrest : ∀ x ∈ rest, x ∈ nodes := by
          intro x hx
          exact hmem x (by simp [hx])
        let state := generatedLagrangeScanFold pre data initial
        let weight := interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))
        let sample := Iter.pick (default : Word) (data.2, node)
        let product := longShortWordMul (state.1, sample, weight.2)
        rcases hbounds pre node hnode with ⟨hacc, hproduct, hsum⟩
        have hnext := signedMagnitudeMerge_preserves_canonical state.1 state.2
          (weight.1, product) hacc hproduct hsum (by simpa [state] using hcanonical)
        have hfold : generatedLagrangeScanFold (pre ++ [node]) data initial =
            generatedLagrangeScanUpdate data node state := by
          simp [state, generatedLagrangeScanFold, List.foldl_append]
        have hcanonical' : signedMagnitudeCanonical
            (generatedLagrangeScanFold (pre ++ [node]) data initial).2 := by
          rw [hfold]
          simpa [generatedLagrangeScanUpdate, state, weight, sample, product] using hnext
        have htail := ih (pre ++ [node]) hrest hcanonical'
        have happ : pre ++ node :: rest = (pre ++ [node]) ++ rest := by
          simp [List.append_assoc]
        rw [happ]
        exact htail
  have hstart : signedMagnitudeCanonical
      (generatedLagrangeScanFold [] data initial).2 := by
    simpa [generatedLagrangeScanFold] using hinitial
  exact extend [] nodes (by intro node hnode; exact hnode) hstart

#print axioms generatedLagrangeScanFold_canonical_of_bounds

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
