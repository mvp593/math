/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimeFoldCanonical

/-! Prefix-indexed semantic contracts for a serial generated-weight scan.
These avoid requiring register bounds for arbitrary lists: each update
contract is assumed only when its prefix and remaining suffix are an exact
decomposition of the scheduled node list. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem generatedLagrangeScanFold_value_of_prefix_step
    (data : GeneratedLagrangeScanData) (initial : GeneratedLagrangeAccumulator)
    (nodes : List Tally) (term : Tally → ℤ)
    (hzero : signedMagnitudeValue initial.2 = 0)
    (hstep : ∀ (pre : List Tally) (node : Tally) (suffix : List Tally),
      nodes = pre ++ node :: suffix →
      signedMagnitudeValue
          (generatedLagrangeScanUpdate data node
            (generatedLagrangeScanFold pre data initial)).2 =
        signedMagnitudeValue
          (generatedLagrangeScanFold pre data initial).2 + term node) :
    signedMagnitudeValue (generatedLagrangeScanFold nodes data initial).2 =
      (nodes.map term).sum := by
  have appendLaw : ∀ (pre suffix : List Tally),
      nodes = pre ++ suffix →
      signedMagnitudeValue (generatedLagrangeScanFold (pre ++ suffix) data initial).2 =
        signedMagnitudeValue (generatedLagrangeScanFold pre data initial).2 +
          (suffix.map term).sum := by
    intro pre suffix
    induction suffix generalizing pre with
    | nil =>
        intro _
        simp [generatedLagrangeScanFold]
    | cons node rest ih =>
        intro hdecomp
        have hrest : nodes = (pre ++ [node]) ++ rest := by
          simpa [List.append_assoc] using hdecomp
        calc
          signedMagnitudeValue
              (generatedLagrangeScanFold (pre ++ node :: rest) data initial).2 =
            signedMagnitudeValue
              (generatedLagrangeScanFold ((pre ++ [node]) ++ rest) data initial).2 := by
                congr 2
                simp [List.append_assoc]
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold (pre ++ [node]) data initial).2 +
                (rest.map term).sum := ih (pre ++ [node]) hrest
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold pre data initial).2 +
                term node + (rest.map term).sum := by
                  have hfold : generatedLagrangeScanFold (pre ++ [node]) data initial =
                      generatedLagrangeScanUpdate data node
                        (generatedLagrangeScanFold pre data initial) := by
                    simp [generatedLagrangeScanFold, List.foldl_append]
                  rw [hfold, hstep pre node rest hdecomp]
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold pre data initial).2 +
                ((node :: rest).map term).sum := by
                  simp [List.map_cons, add_assoc]
  have hdecomp : nodes = [] ++ nodes := by simp
  simpa [generatedLagrangeScanFold, hzero] using appendLaw [] nodes hdecomp

theorem generatedLagrangeScanFold_canonical_of_prefix_bounds
    (data : GeneratedLagrangeScanData) (initial : GeneratedLagrangeAccumulator)
    (nodes : List Tally)
    (hinitial : signedMagnitudeCanonical initial.2)
    (hbounds : ∀ (pre : List Tally) (node : Tally) (suffix : List Tally),
      nodes = pre ++ node :: suffix →
      generatedLagrangeScanMagnitudeBounds data
        (generatedLagrangeScanFold pre data initial) node) :
    signedMagnitudeCanonical (generatedLagrangeScanFold nodes data initial).2 := by
  have appendLaw : ∀ (pre suffix : List Tally),
      nodes = pre ++ suffix →
      signedMagnitudeCanonical (generatedLagrangeScanFold pre data initial).2 →
      signedMagnitudeCanonical (generatedLagrangeScanFold (pre ++ suffix) data initial).2 := by
    intro pre suffix
    induction suffix generalizing pre with
    | nil =>
        intro _ hcanonical
        simpa [generatedLagrangeScanFold] using hcanonical
    | cons node rest ih =>
        intro hdecomp hcanonical
        have hrest : nodes = (pre ++ [node]) ++ rest := by
          simpa [List.append_assoc] using hdecomp
        rcases hbounds pre node rest hdecomp with ⟨hacc, hproduct, hsum⟩
        let state := generatedLagrangeScanFold pre data initial
        let weight := interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))
        let sample := Iter.pick (default : Word) (data.2, node)
        let product := longShortWordMul (state.1, sample, weight.2)
        have hmerge := signedMagnitudeMerge_preserves_canonical state.1 state.2
          (weight.1, product) hacc hproduct hsum (by simpa [state] using hcanonical)
        have hfold : generatedLagrangeScanFold (pre ++ [node]) data initial =
            generatedLagrangeScanUpdate data node state := by
          simp [state, generatedLagrangeScanFold, List.foldl_append]
        have hcanonical' : signedMagnitudeCanonical
            (generatedLagrangeScanFold (pre ++ [node]) data initial).2 := by
          rw [hfold]
          simpa [generatedLagrangeScanUpdate, state, weight, sample, product] using hmerge
        have htail := ih (pre ++ [node]) hrest hcanonical'
        have happ : pre ++ node :: rest = (pre ++ [node]) ++ rest := by
          simp [List.append_assoc]
        rw [happ]
        exact htail
  have hstart : signedMagnitudeCanonical
      (generatedLagrangeScanFold [] data initial).2 := by
    simpa [generatedLagrangeScanFold] using hinitial
  exact appendLaw [] nodes (by simp) hstart

#print axioms generatedLagrangeScanFold_value_of_prefix_step
#print axioms generatedLagrangeScanFold_canonical_of_prefix_bounds

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
