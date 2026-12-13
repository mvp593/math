/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedScanSemantics

/-! Fold-level semantic contract for the physical bank update. The explicit
per-prefix hypothesis packages exactly the signed no-overflow and sample
value conditions consumed by the one-node theorem. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

theorem generatedLagrangeScanFold_value_of_step
    (data : GeneratedLagrangeScanData)
    (initial : GeneratedLagrangeAccumulator)
    (nodes : List Tally) (term : Tally → ℤ)
    (hzero : signedMagnitudeValue initial.2 = 0)
    (hstep : ∀ (pre : List Tally) (node : Tally), node ∈ nodes →
      signedMagnitudeValue
          (generatedLagrangeScanUpdate data node
            (generatedLagrangeScanFold pre data initial)).2 =
        signedMagnitudeValue
            (generatedLagrangeScanFold pre data initial).2 + term node) :
    signedMagnitudeValue (generatedLagrangeScanFold nodes data initial).2 =
      (nodes.map term).sum := by
  have appendLaw : ∀ (pre suffix : List Tally),
      (∀ node ∈ suffix, node ∈ nodes) →
      signedMagnitudeValue
          (generatedLagrangeScanFold (pre ++ suffix) data initial).2 =
        signedMagnitudeValue
            (generatedLagrangeScanFold pre data initial).2 +
          (suffix.map term).sum := by
    intro pre suffix
    induction suffix generalizing pre with
    | nil => intro _; simp [generatedLagrangeScanFold]
    | cons node rest ih =>
        intro hmem
        have hnodeMem : node ∈ nodes := hmem node (by simp)
        have hrestMem : ∀ x ∈ rest, x ∈ nodes := by
          intro x hx
          exact hmem x (by simp [hx])
        calc
          signedMagnitudeValue
                  (generatedLagrangeScanFold (pre ++ node :: rest) data initial).2
              = signedMagnitudeValue
                  (generatedLagrangeScanFold ((pre ++ [node]) ++ rest) data initial).2 := by
                    congr 2
                    simp [List.append_assoc]
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold (pre ++ [node]) data initial).2 +
                (rest.map term).sum := ih (pre ++ [node]) hrestMem
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold pre data initial).2 + term node +
                (rest.map term).sum := by
                  have hnode : generatedLagrangeScanFold (pre ++ [node]) data initial =
                      generatedLagrangeScanUpdate data node
                        (generatedLagrangeScanFold pre data initial) := by
                    simp [generatedLagrangeScanFold, List.foldl_append]
                  rw [hnode, hstep pre node hnodeMem]
          _ = signedMagnitudeValue
                (generatedLagrangeScanFold pre data initial).2 +
                ((node :: rest).map term).sum := by simp [List.map_cons, add_assoc]
  simpa [generatedLagrangeScanFold, hzero] using appendLaw [] nodes (by
    intro node hn
    exact hn)

#print axioms generatedLagrangeScanFold_value_of_step

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
