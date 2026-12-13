/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIndex

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space Staff Carry PhysicalWalshNode
open _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
variable {X : Type} {r : Regime X} {a : X → ℕ} {s : X → Shape}
variable {u v : (i : X) → Fin (a i+1)}

/-- No transposition tables are input: both transpositions, their rectangular
layouts and the aligned gate are computed from the supplied pair of indices. -/
theorem conjugateRun (p : InterchangeProgram) (b : Known r a s)
    (hu : Index r u) (hv : Index r v) (ne : ∀ i, u i ≠ v i) :
    GateRun p r a s (fun i => PhysicalWalshNode.xor (a i) (u i,v i) (s i)) := by
  have src : Index r (fun i => origin (b.large i)) := b.arity.dividing (Realizes.fix 2)
  have dst : Index r (fun i => destination (b.large i)) := Realizes.plus src (Realizes.fix 1)
  have outer := knownAxis p b hv src
  have inner := knownAxis p b (swapIndex hv src hu) dst
  have word := (((outer.seq inner).seq (knownCenter p b)).seq inner).seq outer
  convert word using 1
  funext i x
  exact (Route.swap_route (u i) (v i) _ _ (ne i) (distinct (b.large i)) (s i) x).symm

/-- When the label guard is false the result is discarded. Remap diagonal
pairs to a valid gate so all visits execute exactly the same instruction. -/
def safeTarget {n : ℕ} (h : 4 ≤ n) (i j : Fin (n+1)) :=
  if i = j then (if j = origin h then destination h else origin h) else i

theorem safe_distinct {n : ℕ} (h : 4 ≤ n) (i j : Fin (n+1)) : safeTarget h i j ≠ j := by
  unfold safeTarget
  split_ifs with e f
  · rw [f]; exact distinct h
  · exact Ne.symm f
  · exact e

theorem safeRun (p : InterchangeProgram) (b : Known r a s) (hu : Index r u) (hv : Index r v) :
    GateRun p r a s (fun i => PhysicalWalshNode.xor (a i) (safeTarget (b.large i) (u i) (v i),v i) (s i)) := by
  have src : Index r (fun i => origin (b.large i)) := b.arity.dividing (Realizes.fix 2)
  have dst : Index r (fun i => destination (b.large i)) := Realizes.plus src (Realizes.fix 1)
  apply conjugateRun p b _ hv (fun i => safe_distinct (b.large i) (u i) (v i))
  unfold Index
  convert Realizes.select (Realizes.select dst src (sameIndex hv src)) hu (sameIndex hu hv) using 1
  funext i
  simp only [safeTarget]
  split_ifs <;> rfl

#print axioms safeRun
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
