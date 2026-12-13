/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBinaryLabelCharts

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts

/-- Move the source address into a common reference frame for the paid query. -/
def walshChargedCollect (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :=
  (walshGeneratedChargedChart m b p j v).toEquiv.trans
    (walshGeneratedChargedChart m b p 0 (fun _ _ => false)).toEquiv.symm

/-- Read the result from the same reference frame into the target address. -/
def walshChargedScatter (m b p : ℕ) (j : Fin (p + 1)) (w : BitLabel (2 * m) b) :=
  (walshGeneratedChargedChart m b p 0 (fun _ _ => false)).toEquiv.trans
    (walshGeneratedChargedChart m b p j w).toEquiv.symm

theorem walshChargedCollectScatter (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :
    (walshChargedCollect m b p j v).trans (walshChargedScatter m b p j v) = Equiv.refl _ := by
  ext x
  simp [walshChargedCollect, walshChargedScatter]

/-- One fixed center query in the reference frame serves every label and query
position. Its two address permutations give the generated charged transfer. -/
theorem walshChargedGeneratedFactors (m b p : ℕ) (j : Fin (p + 1)) (w v : BitLabel (2 * m) b) :
    pushAddress (walshChargedScatter m b p j w) *
        BinaryQuery.query (u := walshDictionarySize m b - 1) (0 : Fin (p + 1)) *
        pushAddress (walshChargedCollect m b p j v) =
      Charged.transfer (walshRoutingGeometry m b).form (walshDictionarySize m b)
        (walshGeneratedChargedChart m b p j w)
        (walshGeneratedChargedChart m b p j v) := by
  have center : BinaryQuery.query (u := walshDictionarySize m b - 1) (0 : Fin (p + 1)) =
      Charged.transfer (walshRoutingGeometry m b).form (walshDictionarySize m b)
        (walshGeneratedChargedChart m b p 0 (fun _ _ => false))
        (walshGeneratedChargedChart m b p 0 (fun _ _ => false)) :=
    walshGeneratedChargedChart_query m b p 0 (fun _ _ => false)
  rw [center]
  exact Charged.factor (walshRoutingGeometry m b).form (walshDictionarySize m b)
    (walshGeneratedChargedChart m b p 0 (fun _ _ => false))
    (walshGeneratedChargedChart m b p j w) (walshGeneratedChargedChart m b p j v)

theorem walshChargedGeneratedFactors_self (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :
    pushAddress (walshChargedScatter m b p j v) *
        BinaryQuery.query (u := walshDictionarySize m b - 1) (0 : Fin (p + 1)) *
        pushAddress (walshChargedCollect m b p j v) =
      BinaryQuery.query (u := walshDictionarySize m b - 1) j := by
  rw [walshChargedGeneratedFactors]
  exact (walshGeneratedChargedChart_query m b p j v).symm

#print axioms walshChargedCollectScatter
#print axioms walshChargedGeneratedFactors
#print axioms walshChargedGeneratedFactors_self

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
