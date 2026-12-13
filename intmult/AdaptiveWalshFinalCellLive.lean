/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalCell

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

noncomputable def walshFinalLiveComponentInput {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : ℕ) (j : Fin (walshShiftCount k)) : WalshFinalComponentInput :=
  (generatedWalshRepairPredictorAt (k,List.ofFn (fun i => sign i == 1)) j,
    (tally (fractionBits k), ((Bits.phrase (Nat.clog 2 (walshShiftCount k)) j.val,tally (9*k)),
      (Dusk.mark (asRecord width (x j n)),
       (List.ofFn (fun i : Fin (walshRepairChecks k) => Dusk.mark
         (walshInverseSolvedDegree part false hw parent width x sign i n)),
        List.ofFn (fun i : Fin (walshRepairChecks k) => Dusk.mark
         (walshInverseSolvedDegree part true hw parent width x sign i n)))))))

theorem walshFinalLiveComponent_value {a W k : ℕ} {s : Shape} (part coord : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) :
    let p := walshFinalLiveComponentInput part hw parent width x sign (rowPos a s g z t) j
    hermiteFractionValid (walshFinalComponent part coord p) ∧
    hermiteFractionValue (walshFinalComponent part coord p) =
      walshSpatialComponentRat part coord hw parent width x sign g t z j := by
  intro p
  have hp := generatedWalshRepairPredictorAt_correct k sign j
  have h := walshComponentMarked_value part coord
    (p.1,(p.2.1,(p.2.2.2.1,
    (walshMarkedHorner coord (p.2.2.2.2.1,p.2.2.1),
     walshMarkedHorner coord (p.2.2.2.2.2,p.2.2.1))))) hp.1
  refine ⟨h.1, ?_⟩
  change hermiteFractionValue (walshComponentMarked part coord _) = _
  rw [h.2]
  dsimp only [p,walshFinalLiveComponentInput]
  rw [hp.2, tally_length, walshMarkedHorner_readback, walshMarkedHorner_readback]
  unfold walshSpatialComponentRat walshOrdinalBankRe walshOrdinalBankIm walshLiveSampleFraction hermiteFractionValue
  rw [walshLiveSampleDenominator_value, tally_length]
  cases coord <;> cases part <;> simp

noncomputable def walshFinalLiveCellInput {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : ℕ) (j : Fin (walshShiftCount k)) : WalshFinalCellInput :=
  (walshFinalLiveComponentInput true hw parent width x sign n j,
    walshFinalLiveComponentInput false hw parent width x sign n j)

theorem walshFinalLiveCell_value {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) :
    let p := walshFinalLiveCellInput hw parent width x sign (rowPos a s g z t) j
    hermiteFractionValid (walshFinalCell p).1 ∧ hermiteFractionValid (walshFinalCell p).2 ∧
    hermiteFractionValue (walshFinalCell p).1 = walshSpatialRat true hw parent width x sign g t z j ∧
    hermiteFractionValue (walshFinalCell p).2 = walshSpatialRat false hw parent width x sign g t z j := by
  intro p
  have hp := generatedWalshRepairPredictorAt_correct k sign j
  have h := walshFinalCell_value p hp.1 hp.1
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [h.2.2.1]
    change hermiteFractionValue (walshFinalComponent true true (walshFinalLiveComponentInput true hw parent width x sign _ j)) -
      hermiteFractionValue (walshFinalComponent false false (walshFinalLiveComponentInput false hw parent width x sign _ j)) = _
    rw [(walshFinalLiveComponent_value true true hw parent width x sign g t z j).2,
      (walshFinalLiveComponent_value false false hw parent width x sign g t z j).2]
    simp [walshSpatialRat, sub_eq_add_neg]
  · rw [h.2.2.2]
    change hermiteFractionValue (walshFinalComponent true false (walshFinalLiveComponentInput true hw parent width x sign _ j)) +
      hermiteFractionValue (walshFinalComponent false true (walshFinalLiveComponentInput false hw parent width x sign _ j)) = _
    rw [(walshFinalLiveComponent_value true false hw parent width x sign g t z j).2,
      (walshFinalLiveComponent_value false true hw parent width x sign g t z j).2]
    rfl

#print axioms walshFinalLiveCell_value
#print axioms walshFinalLiveComponent_value
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
