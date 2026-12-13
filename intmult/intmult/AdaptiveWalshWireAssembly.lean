/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveRepairChecks
import AdaptiveWalshLiveVisitPrepare
import AdaptiveWalshPieceSeed

/-! Assemble the piece wire from unfiltered spectral samples and packed
endpoints. Only the upstream production of those inputs is assumed here. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
open private CheckFamily liveCheckInput liveCheckArgs from AdaptiveWalshLiveRepairChecks

/-- Consume unfiltered sample banks, generate the ordered checks and addressed
coefficients on tape, and emit the exact wire payload accepted by the piece
command. The record tree is carried through unchanged. -/
theorem walshWireAssembly_bounded {I : Type} (k n : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (sign : ∀ i, Fin (walshQueryCount (k i)) → ZMod 2)
    (a b : I → WalshSampleBank) (wire : I → Header.Wire) (records : I → Tree)
    (ha : ∀ i, (a i).length = walshShiftCount (k i))
    (hb : ∀ i, (b i).length = walshShiftCount (k i)) :
    ∃ time space : I → ℕ,
      BoundedTask time space
        (fun i => .fork (send ((wire i, liveCheckInput ⟨k i, sign i, a i, b i⟩),
          ((tally (k i), walshPieceEndpointWords (k i) (e i)), tally (n i)))) (records i))
        (fun i => .fork (send (walshPieceSeedOut (wire i) (k i) (walshSignWord (sign i))
          (walshLiveRepairChecks (sign i) (a i) (b i)) (List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i)))))
          (records i)) := by
  let J := {p : CheckFamily // p.2.2.1.length = walshShiftCount p.1 ∧
    p.2.2.2.length = walshShiftCount p.1}
  let j (i : I) : J := ⟨⟨k i, sign i, a i,b i⟩, ha i,hb i⟩
  let check (i : I) := (generatedWalshRepairHeader (liveCheckArgs (j i).val),
    walshLiveRepairChecks (sign i) (a i) (b i))
  let route (i : I) := ((tally (k i), walshPieceEndpointWords (k i) (e i)), tally (n i))
  let stored (i : I) := (wire i, check i)
  let out (i : I) := (walshPieceBank (k i) (e i), List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i)))
  obtain ⟨_,_,checks⟩ := walshLiveRepairChecks_bounded
  have first := (((checks.on j).right (fun i => send (wire i))).left (fun i => send (route i))).left records
  obtain ⟨_,_,scan⟩ := walshRuntimeVisitRow_geometry k n e records
  let X := (Header.Wire × (PackedRepairHeader × PackedWalshRepairChecks))
  let S := (Tally × (List Bool × List Bool)) × Tally
  have turn : Easy (fun p : (X × S) × Tree => (p.1.1, (p.1.2,p.2))) := by fun_prop
  have rearrange := BoundedTask.of_time (turn.on (fun i => ((stored i,route i),records i)))
  let result (i : I) := (stored i,(out i,records i))
  let emit (p : (Header.Wire × (PackedRepairHeader × PackedWalshRepairChecks)) ×
      ((WalshSampleBank × WalshSampleBank) × Tree)) :=
    ((p.1.1, (p.1.2, p.2.1.2)), p.2.2)
  have emitEasy : Easy emit := by unfold emit; fun_prop
  have run := ((first.compose rearrange).compose (scan.right (fun i => send (stored i)))).compose
    (BoundedTask.of_time (emitEasy.on result))
  exact ⟨_,_,run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

end AdaptiveTape

#print axioms AdaptiveTape.walshWireAssembly_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
