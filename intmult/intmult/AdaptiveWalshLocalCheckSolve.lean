/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseSolverRows

namespace AdaptiveTape
set_option maxHeartbeats 1500000
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private walshRepairHeader_dom from AdaptiveWalshTapeRepairSolve

/-- Shared local counters and two degree-ordered mark columns: weighted first,
plain second. There is no lane ordinal or whole row in this code. -/
abbrev WalshLocalCheckInput := WalshCheckCounters × (List Dusk.Pair × List Dusk.Pair)

def walshLocalCheckPayload (part : Bool) (p : WalshLocalCheckInput) :
    Tally × (List HermiteFraction × List HermiteFraction) :=
  (p.1.2, (walshPerDegreeCheckVector part ((p.1.1.1, p.1.1.2, p.2.1), p.1.2),
           walshPerDegreeCheckVector part ((p.1.1.1, p.1.1.2, p.2.2), p.1.2)))

theorem walshLocalCheckPayload_poly (part : Bool) : Poly (walshLocalCheckPayload part) := by
  have first : Poly (fun p : WalshLocalCheckInput => ((p.1.1.1, p.1.1.2, p.2.1), p.1.2)) := by
    fun_prop
  have second : Poly (fun p : WalshLocalCheckInput => ((p.1.1.1, p.1.1.2, p.2.2), p.1.2)) := by
    fun_prop
  exact (by fun_prop : Poly (fun p : WalshLocalCheckInput => p.1.2)).pair
    ((first.compose (walshPerDegreeCheckVector_poly part)).pair
      (second.compose (walshPerDegreeCheckVector_poly part)))

def walshLocalCheckSolve (part : Bool) (p : (ℕ × Word) × WalshLocalCheckInput) :
    List HermiteFraction × List HermiteFraction :=
  generatedWalshCorrectionFromChecks (p.1, walshLocalCheckPayload part p.2)

/-- The solver tape starts at the repair header and the local column code.
The key is an index specifying the header, not an extra tape input. -/
theorem walshLocalCheckSolve_bounded (part : Bool) :
    ∃ C e : ℕ, BoundedTask
      (fun p : ((ℕ × Word) × WalshLocalCheckInput) => C *
        (walshRepairRowsScale (p.1) + size p.2 + 1) ^ e)
      (fun p => size (generatedWalshRepairHeader (p.1), p.2) +
        C * (walshRepairRowsScale (p.1) + size p.2 + 1) ^ e)
      (fun p => send (generatedWalshRepairHeader (p.1), p.2))
      (fun p => send (walshLocalCheckSolve part p)) := by
  let I := ((ℕ × Word) × WalshLocalCheckInput)
  let scale : I → ℕ := fun p => walshRepairRowsScale (p.1) + size p.2
  -- the row measure and the header, both inside `scale`
  have rowsB : Dom scale (fun p : I => size p.2) :=
    (Dom.base scale).mono (fun p => Nat.le_add_left _ _)
  have keyScale : Dom scale (fun p : I => walshRepairRowsScale (p.1)) :=
    (Dom.base scale).mono (fun p => Nat.le_add_right _ _)
  have hdr : Dom scale (fun p : I => size (generatedWalshRepairHeader (p.1))) :=
    (walshRepairHeader_dom.map (fun p : I => p.1)).sub keyScale
  -- the generated payload, kept on the right of the header tree
  obtain ⟨t, ht, tail⟩ := (walshLocalCheckPayload_poly part).on
    (q := fun p : I => p.2) rowsB
  have tDom : Dom scale (fun p : I => t p) := ht
  have right := tail.right (fun p : I => send (generatedWalshRepairHeader (p.1)))
  have rightDom : Dom scale (fun p : I =>
      size (generatedWalshRepairHeader (p.1)) + t p) :=
    hdr.add tDom
  have prep : BoundedTask (fun p : I =>
        size (generatedWalshRepairHeader (p.1)) + t p)
      (fun p => size (generatedWalshRepairHeader (p.1), p.2) +
        (size (generatedWalshRepairHeader (p.1)) + t p))
      (fun p => send (generatedWalshRepairHeader (p.1), p.2))
      (fun p => send (generatedWalshRepairHeader (p.1),
        walshLocalCheckPayload part p.2)) :=
    (BoundedTask.of_time right).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => (send_prod (generatedWalshRepairHeader (p.1),
        walshLocalCheckPayload part p.2)).symm)
  -- the solver, reindexed by the payload
  obtain ⟨Cs, es, hsolve⟩ := generatedWalshCorrectionFromChecks_bounded
  have composed := prep.compose
    (hsolve.on (fun p : I => (p.1, walshLocalCheckPayload part p.2)))
  -- both of the solver's scales, inside `scale`
  have tailB : Dom scale (fun p : I => size (walshLocalCheckPayload part p.2)) :=
    ((Poly.length (walshLocalCheckPayload_poly part)).map
      (fun p : I => p.2)).sub rowsB
  have innerB : Dom scale (fun p : I =>
      walshRepairRowsScale (p.1) +
        size (walshLocalCheckPayload part p.2)) :=
    keyScale.add tailB
  have invDom : Dom scale (fun p : I => Cs *
      (walshRepairRowsScale (p.1) +
        size (walshLocalCheckPayload part p.2) + 1) ^ es) := by
    have oneB : Dom scale (fun p : I =>
        walshRepairRowsScale (p.1) +
          size (walshLocalCheckPayload part p.2) + 1) :=
      (innerB.add (Dom.const scale 1)).mono (fun p => le_rfl)
    exact (Dom.const scale Cs).mul (oneB.pow es)
  have timeDom : Dom scale (fun p : I =>
      (size (generatedWalshRepairHeader (p.1)) + t p) +
        Cs * (walshRepairRowsScale (p.1) +
          size (walshLocalCheckPayload part p.2) + 1) ^ es) :=
    rightDom.add invDom
  have spaceDom : Dom scale (fun p : I =>
      max (size (generatedWalshRepairHeader (p.1), p.2) +
            (size (generatedWalshRepairHeader (p.1)) + t p))
        (size (generatedWalshRepairHeader (p.1),
              walshLocalCheckPayload part p.2) +
            Cs * (walshRepairRowsScale (p.1) +
              size (walshLocalCheckPayload part p.2) + 1) ^ es)) := by
    have inB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (p.1), p.2)) :=
      ((hdr.add rowsB).add (Dom.const scale 1)).mono (fun p => by
        have h : size (generatedWalshRepairHeader (p.1), p.2) =
            size (generatedWalshRepairHeader (p.1)) +
              size p.2 + 1 := rfl
        omega)
    have outB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (p.1),
          walshLocalCheckPayload part p.2)) :=
      ((hdr.add tailB).add (Dom.const scale 1)).mono (fun p => by
        have h : size (generatedWalshRepairHeader (p.1),
            walshLocalCheckPayload part p.2) =
            size (generatedWalshRepairHeader (p.1)) +
              size (walshLocalCheckPayload part p.2) + 1 := rfl
        omega)
    have leftB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (p.1), p.2) +
          (size (generatedWalshRepairHeader (p.1)) + t p)) :=
      inB.add rightDom
    have rightB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (p.1),
            walshLocalCheckPayload part p.2) +
          Cs * (walshRepairRowsScale (p.1) +
            size (walshLocalCheckPayload part p.2) + 1) ^ es) :=
      outB.add invDom
    exact (leftB.add rightB).mono
      (fun p => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨e, C, hC⟩ := timeDom.add spaceDom
  refine ⟨C, e, ?_⟩
  refine composed.mono (fun p => ?_) (fun p => ?_)
  · exact (Nat.le_add_right _ _).trans (hC p)
  · exact ((Nat.le_add_left _ _).trans (hC p)).trans (Nat.le_add_left _ _)

/-- The mark column is specified directly from the degree fields at one live
ordinal. The runtime solver takes the resulting list, not the fields. -/
noncomputable def walshLocalMarkColumn {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (y : Fin (walshRepairChecks k) → Data s)
    (m : Fin (laneCount a W s)) : List Dusk.Pair :=
  List.ofFn fun l => Dusk.mark (asRecord width (y l m.val))

theorem walshPacketColumn_eq_localMarkColumn {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (y : Fin (walshRepairChecks k) → Data s)
    (m : Fin (laneCount a W s)) :
    walshPacketColumn (tally m.val)
      (List.ofFn fun l => walshRowOfData (a := a) (W := W) width (y l)) =
      walshLocalMarkColumn width y m := by
  rw [walshPacketColumn_eq _ _ (fun l => by rw [walshRowOfData_length]; exact m.isLt)]
  simp [walshRowOfData, walshLocalMarkColumn]

/-- Exact equality of the encoded fraction lists, not merely their values. -/
theorem walshLocalCheckSolve_eq_packets {a W k : ℕ} {s : Shape} (part : Bool)
    (pos : 0 < s.level) (width : s.w = componentBits k) (signWord : Word)
    (yPx yX : Fin (walshRepairChecks k) → Data s) (m : Fin (laneCount a W s)) :
    walshCheckSolveOfPackets part ((tally k, signWord), (tally m.val,
        (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX))) =
      walshLocalCheckSolve part ((k, signWord), (walshCheckCounters k,
        (walshLocalMarkColumn width yPx m, walshLocalMarkColumn width yX m))) := by
  rw [walshCheckSolveOfPackets_eq part signWord s pos width yPx yX m]
  unfold walshCheckSolve walshCheckKey walshCheckPayload walshCheckVectorOf
    walshCheckRowInputOf walshPerDegreeCheckVectorOfRows walshLocalCheckSolve
    walshLocalCheckPayload walshCheckCounters
  simp only [tally_length, walshPacketColumn_eq_localMarkColumn]

/-- The local solver agrees on the actual weighted and plain converted columns. -/
theorem walshLocalCheckSolve_eq_inverseSolverOutput {a W k : ℕ} {s : Shape} (part : Bool)
    (pos : 0 < s.level) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (m : Fin (laneCount a W s)) :
    let weighted := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let plain := perDegreeConvertedRow hw (parent := parent) width x
    walshLocalCheckSolve part ((k, List.ofFn fun i => sign i == 1), (walshCheckCounters k,
        (walshLocalMarkColumn width weighted m, walshLocalMarkColumn width plain m))) =
      walshInverseSolverOutput part hw parent width x sign m.val := by
  exact (walshLocalCheckSolve_eq_packets part pos width _ _ _ m).symm

#print axioms walshLocalCheckPayload_poly
#print axioms walshLocalCheckSolve_bounded
#print axioms walshLocalCheckSolve_eq_packets
#print axioms walshLocalCheckSolve_eq_inverseSolverOutput
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
