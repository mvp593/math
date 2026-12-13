/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAxisBook
import AdaptiveNativeStrokeMaskGatesWire
import AdaptiveNativeStrokeAnchorRank

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint AxisCodes38 PinWire StrokeMaskWireSlim41 AnchorRank41
open StrokeFanWireSlim40
noncomputable section
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512

abbrev MaskInput := Geometry × List Point × Record

def pivotOrdinal (q : Geometry × Record) := anchorRank (q.2,axisCodes q.1,q.1.1)

theorem pivotOrdinal_poly : Poly pivotOrdinal := by
  have a : Poly (fun q : Geometry × Record => q.1.1) := by fun_prop
  exact (Easy.snd.poly.pair ((Easy.fst.poly.compose axisCodes_poly).pair a)).compose anchorRank_poly

def maskBook (exclude : Bool) (q : MaskInput) :=
  let xs := liveBook (q.1,q.2.1)
  bif exclude then maskWireEx (pivotOrdinal (q.1,q.2.2),xs) else maskWire xs

theorem maskBook_poly (exclude : Bool) : Poly (maskBook exclude) := by
  have a : Poly (fun q : MaskInput => (q.1,q.2.1)) := by fun_prop
  have b : Poly (fun q : MaskInput => (q.1,q.2.2)) := by fun_prop
  unfold maskBook
  exact (Easy.const exclude).poly.choose
    (((b.compose pivotOrdinal_poly).pair (a.compose liveBook_poly)).compose maskWireEx_poly)
    ((a.compose liveBook_poly).compose maskWire_poly)

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

theorem pivotOrdinal_eq (b : Pin r) :
    pivotOrdinal (geometry p k,record r b) = tally (axisIndex p k b.z).val := by
  dsimp only [pivotOrdinal]
  rw [axisCodes_eq_axes]
  exact anchorRank_eq b

theorem maskBook_all (m n : ℕ) (b : Pin r) :
    maskBook false (geometry p k,points r,record r b) =
      (StrokeMask.maskGates (n := n) (m := m) (Pt.live r) (StrokeScript.axes p k)).map gateCode := by
  dsimp only [maskBook,Bool.cond_false]
  rw [liveBook_eq]
  exact maskWire_eq_map_gateCode (P := Pt.live r) _

theorem maskBook_skip (m n : ℕ) (b : Pin r) :
    maskBook true (geometry p k,points r,record r b) =
      (StrokeMask.maskGates (n := n) (m := m) (fun a => Pt.live r a ∧ a ≠ b.z) (StrokeScript.axes p k)).map gateCode := by
  dsimp only [maskBook,Bool.cond_true]
  rw [liveBook_eq,pivotOrdinal_eq]
  exact maskWireEx_eq_map_gateCode (P := Pt.live r) b.z _

#print axioms pivotOrdinal_eq
#print axioms maskBook_poly
#print axioms maskBook_all
#print axioms maskBook_skip
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
