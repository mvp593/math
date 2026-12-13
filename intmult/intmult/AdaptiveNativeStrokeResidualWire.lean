/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinorSize
import AdaptiveNativeStrokeApplyWire
import AdaptiveNativeStrokeRowWire
import AdaptiveNativeStrokeColumnWire
import AdaptiveNativeStrokeDotResidual
import AdaptiveNativeStrokeTransposeWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange Matrix
open GetWire28 ApplyWire RowWire30 ColWire30 DotResidual TransposeWireSlim28 SizeMass
noncomputable section
set_option maxHeartbeats 720000

abbrev Mat := List (List Tally)
abbrev Header := Tally × Tally × Mat
abbrev Enc := List Tally × List Tally × Mat
abbrev Test := (Header × Enc) × Tally × Tally

def slot (q : Test) := rowPick (q.1.1.2.2,q.2.1,q.1.2.2.1)
def across (q : Test) := colPick (q.1.1.2.2,q.1.2.1,q.2.2)
def west (q : Test) := applyTally (q.1.1.1,transposeT (ruler q.1.2.1,q.1.2.2.2),slot q)
def east (q : Test) := applyTally (q.1.1.1,q.1.2.2.2,across q)
def test (q : Test) := dotResidT (q.1.1.1,matGet (q.1.1.2.2,q.2),west q,across q)

theorem slot_poly : Poly slot := by
  exact Poly.compose (f := fun q : Test => (q.1.1.2.2,q.2.1,q.1.2.2.1)) (by fun_prop) rowPick_poly

theorem across_poly : Poly across := by
  exact Poly.compose (f := fun q : Test => (q.1.1.2.2,q.1.2.1,q.2.2)) (by fun_prop) colPick_poly

theorem west_poly : Poly west := by
  have tr : Easy (fun q : Test => (ruler q.1.2.1,q.1.2.2.2)) := by fun_prop
  have hp : Poly (fun q : Test => q.1.1.1) := by fun_prop
  exact (hp.pair ((tr.poly.compose transposeT_poly).pair slot_poly)).compose applyTally_poly

theorem east_poly : Poly east := by
  have hp : Poly (fun q : Test => q.1.1.1) := by fun_prop
  have hm : Poly (fun q : Test => q.1.2.2.2) := by fun_prop
  exact (hp.pair (hm.pair across_poly)).compose applyTally_poly

theorem test_poly : Poly test := by
  have hp : Poly (fun q : Test => q.1.1.1) := by fun_prop
  have hm : Poly (fun q : Test => (q.1.1.2.2,q.2)) := by fun_prop
  exact (hp.pair ((hm.compose matGet_poly).pair (west_poly.pair across_poly))).compose dotResidT_poly

variable {N p n : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))
  (c : MinorROM.Code (Fin N) (ZMod p) n) (x y : Fin N)

def header : Header := (tally p,tally N,encodeMatZMod A)
def query : Test := ((header A,encode c),tally x.val,tally y.val)

theorem across_eq : across (query A c x y) = List.ofFn fun i => tally (A (c.row i) y).val :=
  colPick_encodeMatZMod_code A c y

theorem east_eq : east (query A c x y) = List.ofFn fun i => tally (right A c y i).val := by
  rw [east,across_eq]
  exact applyTally_zmod_matvec c.middle (fun j => A (c.row j) y)

private theorem tick (l : List Tally) : ruler l = tally l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show () :: ruler l = tally (l.length + 1)
    rw [tally_succ,ih]

theorem west_eq : west (query A c x y) = List.ofFn fun i => tally (left A c x i).val := by
  have hs : slot (query A c x y) = List.ofFn fun j => tally (A x (c.col j)).val :=
    rowPick_encodeMatZMod A c x
  rw [west,hs]
  simp only [query,header,encode,tick,List.length_ofFn]
  rw [transposeT_ofFn (fun i j => tally (c.middle i j).val),
    applyTally_zmod_matvec (fun j i => c.middle i j) (fun j => A x (c.col j))]
  apply congrArg List.ofFn
  funext j
  have he : (∑ i, c.middle i j * A x (c.col i)) = left A c x j :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he]

theorem test_eq : test (query A c x y) = tally (residual A c x y).val := by
  rw [test,west_eq,across_eq]
  simp only [query,header]
  rw [matGet_encodeMatZMod A x y]
  exact dotResidT_zmod (A x y) (left A c x) (fun i => A (c.row i) y)

#print axioms east_poly
#print axioms east_eq
#print axioms test_poly
#print axioms test_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
