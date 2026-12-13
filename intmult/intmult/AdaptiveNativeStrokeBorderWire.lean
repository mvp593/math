/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeResidualWire
import AdaptiveNativeStrokeOuterWire
import AdaptiveNativeStrokeSideWire
import AdaptiveNativeStrokeHeadWire
import AdaptiveNativeStrokeFieldInv

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open SizeMass OuterWire SideWire HeadWireSlim29 FieldInv28
noncomputable section
set_option maxHeartbeats 750000

def pivot (q : Test) := invTally (q.1.1.1,test q)
def corner (q : Test) := outerT (q.1.1.1,pivot q,west q,east q,q.1.2.2.2)
def border (q : Test) : Enc :=
  (q.2.1 :: q.1.2.1, q.2.2 :: q.1.2.2.1,
    headT (q.1.1.1,pivot q,west q) :: sideWire (q.1.1.1,pivot q,east q,corner q))

theorem border_poly : Poly border := by
  have hp : Poly (fun q : Test => q.1.1.1) := by fun_prop
  have hm : Poly (fun q : Test => q.1.2.2.2) := by fun_prop
  have hd : Poly pivot := (hp.pair test_poly).compose invTally_poly
  have hc : Poly corner := (hp.pair (hd.pair (west_poly.pair (east_poly.pair hm)))).compose outerT_poly
  have hh := (hp.pair (hd.pair west_poly)).compose headT_poly
  have hs := (hp.pair (hd.pair (east_poly.pair hc))).compose sideWire_poly
  have hr : Poly (fun q : Test => (q.2.1,q.1.2.1)) := by fun_prop
  have hl : Poly (fun q : Test => (q.2.2,q.1.2.2.1)) := by fun_prop
  exact (hr.compose Poly.cons).pair ((hl.compose Poly.cons).pair ((hh.pair hs).compose Poly.cons))

variable {N p n : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))
  (c : MinorROM.Code (Fin N) (ZMod p) n) (x y : Fin N)

theorem border_eq : border (query A c x y) = encode (grow A c x y) := by
  let d := (residual A c x y)⁻¹
  have hd : pivot (query A c x y) = tally d.val := by
    rw [pivot,test_eq]
    exact invTally_zmod _
  have hc : corner (query A c x y) = List.ofFn fun i => List.ofFn fun j =>
      tally (c.middle i j + right A c y i * d * left A c x j).val := by
    rw [corner,hd,west_eq,east_eq]
    exact outerT_zmod d (right A c y) (left A c x) c.middle
  have hp : (query A c x y).1.1.1 = tally p := rfl
  rw [border,hc,hd,hp,west_eq,east_eq,headT_ofFn,
    sideWire_ofFn (right A c y) d (fun i j => c.middle i j + right A c y i * d * left A c x j)]
  simp only [query,encode,grow,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,Matrix.of_apply,d]

#print axioms border_poly
#print axioms border_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
