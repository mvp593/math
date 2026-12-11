/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP0
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP1
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP2
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP3
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP4
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP5
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP6
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP7
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP8
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP9
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP10
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP11
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP12
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP13
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP14
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP15
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqP16
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN0
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN1
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN2
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN3
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN4
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN5
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN6
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN7
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN8
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN9
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN10
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN11
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN12
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN13
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN14
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN15
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.SlabEqN16
@[expose] public section
namespace CatalanMeasure.GenD.Signed.RouteI.GasEnergy
open CatalanMeasure.GenD.Signed.RouteI.CapSourceData
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem RadP : radOf false coefs Up paT = (-1791747376845107635622681427010161840548913756556005252894546493426228306717216760624676882848923853162423072321653283448834685744233664497877315090940587730506706179161857851709569447473287301520033725359257336643236254778387799195314879617140416133265840506180586305143957307371084134989934949326195979410218623286098542447680384612919600712642489860603039228847298122560763915915012561113304133396157280334293155793347027029476679783897393342484155611657739119530440655800779898378417594691506996987341973148672,590808411167265773888376482744414147704034883015183354285083881303702891103734008858016916053682373755947239629875638495939484479392637293486310896196220600507642509004627927586355767931673840405383806386338652991704298050460823949060263465048640566649352484562007141594721265674250358044597397056776722880005874503135305478674384504954923590357028052546942606798154394148667952367029599586851789692693592692193679353676280727851431105448875650929486880940044140878447981185858789181993382121809239459) := by
  show radOf false coefs Up paT = (-1791747376845107635622681427010161840548913756556005252894546493426228306717216760624676882848923853162423072321653283448834685744233664497877315090940587730506706179161857851709569447473287301520033725359257336643236254778387799195314879617140416133265840506180586305143957307371084134989934949326195979410218623286098542447680384612919600712642489860603039228847298122560763915915012561113304133396157280334293155793347027029476679783897393342484155611657739119530440655800779898378417594691506996987341973148672,590808411167265773888376482744414147704034883015183354285083881303702891103734008858016916053682373755947239629875638495939484479392637293486310896196220600507642509004627927586355767931673840405383806386338652991704298050460823949060263465048640566649352484562007141594721265674250358044597397056776722880005874503135305478674384504954923590357028052546942606798154394148667952367029599586851789692693592692193679353676280727851431105448875650929486880940044140878447981185858789181993382121809239459)
  unfold radOf
  rw [show totOf Up = (sufL ((slabs tsL Up).map mkSl)).1 from rfl,
      show slOf Up = (slabs tsL Up).map mkSl from rfl,
      show slabs tsL Up = [(slabs tsL Up).getD 0 [], (slabs tsL Up).getD 1 [], (slabs tsL Up).getD 2 [], (slabs tsL Up).getD 3 [], (slabs tsL Up).getD 4 [], (slabs tsL Up).getD 5 [], (slabs tsL Up).getD 6 [], (slabs tsL Up).getD 7 [], (slabs tsL Up).getD 8 [], (slabs tsL Up).getD 9 [], (slabs tsL Up).getD 10 [], (slabs tsL Up).getD 11 [], (slabs tsL Up).getD 12 [], (slabs tsL Up).getD 13 [], (slabs tsL Up).getD 14 [], (slabs tsL Up).getD 15 [], (slabs tsL Up).getD 16 []] from by
      have hlen : (slabs tsL Up).length = 17 := by rw [slabs_length]; rfl
      apply List.ext_getElem
      · simp only [List.length_cons, List.length_nil, hlen]
      · intro i h1 h2
        have hi : i < 17 := by omega
        interval_cases i <;> rfl]
  simp only [List.map_cons, List.map_nil]
  rw [slabEqP0]
  rw [slabEqP1]
  rw [slabEqP2]
  rw [slabEqP3]
  rw [slabEqP4]
  rw [slabEqP5]
  rw [slabEqP6]
  rw [slabEqP7]
  rw [slabEqP8]
  rw [slabEqP9]
  rw [slabEqP10]
  rw [slabEqP11]
  rw [slabEqP12]
  rw [slabEqP13]
  rw [slabEqP14]
  rw [slabEqP15]
  rw [slabEqP16]
  decide +kernel
#print axioms RadP
end CatalanMeasure.GenD.Signed.RouteI.GasEnergy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
