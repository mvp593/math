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
theorem CompPlP : ballBox (totOf Up).pl 1 (2 ^ 72) (-39541675682036) 2 = true := by
  rw [show (totOf Up).pl = (-713177571656899113240158984984604135342393507624884695703790749265566203364148998096972077464577282403071330681776638493309180076674631842881233108478850097280653364531895431313840578925445928057602671055497413136538873944757158887031148715380013761135800701857738935102761496907342594542444197349358958666015070049167433508362144487728044637256548487234265581019562692517655658997643330301376800434110621013191468826610291869626474626992497861110979442197843175306964587070572736080529302563636048633461676896460,163517400079177187254779518670521349597900416852058733798030379508448845614256375522932529456412446486976462322884823713738722685122813268860400137773923060264036740333342703525367903858596593825250868277203476961173900258462907000190492016863506718322991820784021453056383466769455279901059403840700143489256712520632855209602190106049090541782620189578752694454413382549298661583915373587449015650768418067201507639855918213930199304808782217221608237611810143081050740498567577327113214574) from by
    show (sufL ((slabs tsL Up).map mkSl)).1.pl = _
    rw [show slabs tsL Up = [(slabs tsL Up).getD 0 [], (slabs tsL Up).getD 1 [], (slabs tsL Up).getD 2 [], (slabs tsL Up).getD 3 [], (slabs tsL Up).getD 4 [], (slabs tsL Up).getD 5 [], (slabs tsL Up).getD 6 [], (slabs tsL Up).getD 7 [], (slabs tsL Up).getD 8 [], (slabs tsL Up).getD 9 [], (slabs tsL Up).getD 10 [], (slabs tsL Up).getD 11 [], (slabs tsL Up).getD 12 [], (slabs tsL Up).getD 13 [], (slabs tsL Up).getD 14 [], (slabs tsL Up).getD 15 [], (slabs tsL Up).getD 16 []] from by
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
    rfl]
  decide +kernel
#print axioms CompPlP
end CatalanMeasure.GenD.Signed.RouteI.GasEnergy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
