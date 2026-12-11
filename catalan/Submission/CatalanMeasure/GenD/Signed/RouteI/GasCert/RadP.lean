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
theorem RadP : radOf false coefs Up paT = (-1791747376862813869459749010784422836216495146452224368596609628992339373399385436791981867039796293245326260390774677711565398498875342706630706827749746447502461536581463325247692526584453988595580920823671136593713678063655530271386538088290377198947902270611495533380058565565860949034884609127397714737902027290170980668385935065848160827976779133599781782021695625849994716146642135714817242876719302583505955499924520261164647803319590212042132538855064950274345620272728178025885348946092097233076266701431,178814499994107516841177506201127617640995985153794623663097657004026282880079748799365068552995282978885903195300433540238068658747369320389508397439156733593964715024407095829718040328325307786037574748608061852546471537681021569915140285084543986431784681778064803586111313596177059392897070034918272888004996973438482164238810230801506236979163155743227234117546855112052091060175113719822767630754638871674267074963017423972316650327969716354697577294614017366099108470681655546439134212839949779) := by
  show radOf false coefs Up paT = (-1791747376862813869459749010784422836216495146452224368596609628992339373399385436791981867039796293245326260390774677711565398498875342706630706827749746447502461536581463325247692526584453988595580920823671136593713678063655530271386538088290377198947902270611495533380058565565860949034884609127397714737902027290170980668385935065848160827976779133599781782021695625849994716146642135714817242876719302583505955499924520261164647803319590212042132538855064950274345620272728178025885348946092097233076266701431,178814499994107516841177506201127617640995985153794623663097657004026282880079748799365068552995282978885903195300433540238068658747369320389508397439156733593964715024407095829718040328325307786037574748608061852546471537681021569915140285084543986431784681778064803586111313596177059392897070034918272888004996973438482164238810230801506236979163155743227234117546855112052091060175113719822767630754638871674267074963017423972316650327969716354697577294614017366099108470681655546439134212839949779)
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
