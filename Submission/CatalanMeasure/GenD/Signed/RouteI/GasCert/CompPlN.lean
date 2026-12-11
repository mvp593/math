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
theorem CompPlN : ballBox (totOf Un).pl 1 (2 ^ 72) (29512640381580) 2 = true := by
  rw [show (totOf Un).pl = (532292899516188319834510473441364728451552371233421814149207540494883262411272158692946146241026431055614602349208503291711663692562157318362926301768073920456657768851779061450325537128514803137862200510041215317594879008088770371787408685937528479112104198233852203962979793886911282113993138085959819515803415407062535270104508466483322911680471917575138361253577654456453943891787700557969266245091138222407104424219910610901294777951315464055370465466743270930010833840967807013174516721785324955076946447368,684103123842715607812971969117590489441563902624492619538425000611641627200229753865553451890812332359598561917354650478364358921475080401274382377547441911570362181155207978126465353062987769325429377895595820717302575860736262296329779666656478443263515165047588027598950587457331803272567520550774253674511119576872067444376750139827671788853751738594706651143257901671531814123934576127558568489418933001311346320936456401774801935183278396039062241155258629462809848515100156865195367566935) from by
    show (sufL ((slabs tsL Un).map mkSl)).1.pl = _
    rw [show slabs tsL Un = [(slabs tsL Un).getD 0 [], (slabs tsL Un).getD 1 [], (slabs tsL Un).getD 2 [], (slabs tsL Un).getD 3 [], (slabs tsL Un).getD 4 [], (slabs tsL Un).getD 5 [], (slabs tsL Un).getD 6 [], (slabs tsL Un).getD 7 [], (slabs tsL Un).getD 8 [], (slabs tsL Un).getD 9 [], (slabs tsL Un).getD 10 [], (slabs tsL Un).getD 11 [], (slabs tsL Un).getD 12 [], (slabs tsL Un).getD 13 [], (slabs tsL Un).getD 14 [], (slabs tsL Un).getD 15 [], (slabs tsL Un).getD 16 []] from by
      have hlen : (slabs tsL Un).length = 17 := by rw [slabs_length]; rfl
      apply List.ext_getElem
      · simp only [List.length_cons, List.length_nil, hlen]
      · intro i h1 h2
        have hi : i < 17 := by omega
        interval_cases i <;> rfl]
    simp only [List.map_cons, List.map_nil]
    rw [slabEqN0]
    rw [slabEqN1]
    rw [slabEqN2]
    rw [slabEqN3]
    rw [slabEqN4]
    rw [slabEqN5]
    rw [slabEqN6]
    rw [slabEqN7]
    rw [slabEqN8]
    rw [slabEqN9]
    rw [slabEqN10]
    rw [slabEqN11]
    rw [slabEqN12]
    rw [slabEqN13]
    rw [slabEqN14]
    rw [slabEqN15]
    rw [slabEqN16]
    rfl]
  decide +kernel
#print axioms CompPlN
end CatalanMeasure.GenD.Signed.RouteI.GasEnergy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
