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
  rw [show (totOf Un).pl = (61967049203369338046120301988134711102064742151813327119360624404494099134028907713124778382599636802404956234294048428036233374448744267966007616111085973733181339787759243213842336219795374565043277166555777112673371914784513690018491899354561287806381494532554899803709680434189653270178606976517455130326959235484541308845452552950396541468854052663680440892183414480701780865409842291610462852415062745847635020527512604708468399237761677249261465094371613921831691851952564014017932704152095767952,79640085324961180776936464141773815434608131486979850979804177839732918329563661695638840539708306589117106273462373120519840032965303445383252387115201204033843495551870201961890020531484364686234548908611273010878657905936271685213989073719885019034090820356224201107275507815337251321478691016181168807031484271501198811966081864646132079518138400581049110175024008107317124275017363965459932630115530104529036479179800534827495219090869463519084062562879049597424031437653712038593) from by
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
