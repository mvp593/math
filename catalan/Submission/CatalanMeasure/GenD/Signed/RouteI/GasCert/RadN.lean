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
theorem RadN : radOf true (altS true coefs) Un naT = (2849676280804114293905019640817773979137994978662476357831930676115327208751357931526920833918207614570471198766915312800580106907723682739713114250021431485290315488548867706862493162180606845994121910578246078873839130321723002263577079039880133292285691677513637321119503123476941951286097243573014409161748395456059844300889225344491393236315632037059594831949629505624345834414836677521412796984138780037428230019164809492951534096037627193998321430673171086306126713531978634359993724362890149058493790710526,205235927543610117045937879432109302774279816439503902732943868051669388186791164385560899075671003450516285320924315712708438153753077875418240139430165110081918695682218838192235728104929450135069637120771683503129503592525918544531578593725049665358132888150116990489686960490715950430868690465765789342989885045980583314966794448298212788782292537413711136568863538879547912096105253169002101382184419113268157882348947024282382787418268940827213815585319229573523736011524244133881251535859311492) := by
  show radOf true (altS true coefs) Un naT = (2849676280804114293905019640817773979137994978662476357831930676115327208751357931526920833918207614570471198766915312800580106907723682739713114250021431485290315488548867706862493162180606845994121910578246078873839130321723002263577079039880133292285691677513637321119503123476941951286097243573014409161748395456059844300889225344491393236315632037059594831949629505624345834414836677521412796984138780037428230019164809492951534096037627193998321430673171086306126713531978634359993724362890149058493790710526,205235927543610117045937879432109302774279816439503902732943868051669388186791164385560899075671003450516285320924315712708438153753077875418240139430165110081918695682218838192235728104929450135069637120771683503129503592525918544531578593725049665358132888150116990489686960490715950430868690465765789342989885045980583314966794448298212788782292537413711136568863538879547912096105253169002101382184419113268157882348947024282382787418268940827213815585319229573523736011524244133881251535859311492)
  unfold radOf
  rw [show totOf Un = (sufL ((slabs tsL Un).map mkSl)).1 from rfl,
      show slOf Un = (slabs tsL Un).map mkSl from rfl,
      show slabs tsL Un = [(slabs tsL Un).getD 0 [], (slabs tsL Un).getD 1 [], (slabs tsL Un).getD 2 [], (slabs tsL Un).getD 3 [], (slabs tsL Un).getD 4 [], (slabs tsL Un).getD 5 [], (slabs tsL Un).getD 6 [], (slabs tsL Un).getD 7 [], (slabs tsL Un).getD 8 [], (slabs tsL Un).getD 9 [], (slabs tsL Un).getD 10 [], (slabs tsL Un).getD 11 [], (slabs tsL Un).getD 12 [], (slabs tsL Un).getD 13 [], (slabs tsL Un).getD 14 [], (slabs tsL Un).getD 15 [], (slabs tsL Un).getD 16 []] from by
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
  decide +kernel
#print axioms RadN
end CatalanMeasure.GenD.Signed.RouteI.GasEnergy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
