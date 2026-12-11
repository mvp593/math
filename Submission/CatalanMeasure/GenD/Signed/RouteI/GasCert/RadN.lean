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
theorem RadN : radOf true (altS true coefs) Un naT = (2849676280812331867384651053377749678754508723507016637099087728553692759152823544133905876297015399220020786002584310031809965690770282574329950641879486612067099488847249749421058366808630405258851777467458504698632468492307308713901258018222757167640147483240994995329704818399502024393575707102687897798129460269848831155801362823255265055678558200721022545605631053204561581705416649910714385228891536099301757687756941930614355451102682489252650343841712040791642874329044366241155130208560853786121534504081,11776772267610376261073981305867558152953014720835535795594063743390831137060898806002163434413989347244859091730045648450779992113558446674919471093097311796871439707987214425828016434333596709958180099886639966770845524733809258477505326604166659699518984134963448751510127053169893012564430485665259201806460985004588854894428342043752752904432617380615546336120054879567509129172271504946998029021952990294284271398697303917384565367039454009571581424184301903811315797651635119531128115357262016749) := by
  show radOf true (altS true coefs) Un naT = (2849676280812331867384651053377749678754508723507016637099087728553692759152823544133905876297015399220020786002584310031809965690770282574329950641879486612067099488847249749421058366808630405258851777467458504698632468492307308713901258018222757167640147483240994995329704818399502024393575707102687897798129460269848831155801362823255265055678558200721022545605631053204561581705416649910714385228891536099301757687756941930614355451102682489252650343841712040791642874329044366241155130208560853786121534504081,11776772267610376261073981305867558152953014720835535795594063743390831137060898806002163434413989347244859091730045648450779992113558446674919471093097311796871439707987214425828016434333596709958180099886639966770845524733809258477505326604166659699518984134963448751510127053169893012564430485665259201806460985004588854894428342043752752904432617380615546336120054879567509129172271504946998029021952990294284271398697303917384565367039454009571581424184301903811315797651635119531128115357262016749)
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
