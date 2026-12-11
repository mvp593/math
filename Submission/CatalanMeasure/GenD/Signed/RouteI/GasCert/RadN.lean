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
theorem RadN : radOf true (altS true coefs) Un naT = (2849676280811588619153080472992814302734804526669485175515346274580475283012502772447488489724033591956292775224214708177968649736721791853616535603835525444207832814168125952877457732743791380910187784093986659434555863849184987023585412420653611775093656696425175527145499750625835892008132011597887888360820938494118609151960506946867573181511776109268447910339129714341701456118226109206371463224734034589432055456715196390257366019741627654729488169301126658500895936214650461135536227635500480736083620838689,205154062494034858324123159201551331860035884987433065744339184458111353027991195151555448974855943694209363311576724371567366899494966206015003511121100902988516343149685188646784854120787528417060181080248725648285881457199603346347786146446993716372607558088560195599831950828083794790365445789490045987116785533257541068628133309602473302237595826771707587096956062996213010910337166137288793658128804670325175423168875879864566709628065631441584389606866391844002255184091156390218444432847831254) := by
  show radOf true (altS true coefs) Un naT = (2849676280811588619153080472992814302734804526669485175515346274580475283012502772447488489724033591956292775224214708177968649736721791853616535603835525444207832814168125952877457732743791380910187784093986659434555863849184987023585412420653611775093656696425175527145499750625835892008132011597887888360820938494118609151960506946867573181511776109268447910339129714341701456118226109206371463224734034589432055456715196390257366019741627654729488169301126658500895936214650461135536227635500480736083620838689,205154062494034858324123159201551331860035884987433065744339184458111353027991195151555448974855943694209363311576724371567366899494966206015003511121100902988516343149685188646784854120787528417060181080248725648285881457199603346347786146446993716372607558088560195599831950828083794790365445789490045987116785533257541068628133309602473302237595826771707587096956062996213010910337166137288793658128804670325175423168875879864566709628065631441584389606866391844002255184091156390218444432847831254)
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
