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
theorem RadP : radOf false coefs Up paT = (-1791747376847875331367347990601927407275020574160421633032480202678210029459256391288004652765888977369917394700062168162147361671766224702910273554716025342722533719159834620702711812004664533695535625455746660016300631608593488664535962828940906107194407638568686073147707541363110897634879401377907492554508582670427126142732241009774521151475550665520013156777666642986857505667286958741578762907469348129228061328132210202679612706023828513937725607485294301796447239769875447648377231511671813203935686589369,40705339182845836899607356252732173070505867947450989188909012763719981645521839572851528205129981882863539161405060279577926506665872665112713757521654727336568035269917358188984117012208100392566420898537989348937718365178676627989901097195431138029666501884976115115375651510411782720543043823429796528365683515172541384052790523576376379727950327029929401170424735490491519120578565429832053897191658923993843494560709362109260388252654877174253999474901279047985439185099002406053596760768791615231604) := by
  show radOf false coefs Up paT = (-1791747376847875331367347990601927407275020574160421633032480202678210029459256391288004652765888977369917394700062168162147361671766224702910273554716025342722533719159834620702711812004664533695535625455746660016300631608593488664535962828940906107194407638568686073147707541363110897634879401377907492554508582670427126142732241009774521151475550665520013156777666642986857505667286958741578762907469348129228061328132210202679612706023828513937725607485294301796447239769875447648377231511671813203935686589369,40705339182845836899607356252732173070505867947450989188909012763719981645521839572851528205129981882863539161405060279577926506665872665112713757521654727336568035269917358188984117012208100392566420898537989348937718365178676627989901097195431138029666501884976115115375651510411782720543043823429796528365683515172541384052790523576376379727950327029929401170424735490491519120578565429832053897191658923993843494560709362109260388252654877174253999474901279047985439185099002406053596760768791615231604)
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
