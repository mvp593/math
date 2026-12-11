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
theorem RadN : radOf true (altS true coefs) Un naT = (24478532860537439264441500788016162711898147303621128533754101354045607351070564974610363194640666658765769416990925967247661617417390769233981859027217612649517809237892661298336262356596128306457290120268538630712473295390863177933081106459115862621509022345147013989304058530219396866996975547627356398676282316669549608132500272591704188853443957782002246150441161227320799794994145985605831441663668922010305095582106517730034303776813745676765547298740115665248755769032880581830887296748056064269038245086938073349384,59886522438363770352290583936804539927554321946258531531061825578855688918530188951692936817244845556778385457668862155800940757785289003054065416470091588779520819279934477978765524146401597184252127983103816909561874240348820928910558164418900109036085298393730454564896523049846010320390652510537315119566460014515491420023898530739003842028488473026887781549684956864741329502479406817726350777441582210910550721806883495447564023523530144453263742183709057924922086283812922802816922221232078659461152390369) := by
  show radOf true (altS true coefs) Un naT = (24478532860537439264441500788016162711898147303621128533754101354045607351070564974610363194640666658765769416990925967247661617417390769233981859027217612649517809237892661298336262356596128306457290120268538630712473295390863177933081106459115862621509022345147013989304058530219396866996975547627356398676282316669549608132500272591704188853443957782002246150441161227320799794994145985605831441663668922010305095582106517730034303776813745676765547298740115665248755769032880581830887296748056064269038245086938073349384,59886522438363770352290583936804539927554321946258531531061825578855688918530188951692936817244845556778385457668862155800940757785289003054065416470091588779520819279934477978765524146401597184252127983103816909561874240348820928910558164418900109036085298393730454564896523049846010320390652510537315119566460014515491420023898530739003842028488473026887781549684956864741329502479406817726350777441582210910550721806883495447564023523530144453263742183709057924922086283812922802816922221232078659461152390369)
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
