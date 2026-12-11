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
theorem RadP : radOf false coefs Up paT = (-15390992772637151667482001259735005770776099669886528396650491799254870109324870761376444032855263975574221324075065915155387110331066067313740247168731326950466196630302905851881006888282556075688472481191160349780928917322272627994600565877668740128774944112854984030778041499014274153002005724290986666269911843606222082932627335078704093980872120692716529761920054101000843020085670006636017041193573157316826716587787850879580970837242735458287838866939615330842224808795646877098924922991225044561574698966844585390818,227425989503257873251729602969223493932749315487888553524240709263918845771614158013059890938503274393157625716598799426166440637281772920294847557115359709963221601259168913616536449267761699620683274862190749836115474497237309012787348020316762470133665745982168328738220452427241002783329358271624804631635462141427808431753043278571343405816998181088611919366267516539429852633965298229918584107892651851142412775898181689047079203938509766791642450352935770389246601430671964588858555553492767997146614691156478) := by
  show radOf false coefs Up paT = (-15390992772637151667482001259735005770776099669886528396650491799254870109324870761376444032855263975574221324075065915155387110331066067313740247168731326950466196630302905851881006888282556075688472481191160349780928917322272627994600565877668740128774944112854984030778041499014274153002005724290986666269911843606222082932627335078704093980872120692716529761920054101000843020085670006636017041193573157316826716587787850879580970837242735458287838866939615330842224808795646877098924922991225044561574698966844585390818,227425989503257873251729602969223493932749315487888553524240709263918845771614158013059890938503274393157625716598799426166440637281772920294847557115359709963221601259168913616536449267761699620683274862190749836115474497237309012787348020316762470133665745982168328738220452427241002783329358271624804631635462141427808431753043278571343405816998181088611919366267516539429852633965298229918584107892651851142412775898181689047079203938509766791642450352935770389246601430671964588858555553492767997146614691156478)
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
