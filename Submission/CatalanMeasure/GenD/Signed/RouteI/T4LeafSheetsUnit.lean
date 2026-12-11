/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.T4LeafDefs

@[expose] public section
namespace CatalanMeasure.GenD.Signed.RouteI.T4LeafSheetsUnit
open CatalanMeasure.GenD.Signed.RouteI.T4Instance
noncomputable section

/-- Unit-circle slope certificate: the largeW cell 0, with the 5/4 rate reduction. -/
theorem largeW_unit_0 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-2992221769 / 1225000000 : ℚ), (5482893 / 9800000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (51 / 500 : ℚ) (1 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (4857806488602500000000000000 : ℚ)) (zs := [6344151779190347340275423, 32677881942957232358634254, 58440483979530556799995323]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the largeW cell 1, with the 5/4 rate reduction. -/
theorem largeW_unit_1 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-122133697 / 50000000 : ℚ), (1119397 / 2000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (1 / 5 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [38985007080671254599562, 61010288263989792927602, 24344327499915813235123]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the largeW cell 2, with the 5/4 rate reduction. -/
theorem largeW_unit_2 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-48852457 / 20000000 : ℚ), (2797641 / 5000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [124339622844576860762287, 109722107228281671558848, 24341018362135777212123]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the largeW cell 3, with the 5/4 rate reduction. -/
theorem largeW_unit_3 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-244265443 / 100000000 : ℚ), (11192143 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [129201374217497154766629, 158394939380818621966094, 48685104914849755763246]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the largeW cell 4, with the 5/4 rate reduction. -/
theorem largeW_unit_4 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-244265737 / 100000000 : ℚ), (11192241 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [336281418513165532495969, 255764768358489427056586, 48685295340864108981246]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the largeW cell 5, with the 5/4 rate reduction. -/
theorem largeW_unit_5 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(264475071 / 400000000 : ℚ)] [(-244267229 / 100000000 : ℚ), (5596307 / 10000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [640731482212519068533801, 353134634255489545526078, 48686020125592208474246]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 0, with the 5/4 rate reduction. -/
theorem firstW_unit_0 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(67761 / 100000 : ℚ), (-10354269 / 27500000 : ℚ), (4096781 / 48400000 : ℚ)] [(-49767 / 20000 : ℚ), (16973379 / 22000000 : ℚ)] [(1096 / 3125 : ℚ), (223 / 22000 : ℚ)] [(1096 / 3125 : ℚ), (223 / 22000 : ℚ)]) (0 / 1 : ℚ) (11 / 50 : ℚ) := by
  refine polyNonneg_of_ints (D := (21025000000000000 : ℚ)) (zs := [789274337808750, -2061370464568950, 1394007462265083]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 1, with the 5/4 rate reduction. -/
theorem firstW_unit_1 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(598872629 / 1000000000 : ℚ)] [(-953609 / 390625 : ℚ), (1114753 / 2000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (11 / 50 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (21025000000000000 : ℚ)) (zs := [121911335504883, -21731960461376, 168270466421168]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 2, with the 5/4 rate reduction. -/
theorem firstW_unit_2 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(598872629 / 1000000000 : ℚ)] [(-24418439 / 10000000 : ℚ), (5593927 / 10000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (841000000000000 : ℚ)) (zs := [10737993658587, 15621754925048, 10533860393323]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 3, with the 5/4 rate reduction. -/
theorem firstW_unit_3 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(598872629 / 1000000000 : ℚ)] [(-122096657 / 50000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [18446804488479, 36678218085694, 21071473328646]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 4, with the 5/4 rate reduction. -/
theorem firstW_unit_4 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(598872629 / 1000000000 : ℚ)] [(-244193317 / 100000000 : ℚ), (11192317 / 20000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [76196495902819, 78821163060986, 21071474169646]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

/-- Unit-circle slope certificate: the firstW cell 5, with the 5/4 rate reduction. -/
theorem firstW_unit_5 : PolyNonneg (wPq ((336450 / 1000000 : ℚ) - 5 / 232) (1 / 10000000 : ℚ) 0 [(598872629 / 1000000000 : ℚ)] [(-244193313 / 100000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [176089133133451, 120964112241278, 21071473328646]) (f := 5) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


end
end CatalanMeasure.GenD.Signed.RouteI.T4LeafSheetsUnit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
