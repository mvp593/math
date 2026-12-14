/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Polar
set_option maxHeartbeats 4000000
section Src_MarkedGram15

namespace Distinct67.MarkedGram
def markedSpecs9 : List (Nat × Nat) :=
  [(1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
def basis15 : List (Nat × Nat) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] ++ markedSpecs9
def G15 (i j : Fin 15) : Rat :=
  let (j1, c1) := basis15[i.val]!
  let (j2, c2) := basis15[j.val]!
  Q_marked j1 c1 j2 c2 (1 / 2)
def G15_ref_tbl : Array (Array Rat) := #[
  #[(13 : Rat) / 64, (3 : Rat) / 32, (23 : Rat) / 512, (7 : Rat) / 320, (11 : Rat) / 1024, (19 : Rat) / 3584, (-31 : Rat) / 15360, (-53 : Rat) / 86016, (-17 : Rat) / 81920, (-173 : Rat) / 430080, (-11 : Rat) / 107520, (-61 : Rat) / 2064384, (-23 : Rat) / 229376, (-451 : Rat) / 20643840, (-19 : Rat) / 3440640],
  #[(3 : Rat) / 32, (3 : Rat) / 64, (3 : Rat) / 128, (3 : Rat) / 256, (3 : Rat) / 512, (3 : Rat) / 1024, (-1 : Rat) / 4096, (-17 : Rat) / 143360, (-57 : Rat) / 1146880, (-3 : Rat) / 71680, (-1 : Rat) / 57344, (-11 : Rat) / 1720320, (-3 : Rat) / 327680, (-23 : Rat) / 6881280, (-1 : Rat) / 917504],
  #[(23 : Rat) / 512, (3 : Rat) / 128, (743 : Rat) / 61440, (19 : Rat) / 3072, (541 : Rat) / 172032, (137 : Rat) / 86016, (1 : Rat) / 43008, (-151 : Rat) / 4423680, (-71 : Rat) / 3440640, (949 : Rat) / 30965760, (1 : Rat) / 3096576, (-541 : Rat) / 389283840, (2573 : Rat) / 206438400, (1181 : Rat) / 1089994752, (-23 : Rat) / 1135411200],
  #[(7 : Rat) / 320, (3 : Rat) / 256, (19 : Rat) / 3072, (577 : Rat) / 179200, (17 : Rat) / 10240, (1097 : Rat) / 1290240, (3371 : Rat) / 77414400, (-187 : Rat) / 12902400, (-74621 : Rat) / 6812467200, (611 : Rat) / 19353600, (11 : Rat) / 4423680, (-611 : Rat) / 1703116800, (57293 : Rat) / 4541644800, (2821 : Rat) / 1946419200, (5419 : Rat) / 39360921600],
  #[(11 : Rat) / 1024, (3 : Rat) / 512, (541 : Rat) / 172032, (17 : Rat) / 10240, (383 : Rat) / 442368, (11 : Rat) / 24576, (113 : Rat) / 3870720, (-1739 : Rat) / 227082240, (-479 : Rat) / 77856768, (43069 : Rat) / 2043740160, (269 : Rat) / 145981440, (-9683 : Rat) / 70849658880, (15769 : Rat) / 1816657920, (28999 : Rat) / 28339863552, (108707 : Rat) / 991895224320],
  #[(19 : Rat) / 3584, (3 : Rat) / 1024, (137 : Rat) / 86016, (1097 : Rat) / 1290240, (11 : Rat) / 24576, (6179 : Rat) / 26492928, (11101 : Rat) / 681246720, (-2951 : Rat) / 681246720, (-569521 : Rat) / 165315870720, (1399 : Rat) / 113541120, (10229 : Rat) / 9537454080, (-2657 : Rat) / 35424829440, (576817 : Rat) / 110210580480, (606611 : Rat) / 991895224320, (967 : Rat) / 14694744064],
  #[(-31 : Rat) / 15360, (-1 : Rat) / 4096, (1 : Rat) / 43008, (3371 : Rat) / 77414400, (113 : Rat) / 3870720, (11101 : Rat) / 681246720, (9323 : Rat) / 46448640, (1001 : Rat) / 16588800, (45139 : Rat) / 2270822400, (15863 : Rat) / 464486400, (9301 : Rat) / 1021870080, (4961 : Rat) / 1857945600, (9629 : Rat) / 1362493440, (20077 : Rat) / 11678515200, (72229 : Rat) / 157443686400],
  #[(-53 : Rat) / 86016, (-17 : Rat) / 143360, (-151 : Rat) / 4423680, (-187 : Rat) / 12902400, (-1739 : Rat) / 227082240, (-2951 : Rat) / 681246720, (1001 : Rat) / 16588800, (529 : Rat) / 25804800, (100237 : Rat) / 13624934400, (41869 : Rat) / 5109350400, (13241 : Rat) / 5109350400, (60257 : Rat) / 70849658880, (1721 : Rat) / 1362493440, (855167 : Rat) / 2125489766400, (2484941 : Rat) / 19837904486400],
  #[(-17 : Rat) / 81920, (-57 : Rat) / 1146880, (-71 : Rat) / 3440640, (-74621 : Rat) / 6812467200, (-479 : Rat) / 77856768, (-569521 : Rat) / 165315870720, (45139 : Rat) / 2270822400, (100237 : Rat) / 13624934400, (330761 : Rat) / 118082764800, (3467 : Rat) / 1634992128, (5543 : Rat) / 7084965888, (29047 : Rat) / 103322419200, (2683 : Rat) / 13624934400, (28811 : Rat) / 300574310400, (2371 : Rat) / 67475865600],
  #[(-173 : Rat) / 430080, (-3 : Rat) / 71680, (949 : Rat) / 30965760, (611 : Rat) / 19353600, (43069 : Rat) / 2043740160, (1399 : Rat) / 113541120, (15863 : Rat) / 464486400, (41869 : Rat) / 5109350400, (3467 : Rat) / 1634992128, (25273 : Rat) / 2554675200, (135413 : Rat) / 61312204800, (97219 : Rat) / 177124147200, (179 : Rat) / 63866880, (151783 : Rat) / 265686220800, (2605007 : Rat) / 19837904486400],
  #[(-11 : Rat) / 107520, (-1 : Rat) / 57344, (1 : Rat) / 3096576, (11 : Rat) / 4423680, (269 : Rat) / 145981440, (10229 : Rat) / 9537454080, (9301 : Rat) / 1021870080, (13241 : Rat) / 5109350400, (5543 : Rat) / 7084965888, (135413 : Rat) / 61312204800, (989 : Rat) / 1703116800, (221927 : Rat) / 1352584396800, (8999 : Rat) / 16868966400, (3871289 : Rat) / 29756856729600, (2032291 : Rat) / 59513713459200],
  #[(-61 : Rat) / 2064384, (-11 : Rat) / 1720320, (-541 : Rat) / 389283840, (-611 : Rat) / 1703116800, (-9683 : Rat) / 70849658880, (-2657 : Rat) / 35424829440, (4961 : Rat) / 1857945600, (60257 : Rat) / 70849658880, (29047 : Rat) / 103322419200, (97219 : Rat) / 177124147200, (221927 : Rat) / 1352584396800, (126257 : Rat) / 2479738060800, (1098413 : Rat) / 9918952243200, (950567 : Rat) / 29756856729600, (2974043 : Rat) / 317406471782400],
  #[(-23 : Rat) / 229376, (-3 : Rat) / 327680, (2573 : Rat) / 206438400, (57293 : Rat) / 4541644800, (15769 : Rat) / 1816657920, (576817 : Rat) / 110210580480, (9629 : Rat) / 1362493440, (1721 : Rat) / 1362493440, (2683 : Rat) / 13624934400, (179 : Rat) / 63866880, (8999 : Rat) / 16868966400, (1098413 : Rat) / 9918952243200, (338909 : Rat) / 354248294400, (67987 : Rat) / 396758089728, (623983 : Rat) / 18034458624000],
  #[(-451 : Rat) / 20643840, (-23 : Rat) / 6881280, (1181 : Rat) / 1089994752, (2821 : Rat) / 1946419200, (28999 : Rat) / 28339863552, (606611 : Rat) / 991895224320, (20077 : Rat) / 11678515200, (855167 : Rat) / 2125489766400, (28811 : Rat) / 300574310400, (151783 : Rat) / 265686220800, (3871289 : Rat) / 29756856729600, (950567 : Rat) / 29756856729600, (67987 : Rat) / 396758089728, (5407343 : Rat) / 148784283648000, (30649 : Rat) / 3627502534656],
  #[(-19 : Rat) / 3440640, (-1 : Rat) / 917504, (-23 : Rat) / 1135411200, (5419 : Rat) / 39360921600, (108707 : Rat) / 991895224320, (967 : Rat) / 14694744064, (72229 : Rat) / 157443686400, (2484941 : Rat) / 19837904486400, (2371 : Rat) / 67475865600, (2605007 : Rat) / 19837904486400, (2032291 : Rat) / 59513713459200, (2974043 : Rat) / 317406471782400, (623983 : Rat) / 18034458624000, (30649 : Rat) / 3627502534656, (9852487 : Rat) / 4496591683584000],
]
def L15_cert_tbl : Array (Array Rat) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(6 : Rat) / 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(23 : Rat) / 104, (3 : Rat) / 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(7 : Rat) / 65, (9 : Rat) / 20, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(11 : Rat) / 208, (1 : Rat) / 4, (5 : Rat) / 7, (5 : Rat) / 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(19 : Rat) / 728, (15 : Rat) / 112, (25 : Rat) / 56, (25 : Rat) / 24, (3 : Rat) / 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(-31 : Rat) / 3120, (61 : Rat) / 320, (-79 : Rat) / 224, (-193 : Rat) / 288, (3 : Rat) / 40, (7 : Rat) / 60, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(-53 : Rat) / 17472, (103 : Rat) / 2240, (-43 : Rat) / 252, (-41 : Rat) / 288, (9 : Rat) / 88, (2 : Rat) / 15, (196505 : Rat) / 432871, 1, 0, 0, 0, 0, 0, 0, 0],
  #[(-17 : Rat) / 16640, (229 : Rat) / 17920, (-1 : Rat) / 14, (-17 : Rat) / 1584, (-39 : Rat) / 880, (-317 : Rat) / 1560, (24340055 : Rat) / 135055752, (88658289415401 : Rat) / 125889947767532, 1, 0, 0, 0, 0, 0, 0],
  #[(-173 : Rat) / 87360, (67 : Rat) / 1680, (13 : Rat) / 144, (-61 : Rat) / 144, (-217 : Rat) / 660, (1 : Rat) / 30, (238492 : Rat) / 1298613, (-2052090298337 : Rat) / 2420960533991, (-71940447050352302422 : Rat) / 147443177367434981891, 1, 0, 0, 0, 0, 0],
  #[(-11 : Rat) / 21840, (37 : Rat) / 4480, (19 : Rat) / 4032, (-79 : Rat) / 576, (221 : Rat) / 2640, (13 : Rat) / 120, (186595 : Rat) / 2597226, (-380441978534 : Rat) / 2420960533991, (-151187138471524692680 : Rat) / 147443177367434981891, (840210564233795276899998 : Rat) / 2226624685164269587827157, 1, 0, 0, 0, 0],
  #[(-61 : Rat) / 419328, (9 : Rat) / 4480, (-7 : Rat) / 3168, (-23 : Rat) / 576, (777 : Rat) / 11440, (-1 : Rat) / 12, (844091 : Rat) / 33763938, (-1548101251703 : Rat) / 251779895535064, (-253820191795381599817 : Rat) / 589772709469739927564, (29384683858985800974455751 : Rat) / 231568967257084037134024328, (372986804161611885622400343 : Rat) / 620920521692539014741244684, 1, 0, 0, 0],
  #[(-23 : Rat) / 46592, (369 : Rat) / 35840, (1403 : Rat) / 26880, (-67 : Rat) / 2816, (-1593 : Rat) / 3520, (-81 : Rat) / 416, (3782953 : Rat) / 90037168, (-86144363505039 : Rat) / 251779895535064, (147758792001721074003 : Rat) / 294886354734869963782, (1599540645325747360139511 : Rat) / 4453249370328539175654314, (-27029836536112172278809605331 : Rat) / 24836820867701560589649787360, (-2891481674040149236073093585211 : Rat) / 16851821899889095037524875452816, 1, 0, 0],
  #[(-451 : Rat) / 4193280, (67 : Rat) / 35840, (1171 : Rat) / 177408, (-103 : Rat) / 4224, (-1751 : Rat) / 22880, (371 : Rat) / 2080, (3910327 : Rat) / 270111504, (-41029597649593 : Rat) / 503559791070128, (-328311968363956186705 : Rat) / 2359090837878959710256, (10134744149421752040674841 : Rat) / 84206897184394195321463392, (-5710483194475136890418426931 : Rat) / 198694566941612484717198298880, (-17740864611228880549585695947385 : Rat) / 16851821899889095037524875452816, (2459658060303325919869428199470464199 : Rat) / 8150157947574709066584511633799556670, 1, 0],
  #[(-19 : Rat) / 698880, (29 : Rat) / 71680, (971 : Rat) / 1182720, (-3659 : Rat) / 439296, (-1367 : Rat) / 183040, (113 : Rat) / 1664, (5664843 : Rat) / 1260520352, (-16156609115919 : Rat) / 1007119582140256, (-436918916492745297111 : Rat) / 4718181675757919420512, (472256311974796344196328649 : Rat) / 12967862166396706079505362368, (205095803685799777544111340873 : Rat) / 2781723937182574786040776184320, (-63026805331054998375380791974993 : Rat) / 269629150398225520600398007245056, (37823946291018445278869712411940874443 : Rat) / 456408845064183707728732651492775173520, (6785223428958822541694276036896873143178152 : Rat) / 12809311135979388334324439520674870725708001, 1],
]
def d15_cert_tbl : Array Rat := #[
  (13 : Rat) / 64, (3 : Rat) / 832, (1 : Rat) / 7680, (1 : Rat) / 268800, (1 : Rat) / 10838016, (1 : Rat) / 476872704, (432871 : Rat) / 13624934400, (2420960533991 : Rat) / 4087202412213043200, (147443177367434981891 : Rat) / 15452617700088017998656307200, (202420425924024507984287 : Rat) / 1643648415839072447342778777600, (11940779263318057975793167 : Rat) / 3412981717738180465281755924643840, (1053238868743068439845304715801 : Rat) / 6351346032787721749751536414231933747200, (815015794757470906658451163379955667 : Rat) / 620851833219101064485079877180179550411161600, (12809311135979388334324439520674870725708001 : Rat) / 366871280966363726118149466003275842707946922311680000, (996180214081323807956967216792338976214157627887139 : Rat) / 251589120734885769531532029471308297608692170107881271590912000
]
def G15_ref (i j : Fin 15) : Rat := (G15_ref_tbl[i.val]!)[j.val]!
def L15 (i j : Fin 15) : Rat := (L15_cert_tbl[i.val]!)[j.val]!
def d15 (k : Fin 15) : Rat := d15_cert_tbl[k.val]!
def Qf_hom (r : Fin 5) (j1 c1 j2 c2 : Nat) : Rat :=
  let u := U_coeff j1 c1 j2 c2 1
  let v := U_coeff j2 c2 j1 c1 1
  match r with
  | ⟨0, _⟩ => u 0 0 0 / 12
  | ⟨1, _⟩ => (u 0 0 1 + u 1 0 0) / 3
  | ⟨2, _⟩ => (u 0 1 1 + v 0 1 1) / 2 + u 1 0 1
  | ⟨3, _⟩ => u 0 1 2 + v 0 1 2 + u 1 1 1 + v 1 1 1 - u 0 0 3 - u 3 0 0
  | ⟨4, _⟩ => u 0 2 2 + v 0 2 2 + u 1 1 2 + v 1 1 2 + u 2 1 1 + v 2 1 1
      - u 0 1 3 - v 0 1 3 - u 1 0 3 - 2 * u 2 0 2 - u 3 0 1
def Q_hom (r : Fin 5) (j1 c1 j2 c2 : Nat) : Rat :=
  (Qf_hom r j1 c1 j2 c2 + Qf_hom r j2 c2 j1 c1) / 2
theorem Q_hom_symm (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    Q_hom r j1 c1 j2 c2 = Q_hom r j2 c2 j1 c1 := by
  unfold Q_hom
  rw [Rat.add_comm]
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero a
private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rat_mul_sub_g15 (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rat_div_mul (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]
private theorem rat_mul_div (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem rat_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem rat_mul_left_cancel_g15 {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : c⁻¹ * (c * a) = c⁻¹ * (c * b) := congrArg (c⁻¹ * ·) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm c⁻¹ c, Rat.mul_inv_cancel c hc,
      Rat.one_mul, Rat.one_mul] at h1
  exact h1
private theorem rat_natCast_eq_intCast_g15 (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl
private theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  rw [← rat_natCast_eq_intCast_g15 (a * b), Int.natCast_mul, Rat.intCast_mul]; rfl
private theorem rat_natCast_ne_zero_g15 {n : Nat} (hn : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro h; exact hn (Rat.natCast_inj.mp (by simpa using h))
private theorem rat_eq_num_div_den_g15 (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    simpa [Rat.divInt] using Rat.divInt_eq_div q.num q.den
  exact h
private theorem rat_div_mul_cancel_g15 {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb, Rat.mul_one]
private theorem qpow_one (e : Nat) : qpow 1 e = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [qpow, ih, Rat.one_mul]
private theorem qpow_half_mul_g15 (e : Nat) : qpow (1 / 2) e * ((2 ^ e : Nat) : Rat) = 1 := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
    simp only [qpow, Nat.pow_succ]
    have h2 : (((2 ^ e * 2 : Nat) : Rat)) = ((2 ^ e : Nat) : Rat) * (2 : Rat) := by
      rw [← rat_natCast_eq_intCast_g15 (2 ^ e * 2), Int.natCast_mul, Rat.intCast_mul]; rfl
    rw [h2]
    have hhalf : ((1 : Rat) / 2) * (2 : Rat) = 1 := by decide +kernel
    calc ((1 : Rat) / 2) * qpow (1 / 2) e * (((2 ^ e : Nat) : Rat) * (2 : Rat))
        = ((1 : Rat) / 2) * (qpow (1 / 2) e * ((2 ^ e : Nat) : Rat)) * (2 : Rat) := by
          simp only [Rat.mul_assoc]
      _ = ((1 : Rat) / 2) * 1 * (2 : Rat) := by rw [ih]
      _ = ((1 : Rat) / 2) * (2 : Rat) := by rw [Rat.mul_one]
      _ = 1 := hhalf
private theorem qpow_half_g15 (e : Nat) : qpow (1 / 2) e = (1 : Rat) / ((2 ^ e : Nat) : Rat) := by
  have hne : ((2 ^ e : Nat) : Rat) ≠ 0 :=
    rat_natCast_ne_zero_g15 (Nat.ne_of_gt (Nat.pow_pos (a := 2) (n := e) (by decide)))
  have h1 : ((2 ^ e : Nat) : Rat) * qpow (1 / 2) e
      = ((2 ^ e : Nat) : Rat) * ((1 : Rat) / ((2 ^ e : Nat) : Rat)) := by
    rw [Rat.mul_comm, qpow_half_mul_g15, Rat.mul_comm, rat_div_mul_cancel_g15 hne]
  exact rat_mul_left_cancel_g15 hne h1
private theorem B_diag_hom (a p q : Nat) (th : Rat) :
    B_diag a p q th = B_diag a p q 1 * qpow th (a + p + q + 2) := by
  unfold B_diag; rw [qpow_one, Rat.mul_one]
private theorem B_left_hom (a p q : Nat) (th : Rat) :
    B_left a p q th = B_left a p q 1 * qpow th (a + p + q + 2) := by
  unfold B_left; rw [qpow_one, Rat.mul_one]
private theorem B_right_hom (b p q : Nat) (th : Rat) :
    B_right b p q th = B_right b p q 1 * qpow th (b + p + q + 2) := by
  unfold B_right
  have heq : b + q + p + 2 = b + p + q + 2 := by omega
  rw [B_left_hom, heq]
private theorem B_A1_hom (a b p q : Nat) (th : Rat) :
    B_A1 a b p q th = B_A1 a b p q 1 * qpow th (a + b + p + q + 3) := by
  unfold B_A1; rw [qpow_one, Rat.mul_one]
private theorem B_A2_hom (a b p q : Nat) (th : Rat) :
    B_A2 a b p q th = B_A2 a b p q 1 * qpow th (a + b + p + q + 3) := by
  unfold B_A2
  have heq : b + a + q + p + 3 = a + b + p + q + 3 := by omega
  rw [B_A1_hom, heq]
private theorem B_B1_hom (a b p q : Nat) (th : Rat) :
    B_B1 a b p q th = B_B1 a b p q 1 * qpow th (a + b + p + q + 3) := by
  unfold B_B1; rw [qpow_one, Rat.mul_one]
private theorem B_B2_hom (a b p q : Nat) (th : Rat) :
    B_B2 a b p q th = B_B2 a b p q 1 * qpow th (a + b + p + q + 3) := by
  unfold B_B2
  have heq : b + a + q + p + 3 = a + b + p + q + 3 := by omega
  rw [B_B1_hom, heq]
private theorem B_B3_hom (a b p q : Nat) (th : Rat) :
    B_B3 a b p q th = B_B3 a b p q 1 * qpow th (a + b + p + q + 3) := by
  unfold B_B3; rw [qpow_one, Rat.mul_one]
private theorem U_pair_contrib_hom (c1 c2 p q remB remA remC : Nat) (th : Rat) :
    U_pair_contrib c1 c2 p q remB remA remC th =
      U_pair_contrib c1 c2 p q remB remA remC 1 * qpow th (p + q + c1 + c2 + remB + remA + remC + 1) := by
  unfold U_pair_contrib
  split
  · rename_i h00
    have hc : c1 = 0 ∧ c2 = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h00; exact h00
    split
    · rename_i hr
      have hrems : remB = 0 ∧ remA = 0 ∧ remC = 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact ⟨hr.1.1, hr.1.2, hr.2⟩
      have he : p + q + 1 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
      rw [he, qpow_one, rat_div_mul, Rat.one_mul]
    · simp only [Rat.zero_mul]
  · split
    · rename_i h10
      have hc : c1 > 0 ∧ c2 = 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h10; exact h10
      split
      · rename_i hAC
        have hrems : remA = 0 ∧ remC = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hAC; exact hAC
        have he1 : c1 - 1 + remB + p + q + 2 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
        dsimp only
        rw [B_left_hom, he1, ← Rat.mul_assoc]
        split
        · rename_i hB
          have he2 : c1 - 1 + p + q + 2 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
          rw [B_diag_hom, he2, ← rat_sub_mul]
        · rw [rat_sub_zero, rat_sub_zero]
      · simp only [Rat.zero_mul]
    · split
      · rename_i h01
        have hc : c1 = 0 ∧ c2 > 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h01; exact h01
        split
        · rename_i hB
          split
          · rename_i hAC
            have hrems : remA = 0 ∧ remC = 0 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hAC; exact hAC
            have he : c2 - 1 + p + q + 2 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
            rw [B_right_hom, B_diag_hom, he, ← rat_sub_mul]
          · split
            · rename_i hA
              have he : c2 - 1 + remC + p + q + 2 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
              rw [B_right_hom, he, ← Rat.mul_assoc]
            · split
              · rename_i hC
                have he : c2 - 1 + remA + p + q + 2 = p + q + c1 + c2 + remB + remA + remC + 1 := by omega
                rw [B_right_hom, he, ← Rat.mul_assoc]
              · simp only [Rat.zero_mul]
        · simp only [Rat.zero_mul]
      · rename_i h1 h2 h3
        have hc1 : c1 > 0 := by
          by_cases hz : c1 = 0
          · by_cases hz2 : c2 = 0
            · exfalso; exact h1 (by simp [hz, hz2])
            · exfalso; exact h3 (by simp [hz]; omega)
          · omega
        have hc2 : c2 > 0 := by
          by_cases hz2 : c2 = 0
          · exfalso; exact h2 (by simp [hz2]; omega)
          · omega
        let E := p + q + c1 + c2 + remB + remA + remC + 1
        dsimp only
        have htA : (if (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1 == 0 then 0 else
              (signPow remB / (fact remB : Rat)) * (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1
                * (B_A1 (c1 - 1 + remB) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q th
                  + B_A2 (c1 - 1 + remB) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q th))
            = (if (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1 == 0 then 0 else
              (signPow remB / (fact remB : Rat)) * (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1
                * (B_A1 (c1 - 1 + remB) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q 1
                  + B_A2 (c1 - 1 + remB) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q 1)) * qpow th E := by
          by_cases hAC : (remA = 0 && remC = 0) = true
          · have hr : remA = 0 ∧ remC = 0 := by simpa [Bool.and_eq_true] using hAC
            have he : c1 - 1 + remB + (c2 - 1 + 0) + p + q + 3 = E := by omega
            simp only [hAC, ↓reduceIte]
            split
            · simp only [Rat.zero_mul]
            · rw [B_A1_hom, B_A2_hom, he, ← Rat.add_mul, ← Rat.mul_assoc]
          · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
            by_cases hA : remA = 0
            · have he : c1 - 1 + remB + (c2 - 1 + remC) + p + q + 3 = E := by omega
              simp only [hA, ↓reduceIte]
              split
              · simp only [Rat.zero_mul]
              · rw [B_A1_hom, B_A2_hom, he, ← Rat.add_mul, ← Rat.mul_assoc]
            · simp only [hA, ↓reduceIte]
              by_cases hC : remC = 0
              · have he : c1 - 1 + remB + (c2 - 1 + remA) + p + q + 3 = E := by omega
                simp only [hC, ↓reduceIte]
                split
                · simp only [Rat.zero_mul]
                · rw [B_A1_hom, B_A2_hom, he, ← Rat.add_mul, ← Rat.mul_assoc]
              · simp only [hC, ↓reduceIte, beq_self_eq_true, Rat.zero_mul]
        have htB1 : (if remA = 0 && remC = 0 then (signPow remB / (fact remB : Rat)) * B_B1 (c1 - 1 + remB) (c2 - 1) p q th else 0)
            = (if remA = 0 && remC = 0 then (signPow remB / (fact remB : Rat)) * B_B1 (c1 - 1 + remB) (c2 - 1) p q 1 else 0) * qpow th E := by
          split
          · rename_i hAC
            have hr : remA = 0 ∧ remC = 0 := by simpa [Bool.and_eq_true] using hAC
            have he : c1 - 1 + remB + (c2 - 1) + p + q + 3 = E := by omega
            rw [B_B1_hom, he, ← Rat.mul_assoc]
          · simp only [Rat.zero_mul]
        have htB2 : (if remB = 0 && !((if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1 == 0) then
              (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1
                * B_B2 (c1 - 1) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q th else 0)
            = (if remB = 0 && !((if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1 == 0) then
              (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).1
                * B_B2 (c1 - 1) (c2 - 1 + (if remA = 0 && remC = 0 then (1, 0) else if remA = 0 then (signPow remC / (fact remC : Rat), remC) else if remC = 0 then (signPow remA / (fact remA : Rat), remA) else (0, 0)).2) p q 1 else 0) * qpow th E := by
          by_cases hB : remB = 0
          · simp only [hB, decide_true, Bool.true_and]
            by_cases hAC : (remA = 0 && remC = 0) = true
            · have hr : remA = 0 ∧ remC = 0 := by simpa [Bool.and_eq_true] using hAC
              have he : c1 - 1 + (c2 - 1 + 0) + p + q + 3 = E := by omega
              simp only [hAC, ↓reduceIte]
              split
              · rw [B_B2_hom, he, ← Rat.mul_assoc]
              · simp only [Rat.zero_mul]
            · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
              by_cases hA : remA = 0
              · have he : c1 - 1 + (c2 - 1 + remC) + p + q + 3 = E := by omega
                simp only [hA, ↓reduceIte]
                split
                · rw [B_B2_hom, he, ← Rat.mul_assoc]
                · simp only [Rat.zero_mul]
              · simp only [hA, ↓reduceIte]
                by_cases hC : remC = 0
                · have he : c1 - 1 + (c2 - 1 + remA) + p + q + 3 = E := by omega
                  simp only [hC, ↓reduceIte]
                  split
                  · rw [B_B2_hom, he, ← Rat.mul_assoc]
                  · simp only [Rat.zero_mul]
                · simp only [hC, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, Rat.zero_mul]
          · simp only [hB, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
        have htB3D : (if remB = 0 && remA = 0 && remC = 0 then B_B3 (c1 - 1) (c2 - 1) p q th + B_diag (c1 + c2 - 1) p q th else 0)
            = (if remB = 0 && remA = 0 && remC = 0 then B_B3 (c1 - 1) (c2 - 1) p q 1 + B_diag (c1 + c2 - 1) p q 1 else 0) * qpow th E := by
          split
          · rename_i hr
            have hrems : remB = 0 ∧ remA = 0 ∧ remC = 0 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact ⟨hr.1.1, hr.1.2, hr.2⟩
            have he1 : c1 - 1 + (c2 - 1) + p + q + 3 = E := by omega
            have he2 : c1 + c2 - 1 + p + q + 2 = E := by omega
            rw [B_B3_hom, B_diag_hom, he1, he2, ← Rat.add_mul]
          · simp only [Rat.zero_mul]
        rw [htA, htB1, htB2, htB3D, ← rat_sub_mul, ← rat_sub_mul, ← Rat.add_mul]
private theorem U_coeff_hom {j1 c1 j2 c2 : Nat} (hj1 : 1 ≤ j1) (hj2 : 1 ≤ j2)
    (th : Rat) (iB jA kC : Nat) :
    U_coeff j1 c1 j2 c2 th iB jA kC =
      U_coeff j1 c1 j2 c2 1 iB jA kC * qpow th (j1 + c1 + j2 + c2 - 1 + (iB + jA + kC)) := by
  let E := j1 + c1 + j2 + c2 - 1 + (iB + jA + kC)
  have hK : ∀ (p remB : Nat) (hc : Rat) (acc1 acc_th : Rat),
      p + remB = j1 - 1 + iB → acc_th = acc1 * qpow th E →
      (K_terms j2).foldl (fun acc2 (kjA, kkC, kc, q) =>
          if kjA > jA || kkC > kC then acc2
          else acc2 + hc * kc * U_pair_contrib c1 c2 p q remB (jA - kjA) (kC - kkC) th) acc_th
        = ((K_terms j2).foldl (fun acc2 (kjA, kkC, kc, q) =>
          if kjA > jA || kkC > kC then acc2
          else acc2 + hc * kc * U_pair_contrib c1 c2 p q remB (jA - kjA) (kC - kkC) 1) acc1) * qpow th E := by
    intro p remB hc acc1 acc_th hpr hacc
    unfold K_terms
    simp only [List.foldl, Nat.not_lt_zero, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Bool.or_false]
    have h0 : acc_th + hc * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC th
        = (acc1 + hc * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1) * qpow th E := by
      have he : p + (j2 - 1) + c1 + c2 + remB + jA + kC + 1 = E := by omega
      rw [hacc, U_pair_contrib_hom, he, ← Rat.mul_assoc, ← Rat.add_mul]
    rw [h0]
    let a0 := acc1 + hc * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
    have h1 : (if decide (1 > jA) = true then a0 * qpow th E
          else a0 * qpow th E + hc * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC th)
        = (if decide (1 > jA) = true then a0
          else a0 + hc * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC 1) * qpow th E := by
      by_cases hja : 1 > jA
      · simp [hja]
      · have he : p + j2 + c1 + c2 + remB + (jA - 1) + kC + 1 = E := by omega
        simp only [hja, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [U_pair_contrib_hom, he, ← Rat.mul_assoc, ← Rat.add_mul]
    rw [h1]
    let a1 := if decide (1 > jA) = true then a0 else a0 + hc * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC 1
    have h2 : (if decide (1 > kC) = true then a1 * qpow th E
          else a1 * qpow th E + hc * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) th)
        = (if decide (1 > kC) = true then a1
          else a1 + hc * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) 1) * qpow th E := by
      by_cases hkc : 1 > kC
      · simp [hkc]
      · have he : p + j2 + c1 + c2 + remB + jA + (kC - 1) + 1 = E := by omega
        simp only [hkc, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [U_pair_contrib_hom, he, ← Rat.mul_assoc, ← Rat.add_mul]
    rw [h2]
    let a2 := if decide (1 > kC) = true then a1 else a1 + hc * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) 1
    by_cases h3 : (decide (1 > jA) || decide (1 > kC)) = true
    · simp only [h3, ↓reduceIte]; rfl
    · have hjA1 : 1 ≤ jA := by simp only [Bool.or_eq_true, decide_eq_true_eq] at h3; omega
      have hkC1 : 1 ≤ kC := by simp only [Bool.or_eq_true, decide_eq_true_eq] at h3; omega
      have he : p + (j2 + 1) + c1 + c2 + remB + (jA - 1) + (kC - 1) + 1 = E := by omega
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
      rw [U_pair_contrib_hom c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1) th, he, ← Rat.mul_assoc, ← Rat.add_mul]
  unfold U_coeff H_terms
  simp only [List.foldl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  have hstep1 := hK (j1 - 1) iB (j1 : Rat) 0 0 rfl (by simp only [Rat.zero_mul])
  rw [hstep1]
  by_cases hiB : 1 > iB
  · simp only [hiB, ↓reduceIte]; rfl
  · simp only [hiB, ↓reduceIte]
    exact hK j1 (iB - 1) 1 _ _ (by omega) rfl
private theorem Qf_eval_eq_hom {j1 c1 j2 c2 : Nat} (hj1 : 1 ≤ j1) (hj2 : 1 ≤ j2) (th : Rat) :
    Qf_eval j1 c1 j2 c2 th
      = Qf_hom 0 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 - 1)
      + Qf_hom 1 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2)
      + Qf_hom 2 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 1)
      + Qf_hom 3 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 2)
      + Qf_hom 4 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 3) := by
  have hd : j2 + c2 + j1 + c1 = j1 + c1 + j2 + c2 := by omega
  have hu : ∀ a b c, U_coeff j1 c1 j2 c2 th a b c
      = U_coeff j1 c1 j2 c2 1 a b c * qpow th (j1 + c1 + j2 + c2 - 1 + (a + b + c)) :=
    U_coeff_hom hj1 hj2 th
  have hv : ∀ a b c, U_coeff j2 c2 j1 c1 th a b c
      = U_coeff j2 c2 j1 c1 1 a b c * qpow th (j1 + c1 + j2 + c2 - 1 + (a + b + c)) := fun a b c => by
    rw [U_coeff_hom hj2 hj1 th a b c, hd]
  have e0 : j1 + c1 + j2 + c2 - 1 + 0 = j1 + c1 + j2 + c2 - 1 := by omega
  have e1 : j1 + c1 + j2 + c2 - 1 + 1 = j1 + c1 + j2 + c2 := by omega
  have e2 : j1 + c1 + j2 + c2 - 1 + 2 = j1 + c1 + j2 + c2 + 1 := by omega
  have e3 : j1 + c1 + j2 + c2 - 1 + 3 = j1 + c1 + j2 + c2 + 2 := by omega
  have e4 : j1 + c1 + j2 + c2 - 1 + 4 = j1 + c1 + j2 + c2 + 3 := by omega
  unfold Qf_eval Qf_hom
  dsimp only
  rw [hu 0 0 0, hu 0 0 1, hu 1 0 0, hu 0 1 1, hv 0 1 1, hu 1 0 1,
    hu 0 1 2, hv 0 1 2, hu 0 2 2, hv 0 2 2, hu 1 1 1, hv 1 1 1,
    hu 1 1 2, hv 1 1 2, hu 2 1 1, hv 2 1 1,
    hu 0 0 3, hu 0 1 3, hv 0 1 3, hu 1 0 3, hu 2 0 2, hu 3 0 0, hu 3 0 1]
  rw [e0, e1, e2, e3, e4]
  simp only [rat_div_mul, rat_add_div, Rat.add_mul, rat_sub_mul, Rat.mul_assoc]
  simp only [Rat.sub_eq_add_neg]
  ac_rfl
theorem Q_marked_eq_hom {j1 c1 j2 c2 : Nat} (hj1 : 1 ≤ j1) (hj2 : 1 ≤ j2) (th : Rat) :
    Q_marked j1 c1 j2 c2 th
      = Q_hom 0 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 - 1)
      + Q_hom 1 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2)
      + Q_hom 2 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 1)
      + Q_hom 3 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 2)
      + Q_hom 4 j1 c1 j2 c2 * qpow th (j1 + c1 + j2 + c2 + 3) := by
  have hd : j2 + c2 + j1 + c1 = j1 + c1 + j2 + c2 := by omega
  unfold Q_marked Q_hom
  rw [Qf_eval_eq_hom hj1 hj2 th, Qf_eval_eq_hom hj2 hj1 th, hd]
  simp only [rat_div_mul, rat_add_div, Rat.add_mul]
  ac_rfl
def beta01_q (a b : Nat) : Rat :=
  qdivNat (fact a * fact b) (fact (a + b + 1))
def DP0_coeff (j k : Nat) : Rat :=
  if k = 0 then -(j : Rat) else if k = 1 then 1 else 0
def DP0_pow (j k : Nat) : Nat :=
  if k = 0 then j - 1 else j
def HDelta_coeff (j c k : Nat) : Rat :=
  -(j : Rat) * beta01_q (c - 1 + k) (j - 1)
    + if k = 0 then 0 else (k : Rat) * beta01_q (c + k - 2) j
def HDelta_pow (j c k : Nat) : Nat :=
  j + c + k - 1
def kap_q (j1 c1 j2 c2 i j : Nat) : Rat :=
  let d1 := DP0_coeff j1 j; let pd1 := DP0_pow j1 j
  let d2 := DP0_coeff j2 i; let pd2 := DP0_pow j2 i
  if c1 = 0 && c2 = 0 then
    d1 * d2 * qdivNat 1 (pd1 + pd2 + 1)
  else if c1 > 0 && c2 = 0 then
    let h1 := HDelta_coeff j1 c1 j; let ph1 := HDelta_pow j1 c1 j
    h1 * d2 * qdivNat 1 (ph1 + pd2 + 1) - d1 * d2 * B_diag (c1 - 1) pd1 pd2 1
  else if c1 = 0 && c2 > 0 then
    let h2 := HDelta_coeff j2 c2 i; let ph2 := HDelta_pow j2 c2 i
    h2 * d1 * qdivNat 1 (ph2 + pd1 + 1) - d2 * d1 * B_diag (c2 - 1) pd2 pd1 1
  else
    let h1 := HDelta_coeff j1 c1 j; let ph1 := HDelta_pow j1 c1 j
    let h2 := HDelta_coeff j2 c2 i; let ph2 := HDelta_pow j2 c2 i
    h1 * h2 * qdivNat 1 (ph1 + ph2 + 1)
      - d1 * h2 * B_diag (c1 - 1) pd1 ph2 1
      - h1 * d2 * B_diag (c2 - 1) ph1 pd2 1
      + d1 * d2 * B_diag (c1 + c2 - 1) pd1 pd2 1
      + d1 * d2 * B_B3 (c1 - 1) (c2 - 1) pd1 pd2 1
def cM_hom_q (r : Fin 5) (j1 c1 j2 c2 : Nat) : Rat :=
  let K := fun i j => (kap_q j1 c1 j2 c2 i j + kap_q j2 c2 j1 c1 i j) / 2
  match r with
  | ⟨0, _⟩ => K 0 0 / 3
  | ⟨1, _⟩ => -((K 1 0 + K 0 1) / 2)
  | ⟨2, _⟩ => K 1 1
  | ⟨3, _⟩ => (K 3 0 + K 0 3) / 6 - (K 2 1 + K 1 2) / 2
  | ⟨4, _⟩ => 0
def lp_pair_q (c1 c2 p q pa pb : Nat) : Rat :=
  if c1 = 0 && c2 = 0 then
    if pa = 0 && pb = 0 then qdivNat 1 (p + q + 1) else 0
  else if c1 > 0 && c2 = 0 then
    (if pb = 0 then B_left (c1 - 1 + pa) p q 1 else 0)
      - (if pa = 0 && pb = 0 then B_diag (c1 - 1) p q 1 else 0)
  else if c1 = 0 && c2 > 0 then
    (if pa = 0 then B_right (c2 - 1 + pb) p q 1 else 0)
      - (if pa = 0 && pb = 0 then B_diag (c2 - 1) p q 1 else 0)
  else
    (B_A1 (c1 - 1 + pa) (c2 - 1 + pb) p q 1 + B_A2 (c1 - 1 + pa) (c2 - 1 + pb) p q 1)
      + (if pa = 0 && pb = 0 then B_B3 (c1 - 1) (c2 - 1) p q 1 else 0)
      - (if pb = 0 then B_B1 (c1 - 1 + pa) (c2 - 1) p q 1 else 0)
      - (if pa = 0 then B_B2 (c1 - 1) (c2 - 1 + pb) p q 1 else 0)
      + (if pa = 0 && pb = 0 then B_diag (c1 + c2 - 1) p q 1 else 0)
def lp_mom_q (m : Fin 6) (j1 c1 j2 c2 pa pb : Nat) : Rat :=
  match m with
  | ⟨0, _⟩ => ((j1 * j2 : Nat) : Rat) * lp_pair_q c1 c2 (j1 - 1) (j2 - 1) pa pb
  | ⟨1, _⟩ => (j2 : Rat) * lp_pair_q c1 c2 j1 (j2 - 1) pa pb
  | ⟨2, _⟩ => (j1 : Rat) * lp_pair_q c1 c2 (j1 - 1) j2 pa pb
  | ⟨3, _⟩ => lp_pair_q c1 c2 j1 j2 pa pb
  | ⟨4, _⟩ => ((j1 : Rat) * lp_pair_q c1 c2 (j1 - 1) (j2 + 1) pa pb) / ((j2 + 1 : Nat) : Rat)
  | ⟨5, _⟩ => lp_pair_q c1 c2 j1 (j2 + 1) pa pb / ((j2 + 1 : Nat) : Rat)
def lp_hom_one_q (r : Fin 5) (j1 c1 j2 c2 : Nat) : Rat :=
  let M := fun m pa pb => lp_mom_q m j1 c1 j2 c2 pa pb
  match r with
  | ⟨0, _⟩ => M 0 0 0 / 8
  | ⟨1, _⟩ => M 0 0 1 / 6 - M 0 1 0 / 3 - M 2 0 0 / 6 + M 1 0 0 / 3
  | ⟨2, _⟩ => M 0 2 0 / 4 - M 0 0 2 / 4 + 3 * M 2 0 1 / 2 - M 4 0 0 / 2 - M 1 1 0 / 2
  | ⟨3, _⟩ => -(M 0 2 1 / 2) - M 2 0 2 / 2 - 2 * M 2 1 1 + M 2 2 0 / 2
      + M 4 0 1 + M 4 1 0 + M 1 1 1 + 2 * M 3 0 1 - M 3 1 0 - M 5 0 0
  | ⟨4, _⟩ =>
      (M 0 0 4 / 24 - M 0 1 3 / 6 + M 0 2 2 / 4 + M 0 3 1 / 3 - M 0 4 0 / 24)
      + (-(M 2 0 3 / 3) + M 2 1 2 + M 2 2 1 / 2 - M 2 3 0 / 3)
      + (M 4 0 2 / 2 - M 4 1 1 - M 4 2 0 / 2)
      + (M 1 0 3 / 6 - M 1 1 2 / 2 - M 1 2 1 + M 1 3 0 / 6)
      + (-M 3 0 2 - M 3 1 1 + M 3 2 0)
      + (M 5 0 1 + M 5 1 0)
def BHB_hom (r : Fin 5) (j1 c1 j2 c2 : Nat) : Rat :=
  cM_hom_q r j1 c1 j2 c2 - (lp_hom_one_q r j1 c1 j2 c2 + lp_hom_one_q r j2 c2 j1 c1)
theorem BHB_hom_symm (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    BHB_hom r j1 c1 j2 c2 = BHB_hom r j2 c2 j1 c1 := by
  unfold BHB_hom cM_hom_q
  have hK : ∀ i j, (kap_q j1 c1 j2 c2 i j + kap_q j2 c2 j1 c1 i j) / 2
      = (kap_q j2 c2 j1 c1 i j + kap_q j1 c1 j2 c2 i j) / 2 := fun i j => by rw [Rat.add_comm]
  rw [Rat.add_comm (lp_hom_one_q r j1 c1 j2 c2)]
  cases r with
  | mk v hv =>
    match v, hv with
    | 0, _ => simp only [hK]
    | 1, _ => simp only [hK]
    | 2, _ => simp only [hK]
    | 3, _ => simp only [hK]
    | 4, _ => rfl
def S_int15 : Nat := 153968556926081726121901031424000000
private theorem S_int15_ne_zero : (S_int15 : Rat) ≠ 0 := by decide +kernel
def ScaledOK15 (x : Int × Bool) (r : Rat) : Prop :=
  x.2 = true → (x.1 : Rat) = (S_int15 : Rat) * r
def tZero : Int × Bool := (0, true)
def tAdd (x y : Int × Bool) : Int × Bool := (x.1 + y.1, x.2 && y.2)
def tSub (x y : Int × Bool) : Int × Bool := (x.1 - y.1, x.2 && y.2)
def tMulInt (c : Int) (x : Int × Bool) : Int × Bool := (c * x.1, x.2)
def tDivNat (x : Int × Bool) (d : Nat) : Int × Bool :=
  (x.1 / (d : Int), x.2 && (d != 0) && (x.1 % (d : Int) == 0))
def tOfNatDiv (a b : Nat) : Int × Bool :=
  tDivNat (((a * S_int15 : Nat) : Int), true) b
def tSumRange (n : Nat) (f : Nat → Int × Bool) : Int × Bool :=
  match n with
  | 0 => tZero
  | n + 1 => tAdd (tSumRange n f) (f n)
def tEqRat (x : Int × Bool) (q : Rat) : Bool :=
  x.2 && (x.1 * (q.den : Int) == q.num * (S_int15 : Int))
def tEqScaled (x y : Int × Bool) : Bool :=
  x.2 && y.2 && (x.1 == y.1)
private theorem ScaledOK15.zero : ScaledOK15 tZero 0 := by
  intro _; simp only [tZero, Rat.intCast_zero, Rat.mul_zero]
private theorem ScaledOK15.add {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK15 x r₁) (hy : ScaledOK15 y r₂) : ScaledOK15 (tAdd x y) (r₁ + r₂) := by
  intro h; simp only [tAdd, Bool.and_eq_true] at h ⊢
  rw [Rat.intCast_add, hx h.1, hy h.2, Rat.mul_add]
private theorem ScaledOK15.sub {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK15 x r₁) (hy : ScaledOK15 y r₂) : ScaledOK15 (tSub x y) (r₁ - r₂) := by
  intro h; simp only [tSub, Bool.and_eq_true] at h ⊢
  rw [Rat.intCast_sub, hx h.1, hy h.2, rat_mul_sub_g15]
private theorem ScaledOK15.mulInt (c : Int) {x : Int × Bool} {r : Rat}
    (hx : ScaledOK15 x r) : ScaledOK15 (tMulInt c x) ((c : Rat) * r) := by
  intro h; simp only [tMulInt] at h ⊢
  rw [Rat.intCast_mul, hx h, ← Rat.mul_assoc, Rat.mul_comm (c : Rat) (S_int15 : Rat), Rat.mul_assoc]
private theorem ScaledOK15.neg {x : Int × Bool} {r : Rat} (hx : ScaledOK15 x r) :
    ScaledOK15 (tMulInt (-1) x) (-r) := by
  have h := ScaledOK15.mulInt (-1) hx
  have h1 : ((-1 : Int) : Rat) * r = -r := by
    change (-1 : Rat) * r = -r; rw [Rat.neg_mul, Rat.one_mul]
  rwa [h1] at h
private theorem ScaledOK15.divNat {x : Int × Bool} {r : Rat} (d : Nat)
    (hx : ScaledOK15 x r) : ScaledOK15 (tDivNat x d) (r / (d : Rat)) := by
  intro h
  simp only [tDivNat, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨hx2, hd0⟩, hmod⟩ := h
  have hdvd : (d : Int) ∣ x.1 := Int.dvd_iff_emod_eq_zero.mpr hmod
  have hmul : x.1 / (d : Int) * (d : Int) = x.1 := Int.ediv_mul_cancel hdvd
  have hcast : ((x.1 / (d : Int) : Int) : Rat) * (d : Rat) = (x.1 : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hmul
    simpa only [Rat.intCast_mul, rat_natCast_eq_intCast_g15] using this
  have hdR : (d : Rat) ≠ 0 := rat_natCast_ne_zero_g15 hd0
  have h1 : ((x.1 / (d : Int) : Int) : Rat) = (x.1 : Rat) / (d : Rat) := by
    rw [← hcast, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hdR, Rat.mul_one]
  rw [h1, hx hx2, rat_mul_div]
private theorem ScaledOK15.ofNatDiv (a b : Nat) : ScaledOK15 (tOfNatDiv a b) (qdivNat a b) := by
  have hbase : ScaledOK15 (((a * S_int15 : Nat) : Int), true) (a : Rat) := by
    intro _
    rw [Int.natCast_mul, Rat.intCast_mul, rat_natCast_eq_intCast_g15, rat_natCast_eq_intCast_g15, Rat.mul_comm]
  exact ScaledOK15.divNat b hbase
private theorem ScaledOK15.sumRange {n : Nat} {fs : Nat → Int × Bool} {fr : Nat → Rat}
    (h : ∀ k < n, ScaledOK15 (fs k) (fr k)) : ScaledOK15 (tSumRange n fs) (sumRange n fr) := by
  induction n with
  | zero => exact ScaledOK15.zero
  | succ n ih =>
    simp only [tSumRange]
    exact ScaledOK15.add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))
private theorem ScaledOK15.mul_qpow_half (e : Nat) {x : Int × Bool} {r : Rat}
    (hx : ScaledOK15 x r) : ScaledOK15 (tDivNat x (2 ^ e)) (r * qpow (1 / 2) e) := by
  rw [qpow_half_g15, rat_mul_div, Rat.mul_one]
  exact ScaledOK15.divNat (2 ^ e) hx
private theorem ScaledOK15.eq_rat {x : Int × Bool} {r q : Rat}
    (hx : ScaledOK15 x r) (hchk : tEqRat x q = true) : r = q := by
  simp only [tEqRat, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hx2, heq⟩ := hchk
  have hcast : (x.1 : Rat) * (q.den : Rat) = (q.num : Rat) * (S_int15 : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) heq
    simpa only [Rat.intCast_mul, rat_natCast_eq_intCast_g15] using this
  rw [hx hx2] at hcast
  have hqden : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero_g15 q.den_nz
  have hq : (q.num : Rat) = q * (q.den : Rat) := by
    have h1 := rat_div_mul_cancel_g15 (a := (q.num : Rat)) hqden
    rw [← rat_eq_num_div_den_g15 q] at h1
    exact h1.symm
  rw [hq] at hcast
  have h2 : (S_int15 : Rat) * (r * (q.den : Rat)) = (S_int15 : Rat) * (q * (q.den : Rat)) := by
    rw [← Rat.mul_assoc, hcast, Rat.mul_comm]
  have h3 := rat_mul_left_cancel_g15 S_int15_ne_zero h2
  rw [Rat.mul_comm r, Rat.mul_comm q] at h3
  exact rat_mul_left_cancel_g15 hqden h3
private theorem ScaledOK15.eq_scaled {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK15 x r₁) (hy : ScaledOK15 y r₂) (hchk : tEqScaled x y = true) : r₁ = r₂ := by
  simp only [tEqScaled, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hx2, hy2⟩, heq⟩ := hchk
  have h1 : (S_int15 : Rat) * r₁ = (S_int15 : Rat) * r₂ := by
    rw [← hx hx2, ← hy hy2, heq]
  exact rat_mul_left_cancel_g15 S_int15_ne_zero h1
private theorem signPow_eq_int' (n : Nat) : signPow n = (signInt n : Rat) := by
  unfold signPow signInt; split <;> rfl
private theorem ScaledOK15.mul_signDiv (n : Nat) {x : Int × Bool} {r : Rat}
    (hx : ScaledOK15 x r) :
    ScaledOK15 (tDivNat (tMulInt (signInt n) x) (fact n)) ((signPow n / (fact n : Rat)) * r) := by
  have heq : (signPow n / (fact n : Rat)) * r = ((signInt n : Rat) * r) / (fact n : Rat) := by
    rw [signPow_eq_int', rat_div_mul]
  rw [heq]
  exact ScaledOK15.divNat (fact n) (ScaledOK15.mulInt (signInt n) hx)
def B_diag_1t (a p q : Nat) : Int × Bool :=
  tOfNatDiv (fact a * fact (p + q)) (fact (a + p + q + 2))
def B_left_1t (a p q : Nat) : Int × Bool :=
  let den := fact (a + p + q + 2)
  tSumRange (q + 1) fun m => tOfNatDiv (choose q m * fact (a + q - m) * fact (p + m)) den
def B_right_1t (b p q : Nat) : Int × Bool := B_left_1t b q p
def B_A1_1t (a b p q : Nat) : Int × Bool :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  tSumRange (q + 1) fun m =>
    tOfNatDiv (choose q m * fb * fact (q - m) * fact (a + b + q - m + 1) * fact (p + m))
              (fact (b + q - m + 1) * den)
def B_A2_1t (a b p q : Nat) : Int × Bool := B_A1_1t b a q p
def B_B1_1t (a b p q : Nat) : Int × Bool :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  tSumRange (q + 1) fun m =>
    tOfNatDiv (choose q m * fact (a + q - m) * fb * fact (p + m)) den
def B_B2_1t (a b p q : Nat) : Int × Bool := B_B1_1t b a q p
def B_B3_1t (a b p q : Nat) : Int × Bool :=
  tOfNatDiv (fact a * fact b * fact (p + q)) (fact (a + b + p + q + 3))
private theorem B_diag_1t_ok (a p q : Nat) : ScaledOK15 (B_diag_1t a p q) (B_diag a p q 1) := by
  unfold B_diag_1t B_diag; rw [qpow_one, Rat.mul_one]; exact ScaledOK15.ofNatDiv _ _
private theorem B_left_1t_ok (a p q : Nat) : ScaledOK15 (B_left_1t a p q) (B_left a p q 1) := by
  unfold B_left_1t B_left; rw [qpow_one, Rat.mul_one]
  exact ScaledOK15.sumRange fun _ _ => ScaledOK15.ofNatDiv _ _
private theorem B_right_1t_ok (b p q : Nat) : ScaledOK15 (B_right_1t b p q) (B_right b p q 1) :=
  B_left_1t_ok b q p
private theorem B_A1_1t_ok (a b p q : Nat) : ScaledOK15 (B_A1_1t a b p q) (B_A1 a b p q 1) := by
  unfold B_A1_1t B_A1; rw [qpow_one, Rat.mul_one]
  exact ScaledOK15.sumRange fun _ _ => ScaledOK15.ofNatDiv _ _
private theorem B_A2_1t_ok (a b p q : Nat) : ScaledOK15 (B_A2_1t a b p q) (B_A2 a b p q 1) :=
  B_A1_1t_ok b a q p
private theorem B_B1_1t_ok (a b p q : Nat) : ScaledOK15 (B_B1_1t a b p q) (B_B1 a b p q 1) := by
  unfold B_B1_1t B_B1; rw [qpow_one, Rat.mul_one]
  exact ScaledOK15.sumRange fun _ _ => ScaledOK15.ofNatDiv _ _
private theorem B_B2_1t_ok (a b p q : Nat) : ScaledOK15 (B_B2_1t a b p q) (B_B2 a b p q 1) :=
  B_B1_1t_ok b a q p
private theorem B_B3_1t_ok (a b p q : Nat) : ScaledOK15 (B_B3_1t a b p q) (B_B3 a b p q 1) := by
  unfold B_B3_1t B_B3; rw [qpow_one, Rat.mul_one]; exact ScaledOK15.ofNatDiv _ _
def U_pair_1t (c1 c2 p q remB remA remC : Nat) : Int × Bool :=
  if c1 = 0 && c2 = 0 then
    if remB = 0 && remA = 0 && remC = 0 then tOfNatDiv 1 (p + q + 1) else tZero
  else if c1 > 0 && c2 = 0 then
    if remA = 0 && remC = 0 then
      let t1 := tDivNat (tMulInt (signInt remB) (B_left_1t (c1 - 1 + remB) p q)) (fact remB)
      let t2 := if remB = 0 then B_diag_1t (c1 - 1) p q else tZero
      tSub t1 t2
    else tZero
  else if c1 = 0 && c2 > 0 then
    if remB = 0 then
      if remA = 0 && remC = 0 then tSub (B_right_1t (c2 - 1) p q) (B_diag_1t (c2 - 1) p q)
      else if remA = 0 then tDivNat (tMulInt (signInt remC) (B_right_1t (c2 - 1 + remC) p q)) (fact remC)
      else if remC = 0 then tDivNat (tMulInt (signInt remA) (B_right_1t (c2 - 1 + remA) p q)) (fact remA)
      else tZero
    else tZero
  else
    let tA :=
      if remA = 0 && remC = 0 then
        tDivNat (tMulInt (signInt remB) (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1) p q)
                                              (B_A2_1t (c1 - 1 + remB) (c2 - 1) p q))) (fact remB)
      else if remA = 0 then
        tDivNat (tMulInt (signInt remB) (tDivNat (tMulInt (signInt remC)
          (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1 + remC) p q)
                (B_A2_1t (c1 - 1 + remB) (c2 - 1 + remC) p q))) (fact remC))) (fact remB)
      else if remC = 0 then
        tDivNat (tMulInt (signInt remB) (tDivNat (tMulInt (signInt remA)
          (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1 + remA) p q)
                (B_A2_1t (c1 - 1 + remB) (c2 - 1 + remA) p q))) (fact remA))) (fact remB)
      else tZero
    let tB1 := if remA = 0 && remC = 0 then
      tDivNat (tMulInt (signInt remB) (B_B1_1t (c1 - 1 + remB) (c2 - 1) p q)) (fact remB)
    else tZero
    let tB2 :=
      if remB = 0 then
        if remA = 0 && remC = 0 then B_B2_1t (c1 - 1) (c2 - 1) p q
        else if remA = 0 then tDivNat (tMulInt (signInt remC) (B_B2_1t (c1 - 1) (c2 - 1 + remC) p q)) (fact remC)
        else if remC = 0 then tDivNat (tMulInt (signInt remA) (B_B2_1t (c1 - 1) (c2 - 1 + remA) p q)) (fact remA)
        else tZero
      else tZero
    let tB3D := if remB = 0 && remA = 0 && remC = 0 then
      tAdd (B_B3_1t (c1 - 1) (c2 - 1) p q) (B_diag_1t (c1 + c2 - 1) p q)
    else tZero
    tAdd (tSub (tSub tA tB1) tB2) tB3D
private theorem signPow_div_fact_ne_zero' (n : Nat) : (signPow n / (fact n : Rat) == 0) = false := by
  have hfn : ∀ k : Nat, fact k ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero k) ih
  have h1 : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero_g15 (hfn n)
  have hsp : signPow n ≠ 0 := by unfold signPow; split <;> decide
  have hne : signPow n / (fact n : Rat) ≠ 0 := by
    intro hz
    have hmul : (signPow n / (fact n : Rat)) * (fact n : Rat) = 0 := by rw [hz, Rat.zero_mul]
    rw [rat_div_mul_cancel_g15 h1] at hmul; exact hsp hmul
  cases h : (signPow n / (fact n : Rat) == 0) with
  | false => rfl
  | true => exact False.elim (hne (beq_iff_eq.mp h))
private theorem U_pair_1t_ok (c1 c2 p q remB remA remC : Nat) :
    ScaledOK15 (U_pair_1t c1 c2 p q remB remA remC) (U_pair_contrib c1 c2 p q remB remA remC 1) := by
  unfold U_pair_1t U_pair_contrib
  split
  · split
    · rw [qpow_one]; exact ScaledOK15.ofNatDiv 1 (p + q + 1)
    · exact ScaledOK15.zero
  · split
    · split
      · refine ScaledOK15.sub (ScaledOK15.mul_signDiv remB (B_left_1t_ok _ _ _)) ?_
        split
        · exact B_diag_1t_ok _ _ _
        · exact ScaledOK15.zero
      · exact ScaledOK15.zero
    · split
      · split
        · split
          · exact ScaledOK15.sub (B_right_1t_ok _ _ _) (B_diag_1t_ok _ _ _)
          · split
            · exact ScaledOK15.mul_signDiv remC (B_right_1t_ok _ _ _)
            · split
              · exact ScaledOK15.mul_signDiv remA (B_right_1t_ok _ _ _)
              · exact ScaledOK15.zero
        · exact ScaledOK15.zero
      · have htA : ScaledOK15
            (if remA = 0 && remC = 0 then
              tDivNat (tMulInt (signInt remB) (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1) p q)
                                                    (B_A2_1t (c1 - 1 + remB) (c2 - 1) p q))) (fact remB)
            else if remA = 0 then
              tDivNat (tMulInt (signInt remB) (tDivNat (tMulInt (signInt remC)
                (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1 + remC) p q)
                      (B_A2_1t (c1 - 1 + remB) (c2 - 1 + remC) p q))) (fact remC))) (fact remB)
            else if remC = 0 then
              tDivNat (tMulInt (signInt remB) (tDivNat (tMulInt (signInt remA)
                (tAdd (B_A1_1t (c1 - 1 + remB) (c2 - 1 + remA) p q)
                      (B_A2_1t (c1 - 1 + remB) (c2 - 1 + remA) p q))) (fact remA))) (fact remB)
            else tZero)
            (let cEB := signPow remB / (fact remB : Rat)
             let (cW, pw) : Rat × Nat :=
               if remA = 0 && remC = 0 then (1, 0)
               else if remA = 0 then (signPow remC / (fact remC : Rat), remC)
               else if remC = 0 then (signPow remA / (fact remA : Rat), remA)
               else (0, 0)
             if cW == 0 then 0 else
               cEB * cW * (B_A1 (c1 - 1 + remB) (c2 - 1 + pw) p q 1
                         + B_A2 (c1 - 1 + remB) (c2 - 1 + pw) p q 1)) := by
          by_cases hAC : (remA = 0 && remC = 0) = true
          · simp only [hAC, ↓reduceIte, Nat.add_zero, Rat.mul_one]
            have h10 : ((1 : Rat) == 0) = false := by decide
            simp only [h10, Bool.false_eq_true, ↓reduceIte]
            exact ScaledOK15.mul_signDiv remB (ScaledOK15.add (B_A1_1t_ok _ _ _ _) (B_A2_1t_ok _ _ _ _))
          · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
            by_cases hA : remA = 0
            · simp only [hA, ↓reduceIte, signPow_div_fact_ne_zero', Bool.false_eq_true, Rat.mul_assoc]
              exact ScaledOK15.mul_signDiv remB
                (ScaledOK15.mul_signDiv remC (ScaledOK15.add (B_A1_1t_ok _ _ _ _) (B_A2_1t_ok _ _ _ _)))
            · simp only [hA, ↓reduceIte]
              by_cases hC : remC = 0
              · simp only [hC, ↓reduceIte, signPow_div_fact_ne_zero', Bool.false_eq_true, Rat.mul_assoc]
                exact ScaledOK15.mul_signDiv remB
                  (ScaledOK15.mul_signDiv remA (ScaledOK15.add (B_A1_1t_ok _ _ _ _) (B_A2_1t_ok _ _ _ _)))
              · simp only [hC, ↓reduceIte]; exact ScaledOK15.zero
        have htB1 : ScaledOK15
            (if remA = 0 && remC = 0 then
              tDivNat (tMulInt (signInt remB) (B_B1_1t (c1 - 1 + remB) (c2 - 1) p q)) (fact remB)
             else tZero)
            (if remA = 0 && remC = 0 then
              (signPow remB / (fact remB : Rat)) * B_B1 (c1 - 1 + remB) (c2 - 1) p q 1 else 0) := by
          split
          · exact ScaledOK15.mul_signDiv remB (B_B1_1t_ok _ _ _ _)
          · exact ScaledOK15.zero
        have htB2 : ScaledOK15
            (if remB = 0 then
              if remA = 0 && remC = 0 then B_B2_1t (c1 - 1) (c2 - 1) p q
              else if remA = 0 then tDivNat (tMulInt (signInt remC) (B_B2_1t (c1 - 1) (c2 - 1 + remC) p q)) (fact remC)
              else if remC = 0 then tDivNat (tMulInt (signInt remA) (B_B2_1t (c1 - 1) (c2 - 1 + remA) p q)) (fact remA)
              else tZero
             else tZero)
            (let (cW, pw) : Rat × Nat :=
               if remA = 0 && remC = 0 then (1, 0)
               else if remA = 0 then (signPow remC / (fact remC : Rat), remC)
               else if remC = 0 then (signPow remA / (fact remA : Rat), remA)
               else (0, 0)
             if remB = 0 && !(cW == 0) then cW * B_B2 (c1 - 1) (c2 - 1 + pw) p q 1 else 0) := by
          by_cases hB : remB = 0
          · simp only [hB, ↓reduceIte, decide_true, Bool.true_and]
            by_cases hAC : (remA = 0 && remC = 0) = true
            · simp only [hAC, ↓reduceIte, Nat.add_zero, Rat.one_mul]
              have h10 : ((1 : Rat) == 0) = false := by decide
              simp only [h10, Bool.not_false, ↓reduceIte]
              exact B_B2_1t_ok _ _ _ _
            · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
              by_cases hA : remA = 0
              · simp only [hA, ↓reduceIte, signPow_div_fact_ne_zero', Bool.not_false]
                exact ScaledOK15.mul_signDiv remC (B_B2_1t_ok _ _ _ _)
              · simp only [hA, ↓reduceIte]
                by_cases hC : remC = 0
                · simp only [hC, ↓reduceIte, signPow_div_fact_ne_zero', Bool.not_false]
                  exact ScaledOK15.mul_signDiv remA (B_B2_1t_ok _ _ _ _)
                · simp only [hC, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
                  exact ScaledOK15.zero
          · simp only [hB, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
            exact ScaledOK15.zero
        have htB3D : ScaledOK15
            (if remB = 0 && remA = 0 && remC = 0 then
              tAdd (B_B3_1t (c1 - 1) (c2 - 1) p q) (B_diag_1t (c1 + c2 - 1) p q)
             else tZero)
            (if remB = 0 && remA = 0 && remC = 0 then
              B_B3 (c1 - 1) (c2 - 1) p q 1 + B_diag (c1 + c2 - 1) p q 1 else 0) := by
          split
          · exact ScaledOK15.add (B_B3_1t_ok _ _ _ _) (B_diag_1t_ok _ _ _)
          · exact ScaledOK15.zero
        exact ScaledOK15.add (ScaledOK15.sub (ScaledOK15.sub htA htB1) htB2) htB3D
def U_k_1t (c1 c2 j2 p remB jA kC : Nat) (hc : Int) (acc : Int × Bool) : Int × Bool :=
  let a0 := tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC))
  let a1 := if 1 > jA then a0 else tAdd a0 (tMulInt hc (U_pair_1t c1 c2 p j2 remB (jA - 1) kC))
  let a2 := if 1 > kC then a1 else tAdd a1 (tMulInt hc (U_pair_1t c1 c2 p j2 remB jA (kC - 1)))
  if 1 > jA || 1 > kC then a2
  else tAdd a2 (tDivNat (tMulInt hc (U_pair_1t c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1))) (j2 + 1))
def U_coeff_1t (j1 c1 j2 c2 iB jA kC : Nat) : Int × Bool :=
  let a0 := U_k_1t c1 c2 j2 (j1 - 1) iB jA kC (j1 : Int) tZero
  if 1 > iB then a0 else U_k_1t c1 c2 j2 j1 (iB - 1) jA kC 1 a0
private theorem U_k_1t_ok (c1 c2 j2 p remB jA kC : Nat) (hc : Int)
    {acc : Int × Bool} {racc : Rat} (hacc : ScaledOK15 acc racc) :
    ScaledOK15 (U_k_1t c1 c2 j2 p remB jA kC hc acc)
      ((K_terms j2).foldl (fun acc2 (kjA, kkC, kc, q) =>
        if kjA > jA || kkC > kC then acc2
        else acc2 + (hc : Rat) * kc * U_pair_contrib c1 c2 p q remB (jA - kjA) (kC - kkC) 1) racc) := by
  unfold U_k_1t K_terms
  simp only [List.foldl, Nat.not_lt_zero, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Bool.or_false]
  have h0 : ScaledOK15 (tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC)))
      (racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1) := by
    have hmul := ScaledOK15.mulInt (hc * (j2 : Int)) (U_pair_1t_ok c1 c2 p (j2 - 1) remB jA kC)
    rw [Rat.intCast_mul, rat_natCast_eq_intCast_g15] at hmul
    exact ScaledOK15.add hacc hmul
  have h1 : ScaledOK15
      (if 1 > jA then tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC))
       else tAdd (tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC)))
                 (tMulInt hc (U_pair_1t c1 c2 p j2 remB (jA - 1) kC)))
      (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
       else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
            + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC 1) := by
    by_cases hja : 1 > jA
    · simp only [hja, decide_true, ↓reduceIte]; exact h0
    · simp only [hja, decide_false, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
      exact ScaledOK15.add h0 (ScaledOK15.mulInt hc (U_pair_1t_ok c1 c2 p j2 remB (jA - 1) kC))
  have h2 : ScaledOK15
      (if 1 > kC then
        (if 1 > jA then tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC))
         else tAdd (tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC)))
                   (tMulInt hc (U_pair_1t c1 c2 p j2 remB (jA - 1) kC)))
       else
        tAdd (if 1 > jA then tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC))
              else tAdd (tAdd acc (tMulInt (hc * (j2 : Int)) (U_pair_1t c1 c2 p (j2 - 1) remB jA kC)))
                        (tMulInt hc (U_pair_1t c1 c2 p j2 remB (jA - 1) kC)))
             (tMulInt hc (U_pair_1t c1 c2 p j2 remB jA (kC - 1))))
      (if decide (1 > kC) = true then
        (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
         else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
              + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC 1)
       else
        (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
         else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC 1
              + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC 1)
        + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) 1) := by
    by_cases hkc : 1 > kC
    · simp only [hkc, decide_true, ↓reduceIte]; exact h1
    · simp only [hkc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmul1 : (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) 1
          = (hc : Rat) * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) 1 := by rw [Rat.mul_one]
      rw [hmul1]
      exact ScaledOK15.add h1 (ScaledOK15.mulInt hc (U_pair_1t_ok c1 c2 p j2 remB jA (kC - 1)))
  by_cases h3 : (1 > jA || 1 > kC) = true
  · simp only [h3, ↓reduceIte]; exact h2
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
    have hdiv := ScaledOK15.divNat (j2 + 1)
      (ScaledOK15.mulInt hc (U_pair_1t_ok c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1)))
    have heq : (hc : Rat) * (1 / ((j2 + 1 : Nat) : Rat)) *
          U_pair_contrib c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1) 1
        = (hc : Rat) * U_pair_contrib c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1) 1 / ((j2 + 1 : Nat) : Rat) := by
      rw [Rat.div_def (1 : Rat), Rat.one_mul, Rat.mul_assoc,
          Rat.mul_comm (((j2 + 1 : Nat) : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def]
    rw [heq]
    exact ScaledOK15.add h2 hdiv
private theorem U_coeff_1t_ok (j1 c1 j2 c2 iB jA kC : Nat) :
    ScaledOK15 (U_coeff_1t j1 c1 j2 c2 iB jA kC) (U_coeff j1 c1 j2 c2 1 iB jA kC) := by
  unfold U_coeff_1t U_coeff H_terms
  simp only [List.foldl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  have h0 := U_k_1t_ok c1 c2 j2 (j1 - 1) iB jA kC (j1 : Int) ScaledOK15.zero
  rw [rat_natCast_eq_intCast_g15] at h0
  split
  · exact h0
  · exact U_k_1t_ok c1 c2 j2 j1 (iB - 1) jA kC 1 h0
def Qf_hom_1t (r : Fin 5) (j1 c1 j2 c2 : Nat) : Int × Bool :=
  let u := U_coeff_1t j1 c1 j2 c2
  let v := U_coeff_1t j2 c2 j1 c1
  match r with
  | ⟨0, _⟩ => tDivNat (u 0 0 0) 12
  | ⟨1, _⟩ => tDivNat (tAdd (u 0 0 1) (u 1 0 0)) 3
  | ⟨2, _⟩ => tAdd (tDivNat (tAdd (u 0 1 1) (v 0 1 1)) 2) (u 1 0 1)
  | ⟨3, _⟩ => tSub (tSub (tAdd (tAdd (tAdd (u 0 1 2) (v 0 1 2)) (u 1 1 1)) (v 1 1 1)) (u 0 0 3)) (u 3 0 0)
  | ⟨4, _⟩ =>
      let s := tAdd (tAdd (tAdd (tAdd (tAdd (u 0 2 2) (v 0 2 2)) (u 1 1 2)) (v 1 1 2)) (u 2 1 1)) (v 2 1 1)
      tSub (tSub (tSub (tSub (tSub s (u 0 1 3)) (v 0 1 3)) (u 1 0 3)) (tMulInt 2 (u 2 0 2))) (u 3 0 1)
def Q_hom_1t (r : Fin 5) (j1 c1 j2 c2 : Nat) : Int × Bool :=
  tDivNat (tAdd (Qf_hom_1t r j1 c1 j2 c2) (Qf_hom_1t r j2 c2 j1 c1)) 2
private theorem Qf_hom_1t_ok (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    ScaledOK15 (Qf_hom_1t r j1 c1 j2 c2) (Qf_hom r j1 c1 j2 c2) := by
  have hu := fun a b c => U_coeff_1t_ok j1 c1 j2 c2 a b c
  have hv := fun a b c => U_coeff_1t_ok j2 c2 j1 c1 a b c
  cases r with
  | mk v hv' =>
    match v, hv' with
    | 0, _ => exact ScaledOK15.divNat 12 (hu 0 0 0)
    | 1, _ => exact ScaledOK15.divNat 3 (ScaledOK15.add (hu 0 0 1) (hu 1 0 0))
    | 2, _ => exact ScaledOK15.add (ScaledOK15.divNat 2 (ScaledOK15.add (hu 0 1 1) (hv 0 1 1))) (hu 1 0 1)
    | 3, _ =>
      exact ScaledOK15.sub (ScaledOK15.sub
        (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (hu 0 1 2) (hv 0 1 2)) (hu 1 1 1)) (hv 1 1 1))
        (hu 0 0 3)) (hu 3 0 0)
    | 4, _ =>
      exact ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.sub
        (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add
          (hu 0 2 2) (hv 0 2 2)) (hu 1 1 2)) (hv 1 1 2)) (hu 2 1 1)) (hv 2 1 1))
        (hu 0 1 3)) (hv 0 1 3)) (hu 1 0 3)) (ScaledOK15.mulInt 2 (hu 2 0 2))) (hu 3 0 1)
private theorem Q_hom_1t_ok (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    ScaledOK15 (Q_hom_1t r j1 c1 j2 c2) (Q_hom r j1 c1 j2 c2) :=
  ScaledOK15.divNat 2 (ScaledOK15.add (Qf_hom_1t_ok r j1 c1 j2 c2) (Qf_hom_1t_ok r j2 c2 j1 c1))
def H_scale : Nat := 362880
def DP0_int (j k : Nat) : Int :=
  if k = 0 then -(j : Int) else if k = 1 then 1 else 0
private theorem DP0_int_eq (j k : Nat) : (DP0_int j k : Rat) = DP0_coeff j k := by
  unfold DP0_int DP0_coeff
  by_cases h0 : k = 0
  · simp [h0, rat_natCast_eq_intCast_g15]
  · by_cases h1 : k = 1
    · simp [h1]
    · simp [h0, h1]
def HDelta_1i (j c k : Nat) : Int × Bool :=
  let d1 := fact (c - 1 + k + (j - 1) + 1)
  let t1 := tDivNat ((-(j : Int) * ((fact (c - 1 + k) * fact (j - 1) * H_scale : Nat) : Int)), true) d1
  if k = 0 then t1
  else
    let d2 := fact (c + k - 2 + j + 1)
    let t2 := tDivNat (((k * fact (c + k - 2) * fact j * H_scale : Nat) : Int), true) d2
    tAdd t1 t2
private theorem HDelta_1i_ok (j c k : Nat) :
    (HDelta_1i j c k).2 = true →
      ((HDelta_1i j c k).1 : Rat) = (H_scale : Rat) * HDelta_coeff j c k := by
  have hdiv : ∀ (z : Int) (d : Nat) (r : Rat),
      (z : Rat) = (H_scale : Rat) * (r * (d : Rat)) →
      (tDivNat (z, true) d).2 = true →
      ((tDivNat (z, true) d).1 : Rat) = (H_scale : Rat) * r := by
    intro z d r hz hok
    simp only [tDivNat, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok ⊢
    obtain ⟨hd0, hmod⟩ := hok
    have hdvd : (d : Int) ∣ z := Int.dvd_iff_emod_eq_zero.mpr hmod
    have hmul : z / (d : Int) * (d : Int) = z := Int.ediv_mul_cancel hdvd
    have hcast : ((z / (d : Int) : Int) : Rat) * (d : Rat) = (z : Rat) := by
      have := congrArg (fun w : Int => (w : Rat)) hmul
      simpa only [Rat.intCast_mul, rat_natCast_eq_intCast_g15] using this
    have hdR : (d : Rat) ≠ 0 := rat_natCast_ne_zero_g15 hd0
    rw [hz, ← Rat.mul_assoc] at hcast
    rw [Rat.mul_comm _ (d : Rat), Rat.mul_comm _ (d : Rat)] at hcast
    exact rat_mul_left_cancel_g15 hdR hcast
  have ht1 : (tDivNat ((-(j : Int) * ((fact (c - 1 + k) * fact (j - 1) * H_scale : Nat) : Int)), true)
        (fact (c - 1 + k + (j - 1) + 1))).2 = true →
      ((tDivNat ((-(j : Int) * ((fact (c - 1 + k) * fact (j - 1) * H_scale : Nat) : Int)), true)
          (fact (c - 1 + k + (j - 1) + 1))).1 : Rat)
        = (H_scale : Rat) * (-(j : Rat) * beta01_q (c - 1 + k) (j - 1)) := by
    intro hok
    refine hdiv _ _ _ ?_ hok
    unfold beta01_q qdivNat
    have hdne : (fact (c - 1 + k + (j - 1) + 1) : Rat) ≠ 0 := by
      have hfn : ∀ n, fact n ≠ 0 := fun n => by
        induction n with
        | zero => decide
        | succ n ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero n) ih
      exact rat_natCast_ne_zero_g15 (hfn _)
    rw [Rat.mul_assoc (-(j : Rat)), rat_div_mul_cancel_g15 hdne]
    simp only [Int.natCast_mul, Rat.intCast_mul, Rat.intCast_neg, rat_natCast_eq_intCast_g15, rat_natCast_mul]
    ac_rfl
  unfold HDelta_1i HDelta_coeff
  dsimp only
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk, Rat.add_zero]
    exact ht1
  · rw [if_neg hk, if_neg hk]
    simp only [tAdd, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have ht2 : ((tDivNat (((k * fact (c + k - 2) * fact j * H_scale : Nat) : Int), true)
          (fact (c + k - 2 + j + 1))).1 : Rat)
        = (H_scale : Rat) * ((k : Rat) * beta01_q (c + k - 2) j) := by
      refine hdiv _ _ _ ?_ h2
      unfold beta01_q qdivNat
      have hdne : (fact (c + k - 2 + j + 1) : Rat) ≠ 0 := by
        have hfn : ∀ n, fact n ≠ 0 := fun n => by
          induction n with
          | zero => decide
          | succ n ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero n) ih
        exact rat_natCast_ne_zero_g15 (hfn _)
      rw [Rat.mul_assoc (k : Rat), rat_div_mul_cancel_g15 hdne]
      simp only [Int.natCast_mul, Rat.intCast_mul, rat_natCast_eq_intCast_g15, rat_natCast_mul]
      ac_rfl
    rw [Rat.intCast_add, ht1 h1, ht2, ← Rat.mul_add]
private theorem ScaledOK15.mul_HDelta {j c k : Nat} {x : Int × Bool} {r : Rat}
    (hx : ScaledOK15 x r) :
    let h := HDelta_1i j c k
    ScaledOK15 (tDivNat (h.1 * x.1, h.2 && x.2) H_scale) (HDelta_coeff j c k * r) := by
  dsimp only
  have h1 : ScaledOK15 ((HDelta_1i j c k).1 * x.1, (HDelta_1i j c k).2 && x.2)
      ((H_scale : Rat) * (HDelta_coeff j c k * r)) := by
    intro hok
    simp only [Bool.and_eq_true] at hok
    rw [Rat.intCast_mul, HDelta_1i_ok j c k hok.1, hx hok.2]
    ac_rfl
  have h2 := ScaledOK15.divNat H_scale h1
  have hne : (H_scale : Rat) ≠ 0 := by decide +kernel
  have h3 : ((H_scale : Rat) * (HDelta_coeff j c k * r)) / (H_scale : Rat) = HDelta_coeff j c k * r := by
    rw [Rat.div_def, Rat.mul_comm (H_scale : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
  rwa [h3] at h2
def tMulHDelta (j c k : Nat) (x : Int × Bool) : Int × Bool :=
  let h := HDelta_1i j c k
  tDivNat (h.1 * x.1, h.2 && x.2) H_scale
def kap_1t (j1 c1 j2 c2 i j : Nat) : Int × Bool :=
  let d1 := DP0_int j1 j; let pd1 := DP0_pow j1 j
  let d2 := DP0_int j2 i; let pd2 := DP0_pow j2 i
  if c1 = 0 && c2 = 0 then
    tMulInt (d1 * d2) (tOfNatDiv 1 (pd1 + pd2 + 1))
  else if c1 > 0 && c2 = 0 then
    let ph1 := HDelta_pow j1 c1 j
    let t1 := tMulHDelta j1 c1 j (tMulInt d2 (tOfNatDiv 1 (ph1 + pd2 + 1)))
    let t2 := tMulInt (d1 * d2) (B_diag_1t (c1 - 1) pd1 pd2)
    tSub t1 t2
  else if c1 = 0 && c2 > 0 then
    let ph2 := HDelta_pow j2 c2 i
    let t1 := tMulHDelta j2 c2 i (tMulInt d1 (tOfNatDiv 1 (ph2 + pd1 + 1)))
    let t2 := tMulInt (d2 * d1) (B_diag_1t (c2 - 1) pd2 pd1)
    tSub t1 t2
  else
    let ph1 := HDelta_pow j1 c1 j; let ph2 := HDelta_pow j2 c2 i
    let t1 := tMulHDelta j1 c1 j (tMulHDelta j2 c2 i (tOfNatDiv 1 (ph1 + ph2 + 1)))
    let t2 := tMulInt d1 (tMulHDelta j2 c2 i (B_diag_1t (c1 - 1) pd1 ph2))
    let t3 := tMulHDelta j1 c1 j (tMulInt d2 (B_diag_1t (c2 - 1) ph1 pd2))
    let t4 := tMulInt (d1 * d2) (B_diag_1t (c1 + c2 - 1) pd1 pd2)
    let t5 := tMulInt (d1 * d2) (B_B3_1t (c1 - 1) (c2 - 1) pd1 pd2)
    tAdd (tAdd (tSub (tSub t1 t2) t3) t4) t5
private theorem kap_1t_ok (j1 c1 j2 c2 i j : Nat) :
    ScaledOK15 (kap_1t j1 c1 j2 c2 i j) (kap_q j1 c1 j2 c2 i j) := by
  unfold kap_1t kap_q
  dsimp only
  split
  · have h := ScaledOK15.mulInt (DP0_int j1 j * DP0_int j2 i) (ScaledOK15.ofNatDiv 1 (DP0_pow j1 j + DP0_pow j2 i + 1))
    rwa [Rat.intCast_mul, DP0_int_eq, DP0_int_eq] at h
  · split
    · have h1 := ScaledOK15.mul_HDelta (j := j1) (c := c1) (k := j)
        (ScaledOK15.mulInt (DP0_int j2 i) (ScaledOK15.ofNatDiv 1 (HDelta_pow j1 c1 j + DP0_pow j2 i + 1)))
      rw [DP0_int_eq, ← Rat.mul_assoc] at h1
      have h2 := ScaledOK15.mulInt (DP0_int j1 j * DP0_int j2 i) (B_diag_1t_ok (c1 - 1) (DP0_pow j1 j) (DP0_pow j2 i))
      rw [Rat.intCast_mul, DP0_int_eq, DP0_int_eq] at h2
      exact ScaledOK15.sub h1 h2
    · split
      · have h1 := ScaledOK15.mul_HDelta (j := j2) (c := c2) (k := i)
          (ScaledOK15.mulInt (DP0_int j1 j) (ScaledOK15.ofNatDiv 1 (HDelta_pow j2 c2 i + DP0_pow j1 j + 1)))
        rw [DP0_int_eq, ← Rat.mul_assoc] at h1
        have h2 := ScaledOK15.mulInt (DP0_int j2 i * DP0_int j1 j) (B_diag_1t_ok (c2 - 1) (DP0_pow j2 i) (DP0_pow j1 j))
        rw [Rat.intCast_mul, DP0_int_eq, DP0_int_eq] at h2
        exact ScaledOK15.sub h1 h2
      · have h1 := ScaledOK15.mul_HDelta (j := j1) (c := c1) (k := j)
          (ScaledOK15.mul_HDelta (j := j2) (c := c2) (k := i)
            (ScaledOK15.ofNatDiv 1 (HDelta_pow j1 c1 j + HDelta_pow j2 c2 i + 1)))
        rw [← Rat.mul_assoc] at h1
        have h2 := ScaledOK15.mulInt (DP0_int j1 j)
          (ScaledOK15.mul_HDelta (j := j2) (c := c2) (k := i) (B_diag_1t_ok (c1 - 1) (DP0_pow j1 j) (HDelta_pow j2 c2 i)))
        rw [DP0_int_eq, ← Rat.mul_assoc] at h2
        have h3 := ScaledOK15.mul_HDelta (j := j1) (c := c1) (k := j)
          (ScaledOK15.mulInt (DP0_int j2 i) (B_diag_1t_ok (c2 - 1) (HDelta_pow j1 c1 j) (DP0_pow j2 i)))
        rw [DP0_int_eq, ← Rat.mul_assoc] at h3
        have h4 := ScaledOK15.mulInt (DP0_int j1 j * DP0_int j2 i)
          (B_diag_1t_ok (c1 + c2 - 1) (DP0_pow j1 j) (DP0_pow j2 i))
        rw [Rat.intCast_mul, DP0_int_eq, DP0_int_eq] at h4
        have h5 := ScaledOK15.mulInt (DP0_int j1 j * DP0_int j2 i)
          (B_B3_1t_ok (c1 - 1) (c2 - 1) (DP0_pow j1 j) (DP0_pow j2 i))
        rw [Rat.intCast_mul, DP0_int_eq, DP0_int_eq] at h5
        exact ScaledOK15.add (ScaledOK15.add (ScaledOK15.sub (ScaledOK15.sub h1 h2) h3) h4) h5
def cM_hom_1t (r : Fin 5) (j1 c1 j2 c2 : Nat) : Int × Bool :=
  let K := fun i j => tDivNat (tAdd (kap_1t j1 c1 j2 c2 i j) (kap_1t j2 c2 j1 c1 i j)) 2
  match r with
  | ⟨0, _⟩ => tDivNat (K 0 0) 3
  | ⟨1, _⟩ => tMulInt (-1) (tDivNat (tAdd (K 1 0) (K 0 1)) 2)
  | ⟨2, _⟩ => K 1 1
  | ⟨3, _⟩ => tSub (tDivNat (tAdd (K 3 0) (K 0 3)) 6) (tDivNat (tAdd (K 2 1) (K 1 2)) 2)
  | ⟨4, _⟩ => tZero
private theorem cM_hom_1t_ok (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    ScaledOK15 (cM_hom_1t r j1 c1 j2 c2) (cM_hom_q r j1 c1 j2 c2) := by
  have hK := fun i j => ScaledOK15.divNat 2 (ScaledOK15.add (kap_1t_ok j1 c1 j2 c2 i j) (kap_1t_ok j2 c2 j1 c1 i j))
  cases r with
  | mk v hv =>
    match v, hv with
    | 0, _ => exact ScaledOK15.divNat 3 (hK 0 0)
    | 1, _ => exact ScaledOK15.neg (ScaledOK15.divNat 2 (ScaledOK15.add (hK 1 0) (hK 0 1)))
    | 2, _ => exact hK 1 1
    | 3, _ =>
      exact ScaledOK15.sub (ScaledOK15.divNat 6 (ScaledOK15.add (hK 3 0) (hK 0 3)))
        (ScaledOK15.divNat 2 (ScaledOK15.add (hK 2 1) (hK 1 2)))
    | 4, _ => exact ScaledOK15.zero
def lp_pair_1t (c1 c2 p q pa pb : Nat) : Int × Bool :=
  if c1 = 0 && c2 = 0 then
    if pa = 0 && pb = 0 then tOfNatDiv 1 (p + q + 1) else tZero
  else if c1 > 0 && c2 = 0 then
    let t1 := if pb = 0 then B_left_1t (c1 - 1 + pa) p q else tZero
    let t2 := if pa = 0 && pb = 0 then B_diag_1t (c1 - 1) p q else tZero
    tSub t1 t2
  else if c1 = 0 && c2 > 0 then
    let t1 := if pa = 0 then B_right_1t (c2 - 1 + pb) p q else tZero
    let t2 := if pa = 0 && pb = 0 then B_diag_1t (c2 - 1) p q else tZero
    tSub t1 t2
  else
    let tA := tAdd (B_A1_1t (c1 - 1 + pa) (c2 - 1 + pb) p q) (B_A2_1t (c1 - 1 + pa) (c2 - 1 + pb) p q)
    let tB3 := if pa = 0 && pb = 0 then B_B3_1t (c1 - 1) (c2 - 1) p q else tZero
    let tB1 := if pb = 0 then B_B1_1t (c1 - 1 + pa) (c2 - 1) p q else tZero
    let tB2 := if pa = 0 then B_B2_1t (c1 - 1) (c2 - 1 + pb) p q else tZero
    let tD := if pa = 0 && pb = 0 then B_diag_1t (c1 + c2 - 1) p q else tZero
    tAdd (tSub (tSub (tAdd tA tB3) tB1) tB2) tD
private theorem lp_pair_1t_ok (c1 c2 p q pa pb : Nat) :
    ScaledOK15 (lp_pair_1t c1 c2 p q pa pb) (lp_pair_q c1 c2 p q pa pb) := by
  unfold lp_pair_1t lp_pair_q
  split
  · split
    · exact ScaledOK15.ofNatDiv 1 (p + q + 1)
    · exact ScaledOK15.zero
  · split
    · refine ScaledOK15.sub ?_ ?_
      · split
        · exact B_left_1t_ok _ _ _
        · exact ScaledOK15.zero
      · split
        · exact B_diag_1t_ok _ _ _
        · exact ScaledOK15.zero
    · split
      · refine ScaledOK15.sub ?_ ?_
        · split
          · exact B_right_1t_ok _ _ _
          · exact ScaledOK15.zero
        · split
          · exact B_diag_1t_ok _ _ _
          · exact ScaledOK15.zero
      · refine ScaledOK15.add (ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.add
            (ScaledOK15.add (B_A1_1t_ok _ _ _ _) (B_A2_1t_ok _ _ _ _)) ?_) ?_) ?_) ?_
        · split
          · exact B_B3_1t_ok _ _ _ _
          · exact ScaledOK15.zero
        · split
          · exact B_B1_1t_ok _ _ _ _
          · exact ScaledOK15.zero
        · split
          · exact B_B2_1t_ok _ _ _ _
          · exact ScaledOK15.zero
        · split
          · exact B_diag_1t_ok _ _ _
          · exact ScaledOK15.zero
def lp_mom_1t (m : Fin 6) (j1 c1 j2 c2 pa pb : Nat) : Int × Bool :=
  match m with
  | ⟨0, _⟩ => tMulInt ((j1 * j2 : Nat) : Int) (lp_pair_1t c1 c2 (j1 - 1) (j2 - 1) pa pb)
  | ⟨1, _⟩ => tMulInt (j2 : Int) (lp_pair_1t c1 c2 j1 (j2 - 1) pa pb)
  | ⟨2, _⟩ => tMulInt (j1 : Int) (lp_pair_1t c1 c2 (j1 - 1) j2 pa pb)
  | ⟨3, _⟩ => lp_pair_1t c1 c2 j1 j2 pa pb
  | ⟨4, _⟩ => tDivNat (tMulInt (j1 : Int) (lp_pair_1t c1 c2 (j1 - 1) (j2 + 1) pa pb)) (j2 + 1)
  | ⟨5, _⟩ => tDivNat (lp_pair_1t c1 c2 j1 (j2 + 1) pa pb) (j2 + 1)
private theorem lp_mom_1t_ok (m : Fin 6) (j1 c1 j2 c2 pa pb : Nat) :
    ScaledOK15 (lp_mom_1t m j1 c1 j2 c2 pa pb) (lp_mom_q m j1 c1 j2 c2 pa pb) := by
  cases m with
  | mk v hv =>
    match v, hv with
    | 0, _ => exact ScaledOK15.mulInt ((j1 * j2 : Nat) : Int) (lp_pair_1t_ok _ _ _ _ _ _)
    | 1, _ => exact ScaledOK15.mulInt (j2 : Int) (lp_pair_1t_ok _ _ _ _ _ _)
    | 2, _ => exact ScaledOK15.mulInt (j1 : Int) (lp_pair_1t_ok _ _ _ _ _ _)
    | 3, _ => exact lp_pair_1t_ok _ _ _ _ _ _
    | 4, _ => exact ScaledOK15.divNat (j2 + 1) (ScaledOK15.mulInt (j1 : Int) (lp_pair_1t_ok _ _ _ _ _ _))
    | 5, _ => exact ScaledOK15.divNat (j2 + 1) (lp_pair_1t_ok _ _ _ _ _ _)
def lp_hom_one_1t (r : Fin 5) (j1 c1 j2 c2 : Nat) : Int × Bool :=
  let M := fun m pa pb => lp_mom_1t m j1 c1 j2 c2 pa pb
  match r with
  | ⟨0, _⟩ => tDivNat (M 0 0 0) 8
  | ⟨1, _⟩ => tAdd (tSub (tSub (tDivNat (M 0 0 1) 6) (tDivNat (M 0 1 0) 3)) (tDivNat (M 2 0 0) 6)) (tDivNat (M 1 0 0) 3)
  | ⟨2, _⟩ => tSub (tSub (tAdd (tSub (tDivNat (M 0 2 0) 4) (tDivNat (M 0 0 2) 4))
      (tDivNat (tMulInt 3 (M 2 0 1)) 2)) (tDivNat (M 4 0 0) 2)) (tDivNat (M 1 1 0) 2)
  | ⟨3, _⟩ =>
      let s1 := tSub (tSub (tMulInt (-1) (tDivNat (M 0 2 1) 2)) (tDivNat (M 2 0 2) 2)) (tMulInt 2 (M 2 1 1))
      let s2 := tAdd (tAdd (tAdd s1 (tDivNat (M 2 2 0) 2)) (M 4 0 1)) (M 4 1 0)
      tSub (tSub (tAdd (tAdd s2 (M 1 1 1)) (tMulInt 2 (M 3 0 1))) (M 3 1 0)) (M 5 0 0)
  | ⟨4, _⟩ =>
      let t00 := tSub (tAdd (tAdd (tSub (tDivNat (M 0 0 4) 24) (tDivNat (M 0 1 3) 6))
        (tDivNat (M 0 2 2) 4)) (tDivNat (M 0 3 1) 3)) (tDivNat (M 0 4 0) 24)
      let t01 := tSub (tAdd (tAdd (tMulInt (-1) (tDivNat (M 2 0 3) 3)) (M 2 1 2))
        (tDivNat (M 2 2 1) 2)) (tDivNat (M 2 3 0) 3)
      let t02 := tSub (tSub (tDivNat (M 4 0 2) 2) (M 4 1 1)) (tDivNat (M 4 2 0) 2)
      let t10 := tAdd (tSub (tSub (tDivNat (M 1 0 3) 6) (tDivNat (M 1 1 2) 2)) (M 1 2 1)) (tDivNat (M 1 3 0) 6)
      let t11 := tAdd (tSub (tMulInt (-1) (M 3 0 2)) (M 3 1 1)) (M 3 2 0)
      let t12 := tAdd (M 5 0 1) (M 5 1 0)
      tAdd (tAdd (tAdd (tAdd (tAdd t00 t01) t02) t10) t11) t12
private theorem lp_hom_one_1t_ok (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    ScaledOK15 (lp_hom_one_1t r j1 c1 j2 c2) (lp_hom_one_q r j1 c1 j2 c2) := by
  have hM := fun m pa pb => lp_mom_1t_ok m j1 c1 j2 c2 pa pb
  cases r with
  | mk v hv =>
    match v, hv with
    | 0, _ => exact ScaledOK15.divNat 8 (hM 0 0 0)
    | 1, _ => exact ScaledOK15.add (ScaledOK15.sub (ScaledOK15.sub
        (ScaledOK15.divNat 6 (hM 0 0 1)) (ScaledOK15.divNat 3 (hM 0 1 0)))
        (ScaledOK15.divNat 6 (hM 2 0 0))) (ScaledOK15.divNat 3 (hM 1 0 0))
    | 2, _ => exact ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.add (ScaledOK15.sub
        (ScaledOK15.divNat 4 (hM 0 2 0)) (ScaledOK15.divNat 4 (hM 0 0 2)))
        (ScaledOK15.divNat 2 (ScaledOK15.mulInt 3 (hM 2 0 1))))
        (ScaledOK15.divNat 2 (hM 4 0 0))) (ScaledOK15.divNat 2 (hM 1 1 0))
    | 3, _ =>
      exact ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.add (ScaledOK15.add
        (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add
          (ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.neg (ScaledOK15.divNat 2 (hM 0 2 1)))
            (ScaledOK15.divNat 2 (hM 2 0 2))) (ScaledOK15.mulInt 2 (hM 2 1 1)))
          (ScaledOK15.divNat 2 (hM 2 2 0))) (hM 4 0 1)) (hM 4 1 0))
        (hM 1 1 1)) (ScaledOK15.mulInt 2 (hM 3 0 1))) (hM 3 1 0)) (hM 5 0 0)
    | 4, _ =>
      exact ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add
        (ScaledOK15.sub (ScaledOK15.add (ScaledOK15.add (ScaledOK15.sub
          (ScaledOK15.divNat 24 (hM 0 0 4)) (ScaledOK15.divNat 6 (hM 0 1 3)))
          (ScaledOK15.divNat 4 (hM 0 2 2))) (ScaledOK15.divNat 3 (hM 0 3 1)))
          (ScaledOK15.divNat 24 (hM 0 4 0)))
        (ScaledOK15.sub (ScaledOK15.add (ScaledOK15.add
          (ScaledOK15.neg (ScaledOK15.divNat 3 (hM 2 0 3))) (hM 2 1 2))
          (ScaledOK15.divNat 2 (hM 2 2 1))) (ScaledOK15.divNat 3 (hM 2 3 0))))
        (ScaledOK15.sub (ScaledOK15.sub (ScaledOK15.divNat 2 (hM 4 0 2)) (hM 4 1 1))
          (ScaledOK15.divNat 2 (hM 4 2 0))))
        (ScaledOK15.add (ScaledOK15.sub (ScaledOK15.sub
          (ScaledOK15.divNat 6 (hM 1 0 3)) (ScaledOK15.divNat 2 (hM 1 1 2))) (hM 1 2 1))
          (ScaledOK15.divNat 6 (hM 1 3 0))))
        (ScaledOK15.add (ScaledOK15.sub (ScaledOK15.neg (hM 3 0 2)) (hM 3 1 1)) (hM 3 2 0)))
        (ScaledOK15.add (hM 5 0 1) (hM 5 1 0))
def BHB_hom_1t (r : Fin 5) (j1 c1 j2 c2 : Nat) : Int × Bool :=
  tSub (cM_hom_1t r j1 c1 j2 c2) (tAdd (lp_hom_one_1t r j1 c1 j2 c2) (lp_hom_one_1t r j2 c2 j1 c1))
private theorem BHB_hom_1t_ok (r : Fin 5) (j1 c1 j2 c2 : Nat) :
    ScaledOK15 (BHB_hom_1t r j1 c1 j2 c2) (BHB_hom r j1 c1 j2 c2) :=
  ScaledOK15.sub (cM_hom_1t_ok r j1 c1 j2 c2)
    (ScaledOK15.add (lp_hom_one_1t_ok r j1 c1 j2 c2) (lp_hom_one_1t_ok r j2 c2 j1 c1))
def checkPair15 (a b : Fin 15) : Bool :=
  let (j1, c1) := basis15[a.val]!
  let (j2, c2) := basis15[b.val]!
  let d := j1 + c1 + j2 + c2
  let q0 := Q_hom_1t 0 j1 c1 j2 c2
  let q1 := Q_hom_1t 1 j1 c1 j2 c2
  let q2 := Q_hom_1t 2 j1 c1 j2 c2
  let q3 := Q_hom_1t 3 j1 c1 j2 c2
  let q4 := Q_hom_1t 4 j1 c1 j2 c2
  let b0 := BHB_hom_1t 0 j1 c1 j2 c2
  let b1 := BHB_hom_1t 1 j1 c1 j2 c2
  let b2 := BHB_hom_1t 2 j1 c1 j2 c2
  let b3 := BHB_hom_1t 3 j1 c1 j2 c2
  let b4 := BHB_hom_1t 4 j1 c1 j2 c2
  let sumHalf := tAdd (tAdd (tAdd (tAdd
      (tDivNat q0 (2 ^ (d - 1)))
      (tDivNat q1 (2 ^ d)))
      (tDivNat q2 (2 ^ (d + 1))))
      (tDivNat q3 (2 ^ (d + 2))))
      (tDivNat q4 (2 ^ (d + 3)))
  tEqScaled b0 q0 && tEqScaled b1 q1 && tEqScaled b2 q2 && tEqScaled b3 q3 && tEqScaled b4 q4
    && tEqRat sumHalf (G15_ref a b)
private theorem G15_ref_symm : ∀ a b : Fin 15, G15_ref a b = G15_ref b a := by decide +kernel
private theorem basis15_j_pos : ∀ a : Fin 15, 1 ≤ (basis15[a.val]!).1 := by decide +kernel
private theorem chk15_row_0 : ∀ b : Fin 15, 0 ≤ b.val → checkPair15 ⟨0, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_1 : ∀ b : Fin 15, 1 ≤ b.val → checkPair15 ⟨1, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_2 : ∀ b : Fin 15, 2 ≤ b.val → checkPair15 ⟨2, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_3 : ∀ b : Fin 15, 3 ≤ b.val → checkPair15 ⟨3, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_4 : ∀ b : Fin 15, 4 ≤ b.val → checkPair15 ⟨4, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_5 : ∀ b : Fin 15, 5 ≤ b.val → checkPair15 ⟨5, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_6 : ∀ b : Fin 15, 6 ≤ b.val → checkPair15 ⟨6, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_7 : ∀ b : Fin 15, 7 ≤ b.val → checkPair15 ⟨7, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_8 : ∀ b : Fin 15, 8 ≤ b.val → checkPair15 ⟨8, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_9 : ∀ b : Fin 15, 9 ≤ b.val → checkPair15 ⟨9, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_10 : ∀ b : Fin 15, 10 ≤ b.val → checkPair15 ⟨10, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_11 : ∀ b : Fin 15, 11 ≤ b.val → checkPair15 ⟨11, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_12 : ∀ b : Fin 15, 12 ≤ b.val → checkPair15 ⟨12, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_13 : ∀ b : Fin 15, 13 ≤ b.val → checkPair15 ⟨13, by decide⟩ b = true := by decide +kernel
private theorem chk15_row_14 : ∀ b : Fin 15, 14 ≤ b.val → checkPair15 ⟨14, by decide⟩ b = true := by decide +kernel
private theorem checkPair15_upper (a b : Fin 15) (hab : a.val ≤ b.val) : checkPair15 a b = true := by
  match a, hab with
  | ⟨0, _⟩, h => exact chk15_row_0 b h
  | ⟨1, _⟩, h => exact chk15_row_1 b h
  | ⟨2, _⟩, h => exact chk15_row_2 b h
  | ⟨3, _⟩, h => exact chk15_row_3 b h
  | ⟨4, _⟩, h => exact chk15_row_4 b h
  | ⟨5, _⟩, h => exact chk15_row_5 b h
  | ⟨6, _⟩, h => exact chk15_row_6 b h
  | ⟨7, _⟩, h => exact chk15_row_7 b h
  | ⟨8, _⟩, h => exact chk15_row_8 b h
  | ⟨9, _⟩, h => exact chk15_row_9 b h
  | ⟨10, _⟩, h => exact chk15_row_10 b h
  | ⟨11, _⟩, h => exact chk15_row_11 b h
  | ⟨12, _⟩, h => exact chk15_row_12 b h
  | ⟨13, _⟩, h => exact chk15_row_13 b h
  | ⟨14, _⟩, h => exact chk15_row_14 b h
private theorem checkPair15_sound (a b : Fin 15) (hchk : checkPair15 a b = true) :
    (∀ r : Fin 5,
      BHB_hom r (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 =
      Q_hom r (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2)
    ∧ G15 a b = G15_ref a b := by
  unfold checkPair15 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hG⟩ := hchk
  refine ⟨?_, ?_⟩
  · intro r
    cases r with
    | mk v hv =>
      match v, hv with
      | 0, _ => exact ScaledOK15.eq_scaled (BHB_hom_1t_ok 0 _ _ _ _) (Q_hom_1t_ok 0 _ _ _ _) h0
      | 1, _ => exact ScaledOK15.eq_scaled (BHB_hom_1t_ok 1 _ _ _ _) (Q_hom_1t_ok 1 _ _ _ _) h1
      | 2, _ => exact ScaledOK15.eq_scaled (BHB_hom_1t_ok 2 _ _ _ _) (Q_hom_1t_ok 2 _ _ _ _) h2
      | 3, _ => exact ScaledOK15.eq_scaled (BHB_hom_1t_ok 3 _ _ _ _) (Q_hom_1t_ok 3 _ _ _ _) h3
      | 4, _ => exact ScaledOK15.eq_scaled (BHB_hom_1t_ok 4 _ _ _ _) (Q_hom_1t_ok 4 _ _ _ _) h4
  · unfold G15
    dsimp only
    rw [Q_marked_eq_hom (basis15_j_pos a) (basis15_j_pos b) (1 / 2)]
    refine ScaledOK15.eq_rat ?_ hG
    exact ScaledOK15.add (ScaledOK15.add (ScaledOK15.add (ScaledOK15.add
      (ScaledOK15.mul_qpow_half _ (Q_hom_1t_ok 0 _ _ _ _))
      (ScaledOK15.mul_qpow_half _ (Q_hom_1t_ok 1 _ _ _ _)))
      (ScaledOK15.mul_qpow_half _ (Q_hom_1t_ok 2 _ _ _ _)))
      (ScaledOK15.mul_qpow_half _ (Q_hom_1t_ok 3 _ _ _ _)))
      (ScaledOK15.mul_qpow_half _ (Q_hom_1t_ok 4 _ _ _ _))
theorem BHB_hom_eq_Q_hom_basis15 (a b : Fin 15) (r : Fin 5) :
    BHB_hom r (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 =
    Q_hom r (basis15[a.val]!).1 (basis15[a.val]!).2 (basis15[b.val]!).1 (basis15[b.val]!).2 := by
  by_cases h : a.val ≤ b.val
  · exact (checkPair15_sound a b (checkPair15_upper a b h)).1 r
  · have h' : b.val ≤ a.val := by omega
    rw [BHB_hom_symm, Q_hom_symm]
    exact (checkPair15_sound b a (checkPair15_upper b a h')).1 r
theorem G15_eq_ref (a b : Fin 15) : G15 a b = G15_ref a b := by
  by_cases h : a.val ≤ b.val
  · exact (checkPair15_sound a b (checkPair15_upper a b h)).2
  · have h' : b.val ≤ a.val := by omega
    have hsym : G15 a b = G15 b a := by
      unfold G15 Q_marked; dsimp only; rw [Rat.add_comm]
    rw [hsym, G15_ref_symm a b]
    exact (checkPair15_sound b a (checkPair15_upper b a h')).2
def UnnormOK (p : Int × Nat) (r : Rat) : Prop :=
  p.2 ≠ 0 ∧ (p.1 : Rat) = r * (p.2 : Rat)
def unnormAdd (p q : Int × Nat) : Int × Nat :=
  (p.1 * (q.2 : Int) + q.1 * (p.2 : Int), p.2 * q.2)
def ratTripleUnnorm (a b c : Rat) : Int × Nat :=
  (a.num * b.num * c.num, a.den * b.den * c.den)
def ldltSumUnnorm (i j : Fin 15) : Nat → Int × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let acc := ldltSumUnnorm i j n
    if h : n < 15 then
      let t := ratTripleUnnorm (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)
      if t.1 == 0 then acc else unnormAdd acc t
    else acc
def unnormEqRat (p : Int × Nat) (q : Rat) : Bool :=
  (p.2 != 0) && (p.1 * (q.den : Int) == q.num * (p.2 : Int))
private theorem UnnormOK.zero : UnnormOK (0, 1) 0 := by
  exact ⟨by decide, by simp⟩
private theorem UnnormOK.add {p q : Int × Nat} {r₁ r₂ : Rat}
    (hp : UnnormOK p r₁) (hq : UnnormOK q r₂) : UnnormOK (unnormAdd p q) (r₁ + r₂) := by
  refine ⟨Nat.mul_ne_zero hp.1 hq.1, ?_⟩
  unfold unnormAdd
  have hcast : ((p.2 * q.2 : Nat) : Rat) = (p.2 : Rat) * (q.2 : Rat) := by
    rw [← rat_natCast_eq_intCast_g15 (p.2 * q.2), Int.natCast_mul, Rat.intCast_mul]; rfl
  simp only [Rat.intCast_add, Rat.intCast_mul, rat_natCast_eq_intCast_g15, hcast]
  rw [hp.2, hq.2, Rat.add_mul]
  have h1 : r₁ * (p.2 : Rat) * (q.2 : Rat) = r₁ * ((p.2 : Rat) * (q.2 : Rat)) := by rw [Rat.mul_assoc]
  have h2 : r₂ * (q.2 : Rat) * (p.2 : Rat) = r₂ * ((p.2 : Rat) * (q.2 : Rat)) := by
    rw [Rat.mul_assoc, Rat.mul_comm (q.2 : Rat) (p.2 : Rat)]
  rw [h1, h2]
private theorem UnnormOK.triple (a b c : Rat) : UnnormOK (ratTripleUnnorm a b c) (a * b * c) := by
  unfold ratTripleUnnorm
  refine ⟨Nat.mul_ne_zero (Nat.mul_ne_zero a.den_nz b.den_nz) c.den_nz, ?_⟩
  have ha : (a.num : Rat) = a * (a.den : Rat) := by
    have h := rat_div_mul_cancel_g15 (a := (a.num : Rat)) (rat_natCast_ne_zero_g15 a.den_nz)
    rw [← rat_eq_num_div_den_g15 a] at h; exact h.symm
  have hb : (b.num : Rat) = b * (b.den : Rat) := by
    have h := rat_div_mul_cancel_g15 (a := (b.num : Rat)) (rat_natCast_ne_zero_g15 b.den_nz)
    rw [← rat_eq_num_div_den_g15 b] at h; exact h.symm
  have hc : (c.num : Rat) = c * (c.den : Rat) := by
    have h := rat_div_mul_cancel_g15 (a := (c.num : Rat)) (rat_natCast_ne_zero_g15 c.den_nz)
    rw [← rat_eq_num_div_den_g15 c] at h; exact h.symm
  have hcast : (((a.den * b.den * c.den : Nat) : Rat)) = (a.den : Rat) * (b.den : Rat) * (c.den : Rat) := by
    rw [← rat_natCast_eq_intCast_g15 (a.den * b.den * c.den), Int.natCast_mul, Int.natCast_mul,
      Rat.intCast_mul, Rat.intCast_mul]; rfl
  simp only [Rat.intCast_mul, ha, hb, hc, hcast]
  ac_rfl
private theorem ldltSumUnnorm_ok (i j : Fin 15) (n : Nat) :
    UnnormOK (ldltSumUnnorm i j n)
      (sumRange n fun k => if h : k < 15 then L15 i ⟨k, h⟩ * d15 ⟨k, h⟩ * L15 j ⟨k, h⟩ else 0) := by
  induction n with
  | zero => exact UnnormOK.zero
  | succ n ih =>
    simp only [ldltSumUnnorm, sumRange]
    split
    · rename_i h
      have ht := UnnormOK.triple (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)
      split
      · rename_i hz
        have hnum0 : (ratTripleUnnorm (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)).1 = 0 := beq_iff_eq.mp hz
        have hr0 : L15 i ⟨n, h⟩ * d15 ⟨n, h⟩ * L15 j ⟨n, h⟩ = 0 := by
          have h1 := ht.2
          rw [hnum0, Rat.intCast_zero] at h1
          have hden : ((ratTripleUnnorm (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)).2 : Rat) ≠ 0 :=
            rat_natCast_ne_zero_g15 ht.1
          have h2 : ((ratTripleUnnorm (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)).2 : Rat)
              * (L15 i ⟨n, h⟩ * d15 ⟨n, h⟩ * L15 j ⟨n, h⟩)
              = ((ratTripleUnnorm (L15 i ⟨n, h⟩) (d15 ⟨n, h⟩) (L15 j ⟨n, h⟩)).2 : Rat) * 0 := by
            rw [Rat.mul_comm, ← h1, Rat.mul_zero]
          exact rat_mul_left_cancel_g15 hden h2
        rw [hr0, Rat.add_zero]
        exact ih
      · exact UnnormOK.add ih ht
    · rw [Rat.add_zero]; exact ih
private theorem UnnormOK.eq_rat {p : Int × Nat} {r q : Rat}
    (hp : UnnormOK p r) (hchk : unnormEqRat p q = true) : q = r := by
  simp only [unnormEqRat, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
  obtain ⟨_, heq⟩ := hchk
  have hcast : (p.1 : Rat) * (q.den : Rat) = (q.num : Rat) * (p.2 : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) heq
    simpa only [Rat.intCast_mul, rat_natCast_eq_intCast_g15] using this
  have hqden : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero_g15 q.den_nz
  have hpden : (p.2 : Rat) ≠ 0 := rat_natCast_ne_zero_g15 hp.1
  have hq : (q.num : Rat) = q * (q.den : Rat) := by
    have h1 := rat_div_mul_cancel_g15 (a := (q.num : Rat)) hqden
    rw [← rat_eq_num_div_den_g15 q] at h1; exact h1.symm
  rw [hp.2, hq] at hcast
  have h1 : (p.2 : Rat) * (r * (q.den : Rat)) = (p.2 : Rat) * (q * (q.den : Rat)) := by
    calc (p.2 : Rat) * (r * (q.den : Rat)) = r * (p.2 : Rat) * (q.den : Rat) := by ac_rfl
      _ = q * (q.den : Rat) * (p.2 : Rat) := hcast
      _ = (p.2 : Rat) * (q * (q.den : Rat)) := by ac_rfl
  have h2 := rat_mul_left_cancel_g15 hpden h1
  rw [Rat.mul_comm r, Rat.mul_comm q] at h2
  exact (rat_mul_left_cancel_g15 hqden h2).symm
theorem L15_upper_zero : ∀ i j : Fin 15, i.val < j.val → L15 i j = 0 := by decide +kernel
theorem L15_diag_one : ∀ i : Fin 15, L15 i i = 1 := by decide +kernel
theorem d15_pos : ∀ k : Fin 15, 0 < d15 k := by decide +kernel
private theorem ldlt15_unnorm_chk :
    ∀ i j : Fin 15, unnormEqRat (ldltSumUnnorm i j 15) (G15_ref i j) = true := by decide +kernel
theorem G15_ref_eq_ldlt (i j : Fin 15) :
    G15_ref i j = sumFin fun k => L15 i k * d15 k * L15 j k :=
  UnnormOK.eq_rat (ldltSumUnnorm_ok i j 15) (ldlt15_unnorm_chk i j)
theorem G15_eq_ldlt (i j : Fin 15) :
    G15 i j = sumFin fun k => L15 i k * d15 k * L15 j k :=
  (G15_eq_ref i j).trans (G15_ref_eq_ldlt i j)
theorem G15_posDef : ∀ x : Fin 15 → Rat, (∃ i : Fin 15, x i ≠ 0) → 0 < quadForm G15 x :=
  quadForm_pos_of_ldlt G15 L15 d15 L15_upper_zero L15_diag_one d15_pos G15_eq_ldlt
end Distinct67.MarkedGram
end Src_MarkedGram15
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
