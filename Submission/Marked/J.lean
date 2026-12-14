/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Raw
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomJ
namespace Distinct67.MarkedPF.Mom
def ieq (a b : Int) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun n => Nat.beq m n))
noncomputable def tl {α : Type} (l : List α) : List α := List.casesOn (motive := fun _ => List α) l [] (fun _ t => t)
noncomputable def lgetI (l : List Int) : Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => 0)
    (fun a _ ih k => Nat.casesOn (motive := fun _ => Int) k a (fun k' => ih k')) l
noncomputable def lgetL (l : List (List Int)) : Nat → List Int :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List Int) k a (fun k' => ih k')) l
noncomputable def rapp (pre : List Nat) (l : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc) (fun a _ ih acc => ih (a :: acc)) pre) l
noncomputable def len (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
section
variable (wts : List Nat)
noncomputable def mrow (c : Nat) : List Int :=
  (List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun w _ ih pw => Int.ofNat (Nat.mul pw w) :: ih (Nat.mul pw c)) wts) (Nat.mul c c)
end
noncomputable def dot (q : List Int) : List Int → Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun a _ ih m => List.casesOn (motive := fun _ => Int) m 0 (fun b m' => Int.add (Int.mul a b) (ih m'))) q
noncomputable def ipq (p q : List Int) : List Int → Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun a _ ih m => Int.add (Int.mul a (dot q m)) (ih (tl m))) p
noncomputable def oneP (wts : List Nat) (f g : List (Nat × List Int)) : Int :=
  List.rec (motive := fun _ => Int) 0
    (fun x _ ih => Int.add (List.rec (motive := fun _ => Int) 0
      (fun y _ ih2 => Int.add (ipq x.2 y.2 (mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1))) ih2) g) ih) f
noncomputable def meanP (wts : List Nat) (f : List (Nat × List Int)) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun x _ ih => Int.add (dot x.2 (mrow wts x.1)) ih) f
noncomputable def rowOK (wts : List Nat) (f : List (Nat × List Int)) :
    List (List (Nat × List Int)) → List Int → Bool :=
  List.rec (motive := fun _ => List Int → Bool) (fun r => List.casesOn (motive := fun _ => Bool) r true (fun _ _ => false))
    (fun g _ ih r => List.casesOn (motive := fun _ => Bool) r false (fun x r' => ieq (oneP wts f g) x && ih r'))
noncomputable def tblOK (wts : List Nat) (fs : List (List (Nat × List Int))) (TI : List (List Int)) (TJ : List Int) :
    Bool :=
  (List.rec (motive := fun _ => List (List Int) → List Int → Bool)
    (fun R J => List.casesOn (motive := fun _ => Bool) R
      (List.casesOn (motive := fun _ => Bool) J true (fun _ _ => false)) (fun _ _ => false))
    (fun f _ ih R J => List.casesOn (motive := fun _ => Bool) R false (fun row R' =>
      List.casesOn (motive := fun _ => Bool) J false (fun j J' =>
        ieq (meanP wts f) j && rowOK wts f fs row && ih R' J'))) fs) TI TJ
noncomputable def picks (F : Nat → List Nat → Int) (C : List Nat) : Int :=
  (List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (rapp pre C')) (ih (c :: pre))) C) []
noncomputable def perm (TI : List (List Int)) (A : List Nat) : List Nat → Int :=
  List.rec (motive := fun _ => List Nat → Int)
    (fun C => List.casesOn (motive := fun _ => Int) C 1 (fun _ _ => 0))
    (fun a _ ih C => let row := lgetL TI a; picks (fun c C' => Int.mul (lgetI row c) (ih C')) C) A
noncomputable def pairN (TI : List (List Int)) (TJ : List Int) (A C : List Nat) : Int :=
  let r := len A
  let s := len C
  cond (Nat.beq r s) (perm TI A C)
    (cond (Nat.beq r (Nat.succ s)) (Int.neg (picks (fun a A' => Int.mul (lgetI TJ a) (perm TI A' C)) A))
      (cond (Nat.beq s (Nat.succ r)) (Int.neg (picks (fun c C' => Int.mul (lgetI TJ c) (perm TI A C')) C)) 0))
noncomputable def rowRefOK (TI : List (List Int)) (TJ : List Int) (A : List Nat) : List (List Nat × Int) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => ieq (pairN TI TJ A x.1) x.2 && ih)
noncomputable def rowsOK (TI : List (List Int)) (TJ : List Int) : List (List Nat × List (List Nat × Int)) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => rowRefOK TI TJ x.1 x.2 && ih)
end Distinct67.MarkedPF.Mom
end Src_Distinct67_MarkedPF_MomJ
section Src_Distinct67_MarkedPF_MomJData
namespace Distinct67.MarkedPF.Mom
noncomputable def wts : List Nat := [(nat_lit 1549522252122998353200), (nat_lit 1033014834748665568800), (nat_lit 774761126061499176600), (nat_lit 619808900849199341280), (nat_lit 516507417374332784400), (nat_lit 442720643463713815200), (nat_lit 387380563030749588300), (nat_lit 344338278249555189600), (nat_lit 309904450424599670640), (nat_lit 281731318567817882400), (nat_lit 258253708687166392200), (nat_lit 238388038788153592800), (nat_lit 221360321731856907600), (nat_lit 206602966949733113760), (nat_lit 193690281515374794150), (nat_lit 182296735543882159200), (nat_lit 172169139124777594800), (nat_lit 163107605486631405600), (nat_lit 154952225212299835320), (nat_lit 147573547821237938400), (nat_lit 140865659283908941200), (nat_lit 134741065401999856800), (nat_lit 129126854343583196100), (nat_lit 123961780169839868256), (nat_lit 119194019394076796400), (nat_lit 114779426083185063200), (nat_lit 110680160865928453800), (nat_lit 106863603594689541600), (nat_lit 103301483474866556880), (nat_lit 99969177556322474400), (nat_lit 96845140757687397075), (nat_lit 93910439522605960800), (nat_lit 91148367771941079600), (nat_lit 88544128692742763040), (nat_lit 86084569562388797400), (nat_lit 83757959574216127200), (nat_lit 81553802743315702800), (nat_lit 79462679596051197600), (nat_lit 77476112606149917660), (nat_lit 75586451323073090400), (nat_lit 73786773910618969200), (nat_lit 72070802424325504800), (nat_lit 70432829641954470600), (nat_lit 68867655649911037920), (nat_lit 67370532700999928400), (nat_lit 65937117111616951200), (nat_lit 64563427171791598050), (nat_lit 63245806209101973600), (nat_lit 61980890084919934128), (nat_lit 60765578514627386400), (nat_lit 59597009697038398200)]
noncomputable def pfs : List (List (Nat × List Int)) := [[((nat_lit 10), [(Int.ofNat (nat_lit 1))])], [((nat_lit 10), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 10), [(Int.ofNat (nat_lit 300)), (Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))])], [((nat_lit 10), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))])], [((nat_lit 1), [(Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 2))]), ((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 0))])], [((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))]), ((nat_lit 2), [(Int.negSucc (nat_lit 3)), (Int.ofNat (nat_lit 2))]), ((nat_lit 3), [(Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 0))])], [((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 0))]), ((nat_lit 3), [(Int.negSucc (nat_lit 5)), (Int.ofNat (nat_lit 2))]), ((nat_lit 4), [(Int.ofNat (nat_lit 4)), (Int.negSucc (nat_lit 0))])], [((nat_lit 3), [(Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 0))]), ((nat_lit 4), [(Int.negSucc (nat_lit 7)), (Int.ofNat (nat_lit 2))]), ((nat_lit 5), [(Int.ofNat (nat_lit 5)), (Int.negSucc (nat_lit 0))])], [((nat_lit 4), [(Int.ofNat (nat_lit 4)), (Int.negSucc (nat_lit 0))]), ((nat_lit 5), [(Int.negSucc (nat_lit 9)), (Int.ofNat (nat_lit 2))]), ((nat_lit 6), [(Int.ofNat (nat_lit 6)), (Int.negSucc (nat_lit 0))])], [((nat_lit 5), [(Int.ofNat (nat_lit 5)), (Int.negSucc (nat_lit 0))]), ((nat_lit 6), [(Int.negSucc (nat_lit 11)), (Int.ofNat (nat_lit 2))]), ((nat_lit 7), [(Int.ofNat (nat_lit 7)), (Int.negSucc (nat_lit 0))])], [((nat_lit 6), [(Int.ofNat (nat_lit 6)), (Int.negSucc (nat_lit 0))]), ((nat_lit 7), [(Int.negSucc (nat_lit 13)), (Int.ofNat (nat_lit 2))]), ((nat_lit 8), [(Int.ofNat (nat_lit 8)), (Int.negSucc (nat_lit 0))])], [((nat_lit 7), [(Int.ofNat (nat_lit 7)), (Int.negSucc (nat_lit 0))]), ((nat_lit 8), [(Int.negSucc (nat_lit 15)), (Int.ofNat (nat_lit 2))]), ((nat_lit 9), [(Int.ofNat (nat_lit 9)), (Int.negSucc (nat_lit 0))])], [((nat_lit 9), [(Int.ofNat (nat_lit 9)), (Int.negSucc (nat_lit 0))]), ((nat_lit 10), [(Int.negSucc (nat_lit 19)), (Int.ofNat (nat_lit 2))]), ((nat_lit 11), [(Int.ofNat (nat_lit 11)), (Int.negSucc (nat_lit 0))])], [((nat_lit 10), [(Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))]), ((nat_lit 11), [(Int.negSucc (nat_lit 21)), (Int.ofNat (nat_lit 2))]), ((nat_lit 12), [(Int.ofNat (nat_lit 12)), (Int.negSucc (nat_lit 0))])], [((nat_lit 11), [(Int.ofNat (nat_lit 11)), (Int.negSucc (nat_lit 0))]), ((nat_lit 12), [(Int.negSucc (nat_lit 23)), (Int.ofNat (nat_lit 2))]), ((nat_lit 13), [(Int.ofNat (nat_lit 13)), (Int.negSucc (nat_lit 0))])], [((nat_lit 12), [(Int.ofNat (nat_lit 12)), (Int.negSucc (nat_lit 0))]), ((nat_lit 13), [(Int.negSucc (nat_lit 25)), (Int.ofNat (nat_lit 2))]), ((nat_lit 14), [(Int.ofNat (nat_lit 14)), (Int.negSucc (nat_lit 0))])], [((nat_lit 13), [(Int.ofNat (nat_lit 13)), (Int.negSucc (nat_lit 0))]), ((nat_lit 14), [(Int.negSucc (nat_lit 27)), (Int.ofNat (nat_lit 2))]), ((nat_lit 15), [(Int.ofNat (nat_lit 15)), (Int.negSucc (nat_lit 0))])], [((nat_lit 14), [(Int.ofNat (nat_lit 14)), (Int.negSucc (nat_lit 0))]), ((nat_lit 15), [(Int.negSucc (nat_lit 29)), (Int.ofNat (nat_lit 2))]), ((nat_lit 16), [(Int.ofNat (nat_lit 16)), (Int.negSucc (nat_lit 0))])], [((nat_lit 15), [(Int.ofNat (nat_lit 15)), (Int.negSucc (nat_lit 0))]), ((nat_lit 16), [(Int.negSucc (nat_lit 31)), (Int.ofNat (nat_lit 2))]), ((nat_lit 17), [(Int.ofNat (nat_lit 17)), (Int.negSucc (nat_lit 0))])], [((nat_lit 16), [(Int.ofNat (nat_lit 16)), (Int.negSucc (nat_lit 0))]), ((nat_lit 17), [(Int.negSucc (nat_lit 33)), (Int.ofNat (nat_lit 2))]), ((nat_lit 18), [(Int.ofNat (nat_lit 18)), (Int.negSucc (nat_lit 0))])], [((nat_lit 17), [(Int.ofNat (nat_lit 17)), (Int.negSucc (nat_lit 0))]), ((nat_lit 18), [(Int.negSucc (nat_lit 35)), (Int.ofNat (nat_lit 2))]), ((nat_lit 19), [(Int.ofNat (nat_lit 19)), (Int.negSucc (nat_lit 0))])], [((nat_lit 18), [(Int.ofNat (nat_lit 18)), (Int.negSucc (nat_lit 0))]), ((nat_lit 19), [(Int.negSucc (nat_lit 37)), (Int.ofNat (nat_lit 2))]), ((nat_lit 20), [(Int.ofNat (nat_lit 20)), (Int.negSucc (nat_lit 0))])], [((nat_lit 20), [(Int.ofNat (nat_lit 45965123703272439808000000000000000000000000)), (Int.negSucc (nat_lit 1728225887626248191999999999999999999999999)), (Int.ofNat (nat_lit 37639055696294707200000000000000000000000)), (Int.negSucc (nat_lit 129934660843205836799999999999999999999999)), (Int.ofNat (nat_lit 89071967095526338560000000000000000000000)), (Int.negSucc (nat_lit 35471862079235290275839999999999999999999)), (Int.ofNat (nat_lit 8777867802064657121280000000000000000000)), (Int.negSucc (nat_lit 1414632892125681626111999999999999999999)), (Int.ofNat (nat_lit 152456666322658553856000000000000000000)), (Int.negSucc (nat_lit 11078874055625868127999999999999999999)), (Int.ofNat (nat_lit 537075106008898609152000000000000000)), (Int.negSucc (nat_lit 16760707620517900166399999999999999)), (Int.ofNat (nat_lit 313247700380160000000000000000000)), (Int.negSucc (nat_lit 3060147393893217599999999999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1160088944549130960000000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2661068605690199249999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4901895453505050000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 6165350640155849999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4658890730130000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1590710978492))])]]
noncomputable def tblI : List (List Int) := [[(Int.ofNat (nat_lit 154952225212299835320000)), (Int.ofNat (nat_lit 1033014834748665568800000)), (Int.ofNat (nat_lit 49068204650561614518000000)), (Int.ofNat (nat_lit 61980890084919934128000000)), (Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 21693311529721976944800)), (Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 14978715103855650747600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4874429693278245217695280547536815767280000000000000000000000000000))], [(Int.ofNat (nat_lit 1033014834748665568800000)), (Int.ofNat (nat_lit 7747611260614991766000000)), (Int.ofNat (nat_lit 325399672945829654172000000)), (Int.ofNat (nat_lit 516507417374332784400000000)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 3615551921620329490800)), (Int.ofNat (nat_lit 12912685434358319610000)), (Int.ofNat (nat_lit 28407907955588303142000)), (Int.ofNat (nat_lit 50101219485310280086800)), (Int.ofNat (nat_lit 77992620023524250444400)), (Int.ofNat (nat_lit 112082109570230214214800)), (Int.ofNat (nat_lit 152369688125428171398000)), (Int.ofNat (nat_lit 198855355689118121994000)), (Int.ofNat (nat_lit 144880330573500346024200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 30372364969481834220789320257501110414000000000000000000000000000000))], [(Int.ofNat (nat_lit 49068204650561614518000000)), (Int.ofNat (nat_lit 325399672945829654172000000)), (Int.ofNat (nat_lit 15546873262967416810440000000)), (Int.ofNat (nat_lit 19332134764582169930400000000)), (Int.ofNat (nat_lit 157379810073959199406680)), (Int.ofNat (nat_lit 961220303733633311768400)), (Int.ofNat (nat_lit 1960662156352967249582400)), (Int.ofNat (nat_lit 2984896365006269161047600)), (Int.ofNat (nat_lit 4015328662668063065925600)), (Int.ofNat (nat_lit 5033364782312872983978000)), (Int.ofNat (nat_lit 6020410456915222934966400)), (Int.ofNat (nat_lit 6957871419449636938652400)), (Int.ofNat (nat_lit 7827153402890639014797600)), (Int.ofNat (nat_lit 4540255150945597474711320)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1548145314960826203464738615586491818284000000000000000000000000000000))], [(Int.ofNat (nat_lit 61980890084919934128000000)), (Int.ofNat (nat_lit 516507417374332784400000000)), (Int.ofNat (nat_lit 19332134764582169930400000000)), (Int.ofNat (nat_lit 38738056303074958830000000000)), (Int.ofNat (nat_lit 103301483474866556880)), (Int.ofNat (nat_lit 6404691975441726526560)), (Int.ofNat (nat_lit 62187493051869667241760)), (Int.ofNat (nat_lit 279120608349089436689760)), (Int.ofNat (nat_lit 843146708121860837254560)), (Int.ofNat (nat_lit 2014585530726847592273760)), (Int.ofNat (nat_lit 4128133882622617346038560)), (Int.ofNat (nat_lit 7592865638369641663793760)), (Int.ofNat (nat_lit 12892231740630296031737760)), (Int.ofNat (nat_lit 13578050289419935102864080)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1689307262246978796099388337026748869248000000000000000000000000000000))], [(Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 157379810073959199406680)), (Int.ofNat (nat_lit 103301483474866556880)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 23292358871677818259834045778379349612278805649624520748624645800))], [(Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 3615551921620329490800)), (Int.ofNat (nat_lit 961220303733633311768400)), (Int.ofNat (nat_lit 6404691975441726526560)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 2066029669497331137600)), (Int.ofNat (nat_lit 774761126061499176600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 136022468727307326174076450339835595569703224724609819487434433200))], [(Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 12912685434358319610000)), (Int.ofNat (nat_lit 1960662156352967249582400)), (Int.ofNat (nat_lit 62187493051869667241760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 774761126061499176600)), (Int.ofNat (nat_lit 4132059338994662275200)), (Int.ofNat (nat_lit 1291268543435831961000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 261267096650250474102115686329613887646790680103852544456806050000))], [(Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 28407907955588303142000)), (Int.ofNat (nat_lit 2984896365006269161047600)), (Int.ofNat (nat_lit 279120608349089436689760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1291268543435831961000)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 1807775960810164745400)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 373703948339483662738742374804822451455303210789988383414787886000))], [(Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 50101219485310280086800)), (Int.ofNat (nat_lit 4015328662668063065925600)), (Int.ofNat (nat_lit 843146708121860837254560)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1807775960810164745400)), (Int.ofNat (nat_lit 8264118677989324550400)), (Int.ofNat (nat_lit 2324283378184497529800)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 471988994032427312032301746051636971048263565126885560148160741200))], [(Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 77992620023524250444400)), (Int.ofNat (nat_lit 5033364782312872983978000)), (Int.ofNat (nat_lit 2014585530726847592273760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2324283378184497529800)), (Int.ofNat (nat_lit 10330148347486655688000)), (Int.ofNat (nat_lit 2840790795558830314200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 554806644619252096734456937425668744657204593863070763671387911600))], [(Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 112082109570230214214800)), (Int.ofNat (nat_lit 6020410456915222934966400)), (Int.ofNat (nat_lit 4128133882622617346038560)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2840790795558830314200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 3357298212933163098600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 621114400891853782235820399654859091237316159456361933002708565200))], [(Int.ofNat (nat_lit 21693311529721976944800)), (Int.ofNat (nat_lit 152369688125428171398000)), (Int.ofNat (nat_lit 6957871419449636938652400)), (Int.ofNat (nat_lit 7592865638369641663793760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3357298212933163098600)), (Int.ofNat (nat_lit 14462207686481317963200)), (Int.ofNat (nat_lit 3873805630307495883000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 669825735563912786208191836758799541326757399190927179427173454000))], [(Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 198855355689118121994000)), (Int.ofNat (nat_lit 7827153402890639014797600)), (Int.ofNat (nat_lit 12892231740630296031737760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3873805630307495883000)), (Int.ofNat (nat_lit 16528237355978649100800)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 699625090774743299262349231025947738860500352057024927522670962000))], [(Int.ofNat (nat_lit 14978715103855650747600)), (Int.ofNat (nat_lit 144880330573500346024200)), (Int.ofNat (nat_lit 4540255150945597474711320)), (Int.ofNat (nat_lit 13578050289419935102864080)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 20660296694973311376000)), (Int.ofNat (nat_lit 5423327882430494236200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 700218002870081213770153386693523737943716299525805236412003771600))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 5423327882430494236200)), (Int.ofNat (nat_lit 22726326364470642513600)), (Int.ofNat (nat_lit 5939835299804827020600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 673810715218710397919581655598855557904501274656737054113391137200))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 5939835299804827020600)), (Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 6456342717179159805000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 633625323311967924459342823742038494923221580215884751964338098000))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6456342717179159805000)), (Int.ofNat (nat_lit 26858385703465304788800)), (Int.ofNat (nat_lit 6972850134553492589400)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 582393679058336827274789208822986963333077899981328047789007278000))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6972850134553492589400)), (Int.ofNat (nat_lit 28924415372962635926400)), (Int.ofNat (nat_lit 7489357551927825373800)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 521501299875061022102355914371186347328729733129422454449982677200))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 7489357551927825373800)), (Int.ofNat (nat_lit 30990445042459967064000)), (Int.ofNat (nat_lit 8005864969302158158200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 451568808028353486710432020372264099756186652216150281658696871600))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 8005864969302158158200)), (Int.ofNat (nat_lit 33056474711957298201600)), (Int.ofNat (nat_lit 8522372386676490942600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 373627468736821432338061685893619863647164300519844779447690149200))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 8522372386676490942600)), (Int.ofNat (nat_lit 35122504381454629339200)), (Int.ofNat (nat_lit 9038879804050823727000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 289153980370841119364406588450959620447171496733538194209747982000))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 9038879804050823727000)), (Int.ofNat (nat_lit 37188534050951960476800)), (Int.ofNat (nat_lit 9555387221425156511400)), (Int.ofNat (nat_lit 198731030819578137103656504502479730765746697261748034756348834000))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 9555387221425156511400)), (Int.ofNat (nat_lit 39254563720449291614400)), (Int.ofNat (nat_lit 102098433774519868161301059129362945925919884624896845045262305200))], [(Int.ofNat (nat_lit 4874429693278245217695280547536815767280000000000000000000000000000)), (Int.ofNat (nat_lit 30372364969481834220789320257501110414000000000000000000000000000000)), (Int.ofNat (nat_lit 1548145314960826203464738615586491818284000000000000000000000000000000)), (Int.ofNat (nat_lit 1689307262246978796099388337026748869248000000000000000000000000000000)), (Int.ofNat (nat_lit 23292358871677818259834045778379349612278805649624520748624645800)), (Int.ofNat (nat_lit 136022468727307326174076450339835595569703224724609819487434433200)), (Int.ofNat (nat_lit 261267096650250474102115686329613887646790680103852544456806050000)), (Int.ofNat (nat_lit 373703948339483662738742374804822451455303210789988383414787886000)), (Int.ofNat (nat_lit 471988994032427312032301746051636971048263565126885560148160741200)), (Int.ofNat (nat_lit 554806644619252096734456937425668744657204593863070763671387911600)), (Int.ofNat (nat_lit 621114400891853782235820399654859091237316159456361933002708565200)), (Int.ofNat (nat_lit 669825735563912786208191836758799541326757399190927179427173454000)), (Int.ofNat (nat_lit 699625090774743299262349231025947738860500352057024927522670962000)), (Int.ofNat (nat_lit 700218002870081213770153386693523737943716299525805236412003771600)), (Int.ofNat (nat_lit 673810715218710397919581655598855557904501274656737054113391137200)), (Int.ofNat (nat_lit 633625323311967924459342823742038494923221580215884751964338098000)), (Int.ofNat (nat_lit 582393679058336827274789208822986963333077899981328047789007278000)), (Int.ofNat (nat_lit 521501299875061022102355914371186347328729733129422454449982677200)), (Int.ofNat (nat_lit 451568808028353486710432020372264099756186652216150281658696871600)), (Int.ofNat (nat_lit 373627468736821432338061685893619863647164300519844779447690149200)), (Int.ofNat (nat_lit 289153980370841119364406588450959620447171496733538194209747982000)), (Int.ofNat (nat_lit 198731030819578137103656504502479730765746697261748034756348834000)), (Int.ofNat (nat_lit 102098433774519868161301059129362945925919884624896845045262305200)), (Int.ofNat (nat_lit 214963312585418734166870749695720808093869043588285228646400000000000000000000000000000000000000000000000000000))]]
noncomputable def tblJ : List Int := [(Int.ofNat (nat_lit 154952225212299835320000)), (Int.ofNat (nat_lit 1033014834748665568800000)), (Int.ofNat (nat_lit 49068204650561614518000000)), (Int.ofNat (nat_lit 61980890084919934128000000)), (Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 21693311529721976944800)), (Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 30990445042459967064000)), (Int.ofNat (nat_lit 34089489546705963770400)), (Int.ofNat (nat_lit 37188534050951960476800)), (Int.ofNat (nat_lit 40287578555197957183200)), (Int.ofNat (nat_lit 43386623059443953889600)), (Int.ofNat (nat_lit 46485667563689950596000)), (Int.ofNat (nat_lit 49584712067935947302400)), (Int.ofNat (nat_lit 52683756572181944008800)), (Int.ofNat (nat_lit 55782801076427940715200)), (Int.ofNat (nat_lit 58881845580673937421600)), (Int.ofNat (nat_lit 9065346374605584703807449806634064281600000000000000000000000000000))]
end Distinct67.MarkedPF.Mom
end Src_Distinct67_MarkedPF_MomJData
section Src_Distinct67_MarkedPF_MomJSq
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MJ
open B16
def qc (u : ℝ) : ℕ → ℝ
  | 0 => (8486798330521/6553600000000) + (-23625124499361/4096000000000) * u ^ 2 + (5332204493483/51200000000) * u ^ 4 + (-16069414623339/12800000000) * u ^ 6 + (207115222551237/25600000000) * u ^ 8 + (-82484239664827/3200000000) * u ^ 10 + (25602775265977/800000000) * u ^ 12
  | 1 => (23625124499361/2048000000000) * u ^ 1 + (-5332204493483/12800000000) * u ^ 3 + (48208243870017/6400000000) * u ^ 5 + (-207115222551237/3200000000) * u ^ 7 + (82484239664827/320000000) * u ^ 9 + (-76808325797931/200000000) * u ^ 11
  | 2 => (-23625124499361/2048000000000) + (1665427787386701/2560000000000) * u ^ 2 + (-1234893144824031/64000000000) * u ^ 4 + (7427965718448891/32000000000) * u ^ 6 + (-2391938864592849/2000000000) * u ^ 8 + (278379588601257/125000000) * u ^ 10 + (-71271724581057/500000000) * u ^ 12
  | 3 => (-598986888690101/1280000000000) * u ^ 1 + (431422413657081/16000000000) * u ^ 3 + (-7785831576760083/16000000000) * u ^ 5 + (3381437483509371/1000000000) * u ^ 7 + (-818884069181321/100000000) * u ^ 9 + (213815173743171/125000000) * u ^ 11
  | 4 => (598986888690101/2560000000000) + (-1413015433265667/64000000000) * u ^ 2 + (8429836511574359/12800000000) * u ^ 4 + (-52183729061051973/8000000000) * u ^ 6 + (3465393948536949/160000000) * u ^ 8 + (-2870210442190091/250000000) * u ^ 10 + (16086070152971/6250000) * u ^ 12
  | 5 => (330102363570903/32000000000) * u ^ 1 + (-1914878563517339/3200000000) * u ^ 3 + (36477449425085823/4000000000) * u ^ 5 + (-4432884752550969/100000000) * u ^ 7 + (1302232501406837/25000000) * u ^ 9 + (-48258210458913/1562500) * u ^ 11
  | 6 => (-110034121190301/32000000000) + (11720051865995151/32000000000) * u ^ 2 + (-7640700609869943/800000000) * u ^ 4 + (1462319999412657/20000000) * u ^ 6 + (-17168613141468789/100000000) * u ^ 8 + (1217861252687079/6250000) * u ^ 10 + (-48477835248843/1562500) * u ^ 12
  | 7 => (-2287338566116009/16000000000) * u ^ 1 + (3767112250225401/500000000) * u ^ 3 + (-3063028817118501/31250000) * u ^ 5 + (26524850912332773/62500000) * u ^ 7 + (-102014833191271/125000) * u ^ 9 + (145433505746529/390625) * u ^ 11
  | 8 => (2287338566116009/64000000000) + (-17300682815932197/4000000000) * u ^ 2 + (83522645630021367/800000000) * u ^ 4 + (-198622519870743969/250000000) * u ^ 6 + (244906246647803169/100000000) * u ^ 8 + (-27609275403218223/12500000) * u ^ 10 + (624820372845669/3125000) * u ^ 12
  | 9 => (651097221032093/400000000) * u ^ 1 + (-16839581207936839/200000000) * u ^ 3 + (140195972224419111/125000000) * u ^ 5 + (-68018207314902273/12500000) * u ^ 7 + (10545077395625487/1250000) * u ^ 9 + (-1874461118537007/781250) * u ^ 11
  | 10 => (-651097221032093/2000000000) + (95542872494470467/2000000000) * u ^ 2 + (-117463606973189477/100000000) * u ^ 4 + (226652220147484131/25000000) * u ^ 6 + (-142284616804778877/6250000) * u ^ 8 + (10710373401061763/781250) * u ^ 10 + (-248836530441499/390625) * u ^ 12
  | 11 => (-16871920930526397/1000000000) * u ^ 1 + (4422491379743437/5000000) * u ^ 3 + (-5658047830982547/500000) * u ^ 5 + (3530104989317478/78125) * u ^ 7 + (-3837349299759404/78125) * u ^ 9 + (2986038365297988/390625) * u ^ 11
  | 12 => (5623973643508799/2000000000) + (-226266748389610929/500000000) * u ^ 2 + (521862944007302443/50000000) * u ^ 4 + (-418912419048384261/6250000) * u ^ 6 + (191030804885466117/1562500) * u ^ 8 + (-16672047539580433/390625) * u ^ 10 + (308951421156196/390625) * u ^ 12
  | 13 => (35205821244743149/250000000) * u ^ 1 + (-86318793149314271/12500000) * u ^ 3 + (232369961227995591/3125000) * u ^ 5 + (-17306454446212074/78125) * u ^ 7 + (11446480400308954/78125) * u ^ 9 + (-3707417053874352/390625) * u ^ 11
  | 14 => (-5029403034963307/250000000) + (77497797021199191/25000000) * u ^ 2 + (-19035587938185819/312500) * u ^ 4 + (232883071049996367/781250) * u ^ 6 + (-26874345287681892/78125) * u ^ 8 + (20390793796308936/390625) * u ^ 10
  | 15 => (-10567056938564737/12500000) * u ^ 1 + (27960102539981469/781250) * u ^ 3 + (-116736452909277201/390625) * u ^ 5 + (226938915762647088/390625) * u ^ 7 + (-13593862530872624/78125) * u ^ 9
  | 16 => (10567056938564737/100000000) + (-178361059844775951/12500000) * u ^ 2 + (137945359981742313/625000) * u ^ 4 + (-282180625520659866/390625) * u ^ 6 + (30586190694463404/78125) * u ^ 8
  | 17 => (21607209664378767/6250000) * u ^ 1 + (-91213075619338101/781250) * u ^ 3 + (259785337780924956/390625) * u ^ 5 + (-244689525555707232/390625) * u ^ 7
  | 18 => (-2400801073819863/6250000) + (16360477485871662/390625) * u ^ 2 + (-35085950792251359/78125) * u ^ 4 + (285471113148325104/390625) * u ^ 6
  | 19 => (-713247435531059/78125) * u ^ 1 + (16920884070021932/78125) * u ^ 3 + (-244689525555707232/390625) * u ^ 5
  | 20 => (713247435531059/781250) + (-27620854879006389/390625) * u ^ 2 + (30586190694463404/78125) * u ^ 4
  | 21 => (5474403669712978/390625) * u ^ 1 + (-13593862530872624/78125) * u ^ 3
  | 22 => (-497673060882998/390625) + (20390793796308936/390625) * u ^ 2
  | 23 => (-3707417053874352/390625) * u ^ 1
  | 24 => (308951421156196/390625)
  | _ => 0
def kcoef : ℕ → ℝ
  | 0 => (701372126819953/696150000000000)
  | 1 => (-7576135681/10000000000)
  | 2 => (825003823/2500000000)
  | 3 => (-68352357913/3000000000)
  | 4 => (312376437789/1000000000)
  | 5 => (-62200119068723/25000000000)
  | 6 => (5772016083181/468750000)
  | 7 => (-694558790204367/17500000000)
  | 8 => (2673336622957/31250000)
  | 9 => (-223797552836657/1800000000)
  | 10 => (4708821807547/39062500)
  | 11 => (-188095996962287/2500000000)
  | 12 => (17577014/625)
  | 13 => (-1785800299891/325000000)
  | 14 => (0)
  | 15 => (3124566215657/3750000000)
  | 16 => (0)
  | 17 => (-12996672066863/17000000000)
  | 18 => (0)
  | 19 => (7041435687/12500000)
  | 20 => (0)
  | 21 => (-185983428059/656250000)
  | 22 => (0)
  | 23 => (33461831/390625)
  | 24 => (0)
  | 25 => (-114250591/9765625)
  | _ => 0
theorem xu_mul_shift (z u : ℝ) : xuPoly z * xuPoly (z - u) = ∑ k ∈ Finset.range 25, qc u k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc, xuPoly]
  ring
theorem qc_int (u : ℝ) :
    ∑ k ∈ Finset.range 25, qc u k * (((1 / 2 : ℝ) ^ (k + 1) - (u - 1 / 2) ^ (k + 1)) / ((k : ℝ) + 1)) =
      ∑ n ∈ Finset.range 26, kcoef n * u ^ n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc, kcoef]
  norm_num
  ring
theorem g0R_mul_shift {u : ℝ} (h0 : 0 ≤ u) :
    (fun z => g0R z * g0R (z - u)) =
      Set.indicator (Set.Icc (u - 1 / 2) (1 / 2)) (fun z => xuPoly z * xuPoly (z - u)) := by
  funext z
  simp only [g0R, xuLeg_eq', Set.indicator_apply, Set.mem_Icc]
  by_cases hz : u - 1 / 2 ≤ z ∧ z ≤ 1 / 2
  · rw [if_pos hz, if_pos (show (-1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2 from ⟨by linarith [hz.1], hz.2⟩),
      if_pos (show (-1 / 2 : ℝ) ≤ z - u ∧ z - u ≤ 1 / 2 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
  · rw [if_neg hz]
    by_cases ha : (-1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2
    · rw [if_neg (show ¬((-1 / 2 : ℝ) ≤ z - u ∧ z - u ≤ 1 / 2) from
        fun hb => hz ⟨by linarith [hb.1], ha.2⟩), mul_zero]
    · rw [if_neg ha, zero_mul]
theorem phi00_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (phiW W16 1 0 0 u).re = ∑ n ∈ Finset.range 26, kcoef n * u ^ n := by
  have e1 : (phiW W16 1 0 0 u).re = ∫ z, g0R z * g0R (z - u) := by
    unfold phiW
    have e : (fun z => (W16 0).g z * star ((W16 0).g (z - u / 1))) =
        fun z => ((g0R z * g0R (z - u) : ℝ) : ℂ) := by
      funext z
      simp [g0Window, g0]
    rw [e, integral_complex_ofReal]
    simp
  rw [e1, g0R_mul_shift h0, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [xu_mul_shift]
  rw [integral_poly]
  rw [← qc_int u]
end Distinct67.MarkedPF.MJ
end
end Src_Distinct67_MarkedPF_MomJSq
section Src_Distinct67_MarkedPF_MomJSInt
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MJ
def evalP (p : List ℤ) (t : ℝ) : ℝ := p.foldr (fun a acc => (a : ℝ) + t * acc) 0
theorem evalP_nil (t : ℝ) : evalP [] t = 0 := rfl
theorem evalP_cons (a : ℤ) (p : List ℤ) (t : ℝ) : evalP (a :: p) t = a + t * evalP p t := rfl
theorem evalP_eq_sum (p : List ℤ) (t : ℝ) :
    evalP p t = ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := by
  induction p with
  | nil => simp [evalP_nil]
  | cons a p ih =>
    rw [evalP_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem evalP_continuous (p : List ℤ) : Continuous (evalP p) := by
  have : evalP p = fun t => ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := funext (evalP_eq_sum p)
  rw [this]
  fun_prop
def pv (f : List (ℕ × List ℤ)) (t : ℝ) : ℝ := (f.map fun x => Set.indicator (Set.Iic (x.1 : ℝ)) (evalP x.2) t).sum
theorem pv_measurable (f : List (ℕ × List ℤ)) : Measurable (pv f) := by
  induction f with
  | nil => exact measurable_const
  | cons x f ih =>
    have e : pv (x :: f) = fun t => Set.indicator (Set.Iic (x.1 : ℝ)) (evalP x.2) t + pv f t := by
      funext t; simp [pv]
    rw [e]
    exact ((evalP_continuous x.2).measurable.indicator measurableSet_Iic).add ih
theorem integral_tpow (c : ℝ) (n : ℕ) : ∫ t in (0 : ℝ)..c, t ^ (n + 1) = c ^ (n + 2) / ((n : ℝ) + 2) := by
  rw [integral_pow]
  rw [zero_pow (by omega), sub_zero]
  push_cast
  ring
theorem integral_piece2 (p q : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
        (p.getD i 0 : ℝ) * q.getD j 0 * (c ^ (i + j + 2) / ((i + j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * (evalP p t * evalP q t) = ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1) := by
    intro t
    rw [evalP_eq_sum, evalP_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]
theorem integral_piece1 (p : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * evalP p t =
      ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * (c ^ (j + 2) / ((j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * evalP p t = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * t ^ (j + 1) := by
    intro t
    rw [evalP_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD j 0 : ℝ) * t ^ (j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]
theorem setIntegral_Ici_indicator_Iic {h : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Set.Ici (0 : ℝ), Set.indicator (Set.Iic c) h t = ∫ t in (0 : ℝ)..c, h t := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hc]
theorem integrableOn_Ici_indicator_Iic {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Ici (0 : ℝ)) := by
  have h1 : IntegrableOn h (Set.Icc 0 c) := hh.integrableOn_Icc
  have h2 : IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Icc 0 c) := by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht.2)]
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ici fun t ht => ?_
  rw [Set.indicator_of_notMem]
  intro htc
  exact ht.2 ⟨ht.1, htc⟩
theorem integrableOn_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) : IntegrableOn (fun t => (l.map fun i => F i t).sum) s := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))
theorem setIntegral_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) :
    ∫ t in s, (l.map fun i => F i t).sum = (l.map fun i => ∫ t in s, F i t).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hl : ∀ j ∈ l, IntegrableOn (F j) s := fun j hj => h j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h i List.mem_cons_self) (integrableOn_list_sum l F s hl), ih hl]
theorem indicator_Iic_mul (a b : ℝ) (P Q : ℝ → ℝ) (t : ℝ) :
    Set.indicator (Set.Iic a) P t * Set.indicator (Set.Iic b) Q t =
      Set.indicator (Set.Iic (min a b)) (fun t => P t * Q t) t := by
  simp only [Set.indicator_apply, Set.mem_Iic, le_min_iff]
  split_ifs <;> simp_all
def pc2 (x y : ℕ × List ℤ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Iic ((min x.1 y.1 : ℕ) : ℝ)) (fun t => t * (evalP x.2 t * evalP y.2 t)) t
def pc1 (x : ℕ × List ℤ) (t : ℝ) : ℝ := Set.indicator (Set.Iic (x.1 : ℝ)) (fun t => t * evalP x.2 t) t
theorem t_pv_pv (f g : List (ℕ × List ℤ)) (t : ℝ) :
    t * (pv f t * pv g t) = (f.map fun x => (g.map fun y => pc2 x y t).sum).sum := by
  unfold pv
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [pc2, Nat.cast_min, ← indicator_Iic_mul]
  simp only [Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring
theorem t_pv (f : List (ℕ × List ℤ)) (t : ℝ) : t * pv f t = (f.map fun x => pc1 x t).sum := by
  unfold pv
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [pc1, Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring
theorem dot_eq (q m : List ℤ) :
    Mom.dot q m = ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD j 0 := by
  induction q generalizing m with
  | nil => rfl
  | cons a q ih =>
    cases m with
    | nil =>
      show (0 : ℤ) = _
      simp
    | cons b m =>
      show a * b + Mom.dot q m = _
      rw [ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
theorem tl_getD (m : List ℤ) (n : ℕ) : (Mom.tl m).getD n 0 = m.getD (n + 1) 0 := by
  cases m <;> rfl
theorem ipq_eq (p q m : List ℤ) :
    Mom.ipq p q m = ∑ i ∈ Finset.range p.length, p.getD i 0 *
      ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD (i + j) 0 := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    show a * Mom.dot q m + Mom.ipq p q (Mom.tl m) = _
    rw [ih, dot_eq, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, tl_getD, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    omega
def mrowGo (c : ℕ) (ws : List ℕ) : ℕ → List ℤ :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun w _ ih pw => Int.ofNat (Nat.mul pw w) :: ih (Nat.mul pw c)) ws
theorem mrow_eq (wts : List ℕ) (c : ℕ) : Mom.mrow wts c = mrowGo c wts (c * c) := rfl
theorem mrowGo_getD (c : ℕ) (ws : List ℕ) (pw n : ℕ) :
    (mrowGo c ws pw).getD n 0 = if n < ws.length then ((pw * c ^ n * ws.getD n 0 : ℕ) : ℤ) else 0 := by
  induction ws generalizing pw n with
  | nil => simp [mrowGo]
  | cons w ws ih =>
    show (Int.ofNat (Nat.mul pw w) :: mrowGo c ws (Nat.mul pw c)).getD n 0 = _
    cases n with
    | zero => simp [Nat.mul_eq]
    | succ n =>
      rw [List.getD_cons_succ, ih, List.length_cons]
      simp only [Nat.mul_eq, Nat.add_lt_add_iff_right, List.getD_cons_succ]
      split_ifs
      · congr 1; ring
      · rfl
theorem mrow_getD (wts : List ℕ) (c n : ℕ) :
    (Mom.mrow wts c).getD n 0 = if n < wts.length then ((c ^ (n + 2) * wts.getD n 0 : ℕ) : ℤ) else 0 := by
  rw [mrow_eq, mrowGo_getD]
  split_ifs
  · congr 2; ring
  · rfl
theorem cond_ble_min (a b : ℕ) : cond (Nat.ble a b) a b = min a b := by
  by_cases hab : a ≤ b
  · have : Nat.ble a b = true := by rw [Nat.ble_eq]; exact hab
    rw [this, cond_true, min_eq_left hab]
  · have : Nat.ble a b = false := by
      cases h : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at h; exact absurd h hab
    rw [this, cond_false, min_eq_right (by omega)]
def onePRow (wts : List ℕ) (x : ℕ × List ℤ) (g : List (ℕ × List ℤ)) : ℤ :=
  List.rec (motive := fun _ => Int) 0
    (fun y _ ih2 => Int.add (Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1))) ih2) g
theorem oneP_eq (wts : List ℕ) (f g : List (ℕ × List ℤ)) :
    Mom.oneP wts f g = (f.map fun x => (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum).sum := by
  have hrow : ∀ x : ℕ × List ℤ, onePRow wts x g =
      (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum := by
    intro x
    induction g with
    | nil => rfl
    | cons y g ih =>
      show Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1)) + onePRow wts x g = _
      rw [ih, cond_ble_min]
      simp
  induction f with
  | nil => rfl
  | cons x f ih =>
    show onePRow wts x g + Mom.oneP wts f g = _
    rw [ih, hrow]
    simp
theorem meanP_eq (wts : List ℕ) (f : List (ℕ × List ℤ)) :
    Mom.meanP wts f = (f.map fun x => Mom.dot x.2 (Mom.mrow wts x.1)).sum := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    show Mom.dot x.2 (Mom.mrow wts x.1) + Mom.meanP wts f = _
    rw [ih]
    simp
section
variable (wts : List ℕ) (LC : ℝ) (hw : ∀ n, n < wts.length → (wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = LC)
include hw
theorem ipq_sound (p q : List ℤ) (c : ℕ) (hl : p.length + q.length ≤ wts.length + 1) :
    LC * ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) = (Mom.ipq p q (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece2, ipq_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hij : i + j < wts.length := by omega
  rw [mrow_getD, if_pos hij]
  push_cast
  have h2 := hw (i + j) hij
  have hpos : ((i + j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  push_cast
  field_simp
theorem dot_sound (p : List ℤ) (c : ℕ) (hl : p.length ≤ wts.length) :
    LC * ∫ t in (0 : ℝ)..c, t * evalP p t = (Mom.dot p (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece1, dot_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : j < wts.length := by omega
  rw [mrow_getD, if_pos hj']
  push_cast
  have h2 := hw j hj'
  have hpos : ((j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  field_simp
theorem oneP_sound (f g : List (ℕ × List ℤ))
    (hl : ∀ x ∈ f, ∀ y ∈ g, x.2.length + y.2.length ≤ wts.length + 1) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * (pv f t * pv g t) = (Mom.oneP wts f g : ℝ) := by
  have hint : ∀ x y : ℕ × List ℤ, IntegrableOn (pc2 x y) (Set.Ici 0) := fun x y =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul ((evalP_continuous _).mul (evalP_continuous _))) _
  simp only [t_pv_pv]
  rw [setIntegral_list_sum f (fun x t => (g.map fun y => pc2 x y t).sum) _
    (fun x _ => integrableOn_list_sum g _ _ (fun y _ => hint x y))]
  rw [oneP_eq, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply]
  rw [setIntegral_list_sum g (fun y t => pc2 x y t) _ (fun y _ => hint x y), Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply, pc2]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact ipq_sound wts LC hw _ _ _ (hl x hx y hy)
theorem meanP_sound (f : List (ℕ × List ℤ)) (hl : ∀ x ∈ f, x.2.length ≤ wts.length) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * pv f t = (Mom.meanP wts f : ℝ) := by
  have hint : ∀ x : ℕ × List ℤ, IntegrableOn (pc1 x) (Set.Ici 0) := fun x =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul (evalP_continuous _)) _
  simp only [t_pv]
  rw [setIntegral_list_sum f (fun x t => pc1 x t) _ (fun x _ => hint x), meanP_eq, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, pc1]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact dot_sound wts LC hw _ _ (hl x hx)
end
end Distinct67.MarkedPF.MJ
end
end Src_Distinct67_MarkedPF_MomJSInt
section Src_Distinct67_MarkedPF_MomJSTbl
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.MJ
set_option maxRecDepth 100000
theorem wts_len : Mom.wts.length = 51 := by decide +kernel
theorem wts_ok : ∀ n, n < 51 → Mom.wts.getD n 0 * (n + 2) = 3099044504245996706400 := by decide +kernel
theorem pfs_len : Mom.pfs.length = 24 := by decide +kernel
theorem pfs_deg : ∀ a, a < 24 → ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := by decide +kernel
theorem tblJ_ok : ∀ a, a < 24 → Mom.tblJ.getD a 0 = Mom.meanP Mom.wts (Mom.pfs.getD a []) := by decide +kernel
theorem tblI_ok : ∀ a, a < 24 → ∀ b, b < 24 →
    (Mom.tblI.getD a []).getD b 0 = Mom.oneP Mom.wts (Mom.pfs.getD a []) (Mom.pfs.getD b []) := by
  decide +kernel
end Distinct67.MarkedPF.MJ
end Src_Distinct67_MarkedPF_MomJSTbl
section Src_Distinct67_MarkedPF_MomWords
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.Raw
open B16 Distinct67.MarkedPF.MJ
def jk (σ : ℝ → ℝ) : Kern := Kern.single 1 (fun u => σ (u 0))
def jprod (σs : List (ℝ → ℝ)) : Kern := (σs.map jk).prod
namespace MJ
theorem jprod_nil : jprod [] = 1 := rfl
theorem jprod_cons (σ : ℝ → ℝ) (σs : List (ℝ → ℝ)) : jprod (σ :: σs) = jk σ * jprod σs := by
  simp [jprod]
theorem jk_f_one (σ : ℝ → ℝ) (u : Fin 1 → ℝ) : (jk σ).f 1 u = σ (u 0) := by
  simp [jk, Kern.single]
theorem jk_f_ne (σ : ℝ → ℝ) {r : ℕ} (hr : r ≠ 1) (u : Fin r → ℝ) : (jk σ).f r u = 0 := by
  simp [jk, Kern.single, hr]
theorem jk_mul_f_zero (σ : ℝ → ℝ) (K : Kern) (u : Fin 0 → ℝ) : (jk σ * K).f 0 u = 0 := by
  rw [Kern.mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_fin] at h1
  rw [jk_f_ne σ (by omega), zero_mul]
theorem jk_mul_f_succ (σ : ℝ → ℝ) (K : Kern) {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (jk σ * K).f (n + 1) u = ∑ a : Fin (n + 1), σ (u a) * K.f n (fun j => u (a.succAbove j)) := by
  rw [Kern.mul_f]
  have hterm : ∀ a : Fin (n + 1), (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) *
      K.f ({a}ᶜ : Finset (Fin (n + 1))).card (Kern.restrict u {a}ᶜ) =
      σ (u a) * K.f n (fun j => u (a.succAbove j)) := by
    intro a
    congr 1
    · have hc : ({a} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton a
      have e1 : (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) =
          (jk σ).f 1 (fun i => Kern.restrict u {a} (Fin.cast hc.symm i)) :=
        (jk σ).f_congr hc _ _ (fun i => rfl)
      rw [e1, jk_f_one]
      congr 1
      have hm := Finset.orderEmbOfFin_mem ({a} : Finset (Fin (n + 1))) rfl (Fin.cast hc.symm 0)
      rw [Finset.mem_singleton] at hm
      simp only [Kern.restrict]
      rw [hm]
    · refine K.f_restrict_eq u _ a.succAbove (Fin.strictMono_succAbove a) (fun x => ?_) ?_
      · simp only [Finset.mem_compl, Finset.mem_singleton]
        exact Fin.succAbove_ne a x
      · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
  symm
  calc ∑ a : Fin (n + 1), σ (u a) * K.f n (fun j => u (a.succAbove j))
      = ∑ a : Fin (n + 1), (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) *
          K.f ({a}ᶜ : Finset (Fin (n + 1))).card (Kern.restrict u {a}ᶜ) :=
        Finset.sum_congr rfl fun a _ => (hterm a).symm
    _ = ∑ S ∈ Finset.univ.map ⟨fun a : Fin (n + 1) => ({a} : Finset (Fin (n + 1))), Finset.singleton_injective⟩,
          (jk σ).f S.card (Kern.restrict u S) * K.f Sᶜ.card (Kern.restrict u Sᶜ) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ S : Finset (Fin (n + 1)), (jk σ).f S.card (Kern.restrict u S) * K.f Sᶜ.card (Kern.restrict u Sᶜ) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
        have h1 : S.card ≠ 1 := by
          intro h
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
          exact hS (Finset.mem_map_of_mem _ (Finset.mem_univ a))
        rw [jk_f_ne σ h1, zero_mul]
theorem sum_perm_succ {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ∏ i, M (π i) i =
      ∑ a : Fin (n + 1), M a 0 * ∑ π : Equiv.Perm (Fin n), ∏ i, M (a.succAbove (π i)) i.succ := by
  have e1 := Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π : Equiv.Perm (Fin (n+1)) => ∏ i, M (π i) i)
  rw [← e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  refine Fin.cases ?_ (fun a' => ?_) a
  · simp
  · rw [← Equiv.sum_comp (Equiv.mulLeft a'.cycleRange)
      (fun π : Equiv.Perm (Fin n) => M a'.succ 0 * ∏ i, M (a'.succ.succAbove (π i)) i.succ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.succAbove_cycleRange]
end MJ
theorem jprod_f_self (σs : List (ℝ → ℝ)) (u : Fin σs.length → ℝ) :
    (jprod σs).f σs.length u = ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) := by
  revert u
  induction σs with
  | nil =>
    intro u
    simp [MJ.jprod_nil, Kern.one_f, Finset.univ_eq_empty]
  | cons σ σs ih =>
    intro u
    rw [MJ.jprod_cons]
    change (jk σ * jprod σs).f (σs.length + 1) u =
      ∑ π : Equiv.Perm (Fin (σs.length + 1)), ∏ i : Fin (σs.length + 1), (σ :: σs).get i (u (π i))
    rw [MJ.jk_mul_f_succ, MJ.sum_perm_succ (fun a i => (σ :: σs).get i (u a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih]
    rfl
theorem jprod_f_ne (σs : List (ℝ → ℝ)) {r : ℕ} (hr : r ≠ σs.length) (u : Fin r → ℝ) : (jprod σs).f r u = 0 := by
  induction σs generalizing r with
  | nil =>
    rw [MJ.jprod_nil, Kern.one_f, if_neg (by simpa using hr)]
  | cons σ σs ih =>
    rw [MJ.jprod_cons]
    cases r with
    | zero => exact MJ.jk_mul_f_zero _ _ _
    | succ n =>
      rw [MJ.jk_mul_f_succ]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ih (by simp at hr; omega), mul_zero]
def jfun (i : ℕ) : ℝ → ℝ :=
  match letterOf i with
  | Letter.J σ _ => σ
  | Letter.A _ _ _ => fun _ => 0
namespace MJ
theorem L16_J (k : Fin 28) (h : (k : ℕ) < 4 ∨ 8 ≤ (k : ℕ)) : ∃ σ len, L16 k = Letter.J σ len := by
  fin_cases k <;> simp at h <;> exact ⟨_, _, rfl⟩
theorem letterOf_J {i : ℕ} (h : i % 28 < 4 ∨ 8 ≤ i % 28) : ∃ σ len, letterOf i = Letter.J σ len :=
  L16_J ⟨i % 28, Nat.mod_lt _ (by norm_num)⟩ h
end MJ
theorem letterOf_kern_J {i : ℕ} (h : i % 28 < 4 ∨ 8 ≤ i % 28) : (letterOf i).kern = jk (jfun i) := by
  obtain ⟨σ, len, he⟩ := MJ.letterOf_J h
  unfold jfun
  rw [he]
  rfl
theorem wkern_J {w : List ℕ} (h : isJ w = true) : wkern w = jprod (w.map jfun) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold isJ at h
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [wkern_cons, letterOf_kern_J (of_decide_eq_true h.1), ih h.2, List.map_cons, MJ.jprod_cons]
def ldeg (i : ℕ) : ℕ :=
  match letterOf i with
  | Letter.J _ _ => 1
  | Letter.A d _ _ => d
def wdeg (w : List ℕ) : ℕ := (w.map ldeg).sum
def Conc (K : Kern) (d : ℕ) : Prop := ∀ r, r ≠ d → ∀ u : Fin r → ℝ, K.f r u = 0
namespace MJ
theorem conc_single (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Conc (Kern.single d F) d := fun r hr u => by
  simp [Kern.single, hr]
theorem conc_one : Conc 1 0 := fun r hr u => by rw [Kern.one_f, if_neg hr]
theorem conc_mul {K L : Kern} {a b : ℕ} (hK : Conc K a) (hL : Conc L b) : Conc (K * L) (a + b) := by
  intro r hr u
  rw [Kern.mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card = a
  · have h1 := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    have : Sᶜ.card ≠ b := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [hL _ this, mul_zero]
  · rw [hK _ hS, zero_mul]
theorem letterOf_kern_conc (i : ℕ) : Conc (letterOf i).kern (ldeg i) := by
  unfold ldeg
  cases letterOf i with
  | J σ len =>
    show Conc (Kern.single 1 fun u => σ (u 0)) 1
    exact conc_single 1 _
  | A d K len =>
    show Conc (Kern.single d K) d
    exact conc_single d K
theorem conc_jprod (σs : List (ℝ → ℝ)) : Conc (jprod σs) σs.length := fun _ hr u => jprod_f_ne σs hr u
end MJ
theorem wkern_conc (w : List ℕ) : Conc (wkern w) (wdeg w) := by
  induction w with
  | nil =>
    rw [wkern_nil]
    exact MJ.conc_one
  | cons i w ih =>
    rw [wkern_cons]
    have : wdeg (i :: w) = ldeg i + wdeg w := by simp [wdeg]
    rw [this]
    exact MJ.conc_mul (MJ.letterOf_kern_conc i) ih
theorem pairing_conc_far {A C : Kern} {a c : ℕ} (hA : Conc A a) (hC : Conc C c) (h : a + 2 ≤ c ∨ c + 2 ≤ a) :
    pairing A C = 0 := by
  have hz : ∀ r, pairTerm A C r = 0 := by
    intro r
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      by_cases hr : r = a
      · rw [hC r (by omega) u]; ring
      · rw [hA r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      have e1 : A.f (r + 1) w * C.f r (Fin.init w) = 0 := by
        by_cases hr : r + 1 = a
        · rw [hC r (by omega)]; ring
        · rw [hA _ hr]; ring
      have e2 : A.f r (Fin.init w) * C.f (r + 1) w = 0 := by
        by_cases hr : r = a
        · rw [hC (r + 1) (by omega)]; ring
        · rw [hA r hr]; ring
      rw [e1, e2]; ring
    simp [pairTerm, h1, h2]
  simp [pairing, hz]
theorem pairing_conc_eq {A C : Kern} {a : ℕ} (hA : Conc A a) (hC : Conc C a) :
    pairing A C = (a.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin a → ℝ), (∏ i, u i) * (A.f a u * C.f a u) := by
  unfold pairing
  rw [tsum_eq_single a]
  · have h2 : ∀ w, pairT2 A C a w = 0 := fun w => by
      unfold pairT2
      rw [hA (a + 1) (by omega), hC (a + 1) (by omega)]; ring
    simp only [pairTerm, h2, integral_zero, sub_zero]
    rfl
  · intro r hr
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      rw [hA r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      have e1 : A.f (r + 1) w * C.f r (Fin.init w) = 0 := by
        by_cases hr' : r + 1 = a
        · rw [hC r hr]; ring
        · rw [hA _ hr']; ring
      rw [e1, hA r hr]; ring
    simp [pairTerm, h1, h2]
theorem pairing_conc_succ {A C : Kern} {a : ℕ} (hA : Conc A (a + 1)) (hC : Conc C a) :
    pairing A C = -((a.factorial : ℝ)⁻¹ *
      ∫ w in Set.Ici (0 : Fin (a + 1) → ℝ), (∏ i, w i) * (A.f (a + 1) w * C.f a (Fin.init w))) := by
  unfold pairing
  rw [tsum_eq_single a]
  · have h1 : ∀ u, pairT1 A C a u = 0 := fun u => by
      unfold pairT1
      rw [hA a (by omega) u]; ring
    have h2 : ∀ w, pairT2 A C a w = (∏ i, w i) * (A.f (a + 1) w * C.f a (Fin.init w)) := fun w => by
      unfold pairT2
      rw [hC (a + 1) (by omega)]; ring
    simp only [pairTerm, h1, h2, integral_zero, zero_sub, mul_neg]
  · intro r hr
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      rw [hC r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      rw [hC r hr]
      by_cases hr' : r = a + 1
      · rw [hC (r + 1) (by omega)]; ring
      · rw [hA r hr']; ring
    simp [pairTerm, h1, h2]
theorem Delta_conc {K : Kern} {d : ℕ} (hK : Conc K d) (P : Polynomial ℝ) (θ : ℝ) :
    Delta P θ 1 K = (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K.f d u * Dd P θ d u := by
  have hdil : ∀ r (u : Fin r → ℝ), (K.dilate 1).f r u = K.f r u := fun r u => by
    simp [Kern.dilate]
  unfold Delta
  rw [tsum_eq_single d]
  · simp only [hdil]
  · intro r hr
    simp [hdil, hK r hr]
theorem setIntegral_Ici_comp_perm {r : ℕ} (F : (Fin r → ℝ) → ℝ) (π : Equiv.Perm (Fin r)) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), F (fun i => u (π i)) = ∫ u in Set.Ici (0 : Fin r → ℝ), F u := by
  set e := (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π).symm with he_def
  have he : ∀ u : Fin r → ℝ, e u = fun i => u (π i) := fun u => rfl
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) π).symm
  have hpre : e ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ici, he, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  have := hmp.setIntegral_preimage_emb e.measurableEmbedding F (Set.Ici 0)
  rw [hpre] at this
  simpa only [he] using this
theorem setIntegral_Ici_prod {r : ℕ} (g : Fin r → ℝ → ℝ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), ∏ i, g i (u i) = ∏ i, ∫ x in Set.Ici (0 : ℝ), g i x := by
  rw [← Set.pi_univ_Ici, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i => g i)
theorem setIntegral_Ici_init_last {r : ℕ} (F : (Fin r → ℝ) → ℝ) (g : ℝ → ℝ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), F (Fin.init w) * g (w (Fin.last r)) =
      (∫ u in Set.Ici (0 : Fin r → ℝ), F u) * ∫ x in Set.Ici (0 : ℝ), g x := by
  rw [← Set.pi_univ_Ici, ← Set.pi_univ_Ici, MeasureTheory.volume_pi, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply]
  set ν := (volume : Measure ℝ).restrict (Set.Ici 0)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => ν) (Fin.last r)
  have h1 : ∫ w, F (Fin.init w) * g (w (Fin.last r)) ∂(Measure.pi fun _ : Fin (r + 1) => ν) =
      ∫ z, g z.1 * F z.2 ∂(ν.prod (Measure.pi fun _ : Fin r => ν)) := by
    rw [← hmp.integral_comp']
    congr 1
    funext w
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_last]
    ring
  rw [h1, integral_prod_mul]
  ring
def I1 (i j : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * (jfun i x * jfun j x)
def M1 (i : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * jfun i x
def pfIdx (i : ℕ) : ℕ := if i < 4 then i else i - 4
def pfScale (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then 1 / 20 else if i = 2 then 1 / 300 else if i = 3 then 1 / 8000
  else if i = 27 then 1 / 45622886400000000000000000000000000000000000 else 1
def LCq : ℚ := 3099044504245996706400
namespace MJ
def hatPieces (m : ℕ) : List (ℕ × List ℤ) :=
  [(m - 1, [(m : ℤ) - 1, -1]), (m, [-2 * (m : ℤ), 2]), (m + 1, [(m : ℤ) + 1, -1])]
theorem pv_hatPieces {m : ℕ} (hm : 2 ≤ m) (t : ℝ) : pv (hatPieces m) t = max 0 (1 - |t - m|) := by
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [pv, hatPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalP_cons, evalP_nil,
    Set.indicator_apply, Set.mem_Iic, hc]
  push_cast
  rcases le_or_gt t ((m : ℝ) - 1) with h1 | h1
  · rw [if_pos h1, if_pos (by linarith), if_pos (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_or_gt t (m : ℝ) with h2 | h2
    · rw [if_neg (not_le.mpr h1), if_pos h2, if_pos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_or_gt t ((m : ℝ) + 1) with h3 | h3
      · rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_pos h3, abs_of_pos (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_neg (not_le.mpr h3), abs_of_pos (by linarith),
          max_eq_left (by linarith)]
        ring
theorem pv_hat1 {t : ℝ} (ht : 0 ≤ t) : pv [(1, [-2, 2]), (2, [2, -1])] t = max 0 (1 - |t - 1|) := by
  simp only [pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalP_cons, evalP_nil,
    Set.indicator_apply, Set.mem_Iic]
  push_cast
  rcases le_or_gt t 1 with h2 | h2
  · rw [if_pos h2, if_pos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_or_gt t 2 with h3 | h3
    · rw [if_neg (not_le.mpr h2), if_pos h3, abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [if_neg (not_le.mpr h2), if_neg (not_le.mpr h3), abs_of_pos (by linarith), max_eq_left (by linarith)]
      ring
def kL : List ℤ := [45965123703272439808000000000000000000000000, -1728225887626248192000000000000000000000000, 37639055696294707200000000000000000000000, -129934660843205836800000000000000000000000, 89071967095526338560000000000000000000000, -35471862079235290275840000000000000000000, 8777867802064657121280000000000000000000, -1414632892125681626112000000000000000000, 152456666322658553856000000000000000000, -11078874055625868128000000000000000000, 537075106008898609152000000000000000, -16760707620517900166400000000000000, 313247700380160000000000000000000, -3060147393893217600000000000000, 0, 1160088944549130960000000000, 0, -2661068605690199250000000, 0, 4901895453505050000000, 0, -6165350640155850000, 0, 4658890730130000, 0, -1590710978493]
theorem kL_eval (x : ℝ) :
    (1 / 45622886400000000000000000000000000000000000 : ℝ) * evalP kL (20 * x) =
      ∑ n ∈ Finset.range 26, kcoef n * x ^ n := by
  simp only [kL, evalP_cons, evalP_nil, Finset.sum_range_succ, Finset.sum_range_zero, kcoef]
  push_cast
  ring
theorem jfun_half_case {i : ℕ} (σ : ℝ → ℝ) (p : List ℤ) (hj : jfun i = onHalf σ)
    (hp : Mom.pfs.getD (pfIdx i) [] = [(10, p)]) (hσ : ∀ x, σ x = (pfScale i : ℝ) * evalP p (20 * x))
    {x : ℝ} (hx : 0 < x) : jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [hj, hp]
  simp only [onHalf, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Set.indicator_apply, Set.mem_Iic]
  by_cases h : x ≤ 1 / 2
  · rw [if_pos ⟨hx, h⟩, if_pos (by push_cast; linarith), hσ]
  · rw [if_neg (fun h' => h h'.2), if_neg (by push_cast; intro h'; exact h (by linarith)), mul_zero]
theorem hat_pos {m : ℕ} (hm : m ≠ 0) (x : ℝ) : hat 20 m x = max 0 (1 - |20 * x - m|) := by
  simp [hat, hm]
theorem jfun_hat_case {i m : ℕ} (hj : jfun i = hat 20 m) (hp : Mom.pfs.getD (pfIdx i) [] = hatPieces m)
    (hs : pfScale i = 1) (hm : 2 ≤ m) (x : ℝ) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [hj, hp, hs, pv_hatPieces hm, hat_pos (by omega)]
  simp
theorem jfun_q : jfun 27 = fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0 := rfl
theorem jfun_pv {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) {x : ℝ} (hx : 0 < x) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  obtain ⟨h1, h2⟩ := hi
  have hx' : 0 ≤ 20 * x := by linarith
  interval_cases i
  · exact jfun_half_case (fun _ => 1) [1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u) [0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) [300, 10, -1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u ^ 3) [0, 0, 0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  all_goals try omega
  ·
    have hj : jfun 8 = hat 20 0 := rfl
    have hp : Mom.pfs.getD (pfIdx 8) [] = [(1, [1, -1])] := by rfl
    rw [hj, hp]
    simp only [hat, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalP_cons, evalP_nil,
      Set.indicator_apply, Set.mem_Iic, if_true]
    norm_num [pfScale]
    by_cases h : x ≤ 1 / 20
    · rw [if_pos ⟨hx, h⟩, if_pos (by linarith)]
      ring
    · rw [if_neg (fun h' => h h'.2), if_neg (by intro h'; exact h (by linarith))]
  ·
    have hj : jfun 9 = hat 20 1 := rfl
    have hp : Mom.pfs.getD (pfIdx 9) [] = [(1, [-2, 2]), (2, [2, -1])] := by rfl
    rw [hj, hp, pv_hat1 hx', hat_pos (by norm_num)]
    norm_num [pfScale]
  all_goals first
    | exact jfun_hat_case rfl (by rfl) (by norm_num [pfScale]) (by decide) x
    | exact jfun_hat_case rfl (by rfl) (by norm_num [pfScale]) (by omega) x
    | skip
  have hp : Mom.pfs.getD (pfIdx 27) [] = [(20, kL)] := by rfl
  rw [jfun_q, hp]
  simp only [if_pos hx, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply,
    Set.mem_Iic]
  by_cases h : x ≤ 1
  · rw [phi00_eq hx.le h, if_pos (by push_cast; linarith), ← kL_eval]
    norm_num [pfScale]
  · rw [phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos hx]; exact not_le.mp h),
      if_neg (by push_cast; intro h'; exact h (by linarith))]
    simp
theorem setIntegral_Ici_mul16 (G : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), x * G (20 * x) = (1 / 400) * ∫ t in Set.Ici (0 : ℝ), t * G t := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have e : ∀ x : ℝ, x * G (20 * x) = (1 / 20) * ((20 * x) * G (20 * x)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => t * G t) 0 (by norm_num : (0 : ℝ) < 20)]
  simp only [mul_zero, smul_eq_mul]
  ring
theorem pfIdx_lt {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) : pfIdx i < 24 := by
  unfold pfIdx; split_ifs <;> omega
theorem wts_hw : ∀ n, n < Mom.wts.length → (Mom.wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = 3099044504245996706400 := by
  intro n hn
  rw [wts_len] at hn
  have h := wts_ok n hn
  exact_mod_cast h
theorem pfs_len_ok (a : ℕ) (ha : a < 24) : ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := pfs_deg a ha
theorem jfun_mul_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 28) :
    ∫ x in Set.Ici (0 : ℝ), x * (jfun i x * jfun j x) =
      (pfScale i : ℝ) * pfScale j * ∫ x in Set.Ici (0 : ℝ), x * (pv (Mom.pfs.getD (pfIdx i) []) (20 * x) *
        pv (Mom.pfs.getD (pfIdx j) []) (20 * x)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0, jfun_pv hj h0]; ring
theorem jfun_eq1 {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) :
    ∫ x in Set.Ici (0 : ℝ), x * jfun i x =
      (pfScale i : ℝ) * ∫ x in Set.Ici (0 : ℝ), x * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0]; ring
end MJ
theorem I1_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 28) :
    I1 i j = ((pfScale i * pfScale j * ((Mom.tblI.getD (pfIdx i) []).getD (pfIdx j) 0 : ℤ) / (400 * LCq) : ℚ) : ℝ) := by
  have hs := MJ.oneP_sound Mom.wts 3099044504245996706400 MJ.wts_hw (Mom.pfs.getD (pfIdx i) [])
    (Mom.pfs.getD (pfIdx j) []) (fun x hx y hy => by
      rw [MJ.wts_len]
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hi) x hx
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hj) y hy
      omega)
  rw [← MJ.tblI_ok _ (MJ.pfIdx_lt hi) _ (MJ.pfIdx_lt hj)] at hs
  unfold I1
  rw [MJ.jfun_mul_eq hi hj, MJ.setIntegral_Ici_mul16 (fun t => MJ.pv (Mom.pfs.getD (pfIdx i) []) t *
    MJ.pv (Mom.pfs.getD (pfIdx j) []) t)]
  have hI : ∫ t in Set.Ici (0 : ℝ), t * (MJ.pv (Mom.pfs.getD (pfIdx i) []) t * MJ.pv (Mom.pfs.getD (pfIdx j) []) t) =
      (((Mom.tblI.getD (pfIdx i) []).getD (pfIdx j) 0 : ℤ) : ℝ) / 3099044504245996706400 := by
    rw [← hs]; field_simp
  rw [hI, LCq]
  push_cast
  ring
theorem M1_eq {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) :
    M1 i = ((pfScale i * (Mom.tblJ.getD (pfIdx i) 0 : ℤ) / (400 * LCq) : ℚ) : ℝ) := by
  have hs := MJ.meanP_sound Mom.wts 3099044504245996706400 MJ.wts_hw (Mom.pfs.getD (pfIdx i) [])
    (fun x hx => by
      rw [MJ.wts_len]
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hi) x hx
      omega)
  rw [← MJ.tblJ_ok _ (MJ.pfIdx_lt hi)] at hs
  unfold M1
  rw [MJ.jfun_eq1 hi, MJ.setIntegral_Ici_mul16 (fun t => MJ.pv (Mom.pfs.getD (pfIdx i) []) t)]
  have hI : ∫ t in Set.Ici (0 : ℝ), t * MJ.pv (Mom.pfs.getD (pfIdx i) []) t =
      ((Mom.tblJ.getD (pfIdx i) 0 : ℤ) : ℝ) / 3099044504245996706400 := by
    rw [← hs]; field_simp
  rw [hI, LCq]
  push_cast
  ring
end Distinct67.MarkedPF.Raw
end
end Src_Distinct67_MarkedPF_MomWords
section Src_Distinct67_MarkedPF_MomDirichlet
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
theorem beta_nat (m k : ℕ) (z : ℝ) :
    ∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ k =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial * z ^ (m + k + 1) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ k ih =>
    have hd1 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x => (z - x) ^ (k + 1))
        (-((k + 1 : ℝ) * (z - x) ^ k)) x := by
      intro x _
      have := (hasDerivAt_pow (k + 1) (z - x)).comp x ((hasDerivAt_id x).const_sub z)
      refine this.congr_deriv ?_
      simp
    have hd2 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x : ℝ => x ^ (m + 1) / (m + 1)) (x ^ m) x := by
      intro x _
      have := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
      refine this.congr_deriv ?_
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [add_tsub_cancel_right]
      push_cast
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, zero_sub] at h
    have e1 : (∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ (k + 1)) = ∫ x in (0:ℝ)..z, (z - x) ^ (k + 1) * x ^ m := by
      congr 1; funext x; ring
    have e2 : (∫ x in (0:ℝ)..z, -((k + 1 : ℝ) * (z - x) ^ k) * (x ^ (m + 1) / (m + 1))) =
        -((k + 1 : ℝ) / (m + 1)) * ∫ x in (0:ℝ)..z, x ^ (m + 1) * (z - x) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [e1, h, e2, ih (m + 1)]
    rw [show m + 1 + k + 1 = m + (k + 1) + 1 by ring]
    rw [Nat.factorial_succ m, Nat.factorial_succ k]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
theorem conv_pow (m k : ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (C R : ℝ) (hC : ∀ y, |φ y| ≤ C)
    (hR : ∀ y, R < y → φ y = 0) :
    ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
        ∫ z in Set.Ici (0:ℝ), z ^ (m + k + 1) * φ z := by
  set G : ℝ → ℝ → ℝ := fun x z => if 0 ≤ x ∧ x ≤ z then x ^ m * ((z - x) ^ k * φ z) else 0 with hG
  have hin : ∀ x, ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      ∫ z, if x ≤ z then (z - x) ^ k * φ z else 0 := by
    intro x
    rw [← integral_indicator measurableSet_Ici, ← integral_sub_right_eq_self _ x]
    congr 1; funext z
    by_cases hz : x ≤ z
    · rw [Set.indicator_of_mem (show z - x ∈ Set.Ici 0 from sub_nonneg.mpr hz), if_pos hz]
      simp
    · rw [Set.indicator_of_notMem (show z - x ∉ Set.Ici 0 from fun h => hz (sub_nonneg.mp h)), if_neg hz]
  have h1 : ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) = ∫ x, ∫ z, G x z := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1; funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), hin x, ← integral_const_mul]
      congr 1; funext z
      by_cases hz : x ≤ z
      · simp [G, hx, hz]
      · simp [G, hz]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
      simp [G, hx]
  have hR0 : ∀ x z, G x z ≠ 0 → 0 ≤ x ∧ x ≤ max R 0 ∧ 0 ≤ z ∧ z ≤ max R 0 := by
    intro x z h
    simp only [G] at h
    split_ifs at h with hxz
    · have hφz : φ z ≠ 0 := fun h0 => h (by rw [h0]; ring)
      have hz : z ≤ R := by
        by_contra hc
        exact hφz (hR z (not_le.mp hc))
      exact ⟨hxz.1, le_max_of_le_left (hxz.2.trans hz), hxz.1.trans hxz.2, le_max_of_le_left hz⟩
    · exact absurd rfl h
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    set R' := max R 0
    set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (R', R')
    have hgi : Integrable (B.indicator fun _ => R' ^ m * (R' ^ k * C)) (volume.prod volume) :=
      (integrableOn_const (C := R' ^ m * (R' ^ k * C)) (isCompact_Icc.measure_lt_top).ne).integrable_indicator
        measurableSet_Icc
    have hmeas : Measurable (Function.uncurry G) := by
      have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
        (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
      refine Measurable.ite hs ?_ measurable_const
      exact (measurable_fst.pow_const m).mul (((measurable_snd.sub measurable_fst).pow_const k).mul
        (hφ.comp measurable_snd))
    refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    by_cases h0 : Function.uncurry G p = 0
    · rw [h0, norm_zero]
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp]
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
        have hR' : 0 ≤ R' := le_max_right _ _
        positivity
      · rw [Set.indicator_of_notMem hp]
    · obtain ⟨hx0, hxR, hz0, hzR⟩ := hR0 p.1 p.2 h0
      have hp : p ∈ B := ⟨⟨hx0, hz0⟩, ⟨hxR, hzR⟩⟩
      rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
      simp only [Function.uncurry, G] at h0 ⊢
      split_ifs at h0 ⊢ with hxz
      · rw [abs_mul, abs_mul]
        have hxz' : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hxz.2
        have hzx : p.2 - p.1 ≤ R' := by linarith
        refine mul_le_mul ?_ (mul_le_mul ?_ (hC _) (abs_nonneg _) ?_) (by positivity) ?_
        · rw [abs_pow, abs_of_nonneg hx0]; exact pow_le_pow_left₀ hx0 hxR m
        · rw [abs_pow, abs_of_nonneg hxz']; exact pow_le_pow_left₀ hxz' hzx k
        · exact pow_nonneg (le_max_right _ _) k
        · exact pow_nonneg (le_max_right _ _) m
      · exact absurd rfl h0
  have h2 : ∀ z, ∫ x, G x z = if 0 ≤ z then (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
      (z ^ (m + k + 1) * φ z) else 0 := by
    intro z
    have e : (fun x => G x z) = (Set.Icc 0 z).indicator (fun x => x ^ m * (z - x) ^ k * φ z) := by
      funext x
      simp only [G, Set.indicator, Set.mem_Icc]
      split_ifs <;> ring
    rw [e, integral_indicator measurableSet_Icc]
    split_ifs with hz
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz, intervalIntegral.integral_mul_const,
        beta_nat]
      ring
    · rw [Set.Icc_eq_empty (by simpa using hz), Measure.restrict_empty, integral_zero_measure]
  rw [h1, integral_integral_swap hint, ← integral_indicator measurableSet_Ici, ← integral_const_mul]
  congr 1; funext z
  rw [h2 z]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, Set.indicator_of_mem (show z ∈ Set.Ici 0 from hz)]
  · rw [if_neg hz, Set.indicator_of_notMem (show z ∉ Set.Ici 0 from hz), mul_zero]
end Distinct67.MarkedPF.MA
namespace Distinct67.MarkedPF.Raw
theorem dirichlet_sum (d : ℕ) (n : Fin (d + 1) → ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∃ C, ∀ y, |φ y| ≤ C)
    (hs : ∃ R, ∀ y, R < y → φ y = 0) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (∏ i, v i ^ n i) * φ (∑ i, v i) =
      (∏ i, ((n i).factorial : ℝ)) / (((∑ i, n i) + d).factorial : ℝ) *
        ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ i, n i) + d) * φ y := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR⟩ := hs
  induction d generalizing φ C R with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, mul_one, add_zero]
    rw [div_self (by positivity), one_mul]
    have hp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : Set.Ici (0 : Fin 1 → ℝ) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ici 0 := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, MeasurableEquiv.funUnique_apply, Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact h _
      · intro h i; rw [Subsingleton.elim i default]; exact h
    rw [hpre]
    exact hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun y => y ^ n 0 * φ y) _
  | succ d ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0 with he
    have hp : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 2) => (volume : Measure ℝ)) 0
    set F : (Fin (d + 2) → ℝ) → ℝ := fun v => (∏ i, v i ^ n i) * φ (∑ i, v i) with hF
    have hFe : ∀ p : ℝ × (Fin (d + 1) → ℝ), F (e.symm p) =
        p.1 ^ n 0 * ((∏ j, p.2 j ^ n j.succ) * φ (p.1 + ∑ j, p.2 j)) := by
      intro p
      simp only [F, he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      simp [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]
    have hpre : Set.Ici (0 : Fin (d + 2) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, he, MeasurableEquiv.piFinSuccAbove_apply,
        Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact ⟨h 0, fun j => h _⟩
      · intro h i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h.1
        · exact h.2 j
    have hint : IntegrableOn F (Set.Ici 0) := by
      set R' := max R 0
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hG : IntegrableOn ((Set.Ici (0 : Fin (d + 2) → ℝ)).indicator F) (Set.Ici 0) := by
        refine integrableOn_Ici_of_bdd (C := R' ^ (∑ i, n i) * C) (R := R') ?_ (fun v hv => ?_) (fun v hv => ?_)
        · refine (Measurable.indicator ?_ measurableSet_Ici).aestronglyMeasurable
          exact (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul
            (hφ.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
        · by_cases hv0 : v ∈ Set.Ici 0
          · rw [Set.indicator_of_mem hv0]
            simp only [F, abs_mul, Finset.abs_prod, abs_pow]
            refine mul_le_mul ?_ (hC _) (abs_nonneg _) (by positivity)
            rw [← Finset.prod_pow_eq_pow_sum]
            exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ =>
              pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (hv i).1]; exact (hv i).2) _
          · rw [Set.indicator_of_notMem hv0, abs_zero]; positivity
        · have hv0 : v ∈ Set.Ici 0 := by
            by_contra h; exact hv (Set.indicator_of_notMem h _)
          rw [Set.indicator_of_mem hv0] at hv
          have hφv : φ (∑ i, v i) ≠ 0 := fun h0 => hv (by simp only [F, h0, mul_zero])
          have hsum : ∑ i, v i ≤ R := by
            by_contra hc; exact hφv (hR _ (not_le.mp hc))
          intro i
          refine ⟨hv0 i, le_max_of_le_left (le_trans ?_ hsum)⟩
          exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
      exact (integrableOn_congr_fun (fun v hv => Set.indicator_of_mem hv F) measurableSet_Ici).mp hG
    have hint' : IntegrableOn (fun p => F (e.symm p)) (Set.Ici 0 ×ˢ Set.Ici 0) (volume.prod volume) := by
      rw [← hp.integrableOn_comp_preimage e.measurableEmbedding, ← hpre]
      convert hint using 1
      funext v; simp
    have step1 : ∫ v in Set.Ici (0 : Fin (d + 2) → ℝ), F v =
        ∫ x in Set.Ici (0:ℝ), ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) := by
      rw [← setIntegral_prod _ hint', ← hp.setIntegral_preimage_emb e.measurableEmbedding, ← hpre]
      simp
    have step2 : ∀ x, ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) =
        x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := by
      intro x
      simp only [hFe]
      rw [integral_const_mul]
      congr 1
      exact ih (fun j => n j.succ) (fun y => φ (x + y)) (hφ.comp (measurable_const_add x)) C (fun y => hC _)
        (R - x) (fun y hy => hR _ (by linarith))
    rw [step1]
    simp only [step2]
    have step3 : ∀ x, x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) =
        (∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          (x ^ n 0 * ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := fun x => by ring
    simp only [step3]
    rw [integral_const_mul, MA.conv_pow _ _ φ hφ C R hC hR]
    have hP : ∏ i, ((n i).factorial : ℝ) = (n 0).factorial * ∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ) :=
      Fin.prod_univ_succ _
    have hS : ∑ i, n i = n 0 + ∑ j : Fin (d + 1), n j.succ := Fin.sum_univ_succ _
    rw [hP, hS]
    rw [show n 0 + ((∑ j : Fin (d + 1), n j.succ) + d) + 1 = n 0 + ∑ j : Fin (d + 1), n j.succ + (d + 1) by ring]
    have h1 : (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) ≠ 0 := by positivity
    field_simp
end Distinct67.MarkedPF.Raw
end
end Src_Distinct67_MarkedPF_MomDirichlet
section Src_Distinct67_MarkedPF_MomJSPerm
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MJ
def permL (I : ℕ → ℕ → ℝ) : List ℕ → List ℕ → ℝ
  | [], C => if C = [] then 1 else 0
  | a :: A, C => ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j)
theorem permL_nil (I : ℕ → ℕ → ℝ) (C : List ℕ) : permL I [] C = if C = [] then 1 else 0 := by
  simp [permL]
theorem permL_cons (I : ℕ → ℕ → ℝ) (a : ℕ) (A C : List ℕ) :
    permL I (a :: A) C = ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j) := by
  simp [permL]
theorem permL_len_ne (I : ℕ → ℕ → ℝ) : ∀ (A C : List ℕ), A.length ≠ C.length → permL I A C = 0
  | [], C, h => by
    rw [permL_nil, if_neg]
    intro hC
    subst hC
    exact h rfl
  | a :: A, C, h => by
    rw [permL_cons]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [permL_len_ne I A (C.eraseIdx j) (by
      rw [List.length_eraseIdx_of_lt hj']
      simp only [List.length_cons] at h
      omega), mul_zero]
theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj
theorem prod_map_eraseIdx (s : ℕ → ℝ) : ∀ (l : List ℕ) (j : ℕ), j < l.length →
    (l.map s).prod = s (l.getD j 0) * ((l.eraseIdx j).map s).prod
  | [], j, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, j + 1, h => by
    simp only [List.map_cons, List.prod_cons, List.getD_cons_succ, List.eraseIdx_cons_succ]
    rw [prod_map_eraseIdx s l j (by simp at h; omega)]
    ring
theorem permL_scale (I T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (D : ℝ) :
    ∀ (A C : List ℕ), (∀ x ∈ A, ∀ y ∈ C, I x y = s x * s y * T x y / D) →
      permL I A C = (A.map s).prod * (C.map s).prod * permL T A C / D ^ A.length
  | [], C, _ => by
    rw [permL_nil, permL_nil]
    split_ifs with hC
    · subst hC; simp
    · simp
  | a :: A, C, h => by
    rw [permL_cons, permL_cons, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [h a List.mem_cons_self _ (getD_mem hj'),
      permL_scale I T s D A (C.eraseIdx j) (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y
        (List.mem_of_mem_eraseIdx hy)), prod_map_eraseIdx s C j hj']
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    ring
theorem getD_map0 (g : ℕ → ℕ) (hg : g 0 = 0) (C : List ℕ) (j : ℕ) : (C.map g).getD j 0 = g (C.getD j 0) := by
  induction C generalizing j with
  | nil => simp [hg]
  | cons c C ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j
theorem permL_map (T : ℕ → ℕ → ℝ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ∀ (A C : List ℕ), permL T (A.map g) (C.map g) = permL (fun x y => T (g x) (g y)) A C
  | [], C => by
    rw [List.map_nil, permL_nil, permL_nil]
    simp
  | a :: A, C => by
    rw [List.map_cons, permL_cons, permL_cons, List.length_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.eraseIdx_map, permL_map T g hg A (C.eraseIdx j), getD_map0 g hg]
theorem len_eq (l : List ℕ) : Mom.len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem rapp_eq (pre l : List ℕ) : Mom.rapp pre l = pre.reverse ++ l := by
  induction pre generalizing l with
  | nil => rfl
  | cons a pre ih =>
    show Mom.rapp pre (a :: l) = _
    rw [ih]
    simp
def picksGo (F : ℕ → List ℕ → ℤ) (C : List ℕ) : List ℕ → ℤ :=
  List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (Mom.rapp pre C')) (ih (c :: pre))) C
theorem picksGo_eq (F : ℕ → List ℕ → ℤ) (C pre : List ℕ) :
    picksGo F C pre = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (pre.reverse ++ C.eraseIdx j) := by
  induction C generalizing pre with
  | nil => rfl
  | cons c C ih =>
    show F c (Mom.rapp pre C) + picksGo F C (c :: pre) = _
    rw [ih, rapp_eq, List.length_cons, Finset.sum_range_succ', add_comm]
    simp
theorem picks_eq (F : ℕ → List ℕ → ℤ) (C : List ℕ) :
    Mom.picks F C = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (C.eraseIdx j) := by
  show picksGo F C [] = _
  rw [picksGo_eq]
  simp
theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
def tget (TI : List (List ℤ)) (p q : ℕ) : ℝ := ((TI.getD p []).getD q 0 : ℤ)
theorem perm_eq (TI : List (List ℤ)) : ∀ (A C : List ℕ), (Mom.perm TI A C : ℝ) = permL (tget TI) A C
  | [], C => by
    rw [permL_nil]
    cases C with
    | nil => show ((1 : ℤ) : ℝ) = _; simp
    | cons c C => show ((0 : ℤ) : ℝ) = _; simp
  | a :: A, C => by
    show ((Mom.picks (fun c C' => Int.mul (Mom.lgetI (Mom.lgetL TI a) c) (Mom.perm TI A C')) C : ℤ) : ℝ) = _
    rw [picks_eq, permL_cons]
    simp only [show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perm_eq TI A (C.eraseIdx j), lgetI_eq, lgetL_eq]
    rfl
theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · rw [decide_eq_false h]
    cases h' : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') h
theorem pairN_eq (TI : List (List ℤ)) (TJ : List ℤ) (A C : List ℕ) :
    Mom.pairN TI TJ A C =
      if A.length = C.length then Mom.perm TI A C
      else if A.length = C.length + 1 then
        -(∑ j ∈ Finset.range A.length, TJ.getD (A.getD j 0) 0 * Mom.perm TI (A.eraseIdx j) C)
      else if C.length = A.length + 1 then
        -(∑ j ∈ Finset.range C.length, TJ.getD (C.getD j 0) 0 * Mom.perm TI A (C.eraseIdx j))
      else 0 := by
  unfold Mom.pairN
  simp only [len_eq, beq_eq_decide, Nat.succ_eq_add_one, Bool.cond_decide, picks_eq, lgetI_eq,
    show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl, show ∀ x : ℤ, Int.neg x = -x from fun _ => rfl]
end Distinct67.MarkedPF.MJ
end
end Src_Distinct67_MarkedPF_MomJSPerm
section Src_Distinct67_MarkedPF_MomJSBox
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.Raw
open B16 Distinct67.MarkedPF.MJ
namespace MJ
structure Nice (σ : ℝ → ℝ) : Prop where
  meas : Measurable σ
  bdd : ∃ C, ∀ x, |σ x| ≤ C
  supp : ∀ x, σ x ≠ 0 → 0 ≤ x ∧ x ≤ 1
theorem jfun_nice (i : ℕ) : Nice (jfun i) := by
  have hr := letterOf_regular i
  unfold jfun
  revert hr
  cases letterOf i with
  | J σ len =>
    intro hr
    obtain ⟨-, hle, hreg, hsupp⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · exact hreg.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨C, fun x => hC fun _ => x⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := hsupp x hx
      exact ⟨h1, h2.trans hle⟩
  | A d K len =>
    intro _
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun x hx => absurd rfl hx⟩
structure KGood {n : ℕ} (G : (Fin n → ℝ) → ℝ) : Prop where
  meas : Measurable G
  bdd : ∃ C, ∀ u, |G u| ≤ C
  supp : ∀ u, G u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1
theorem jprod_good (σs : List (ℝ → ℝ)) (hσ : ∀ σ ∈ σs, Nice σ) (n : ℕ) : KGood ((jprod σs).f n) := by
  by_cases hn : n = σs.length
  · subst hn
    have e : (jprod σs).f σs.length = fun u => ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) :=
      funext (jprod_f_self σs)
    rw [e]
    have hn' : ∀ i : Fin σs.length, Nice (σs.get i) := fun i => hσ _ (List.get_mem σs i)
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.measurable_sum _ fun π _ =>
        Finset.measurable_prod _ fun i _ => (hn' i).meas.comp (measurable_pi_apply _)
    · choose C hC using fun i => (hn' i).bdd
      refine ⟨∑ _π : Equiv.Perm (Fin σs.length), ∏ i, C i, fun u => ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hC i _
    · intro u hu k
      obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := Finset.prod_ne_zero_iff.mp hπ (π.symm k) (Finset.mem_univ _)
      have h2 := (hn' (π.symm k)).supp _ h1
      simpa using h2
  · have e : (jprod σs).f n = fun _ => 0 := funext fun u => jprod_f_ne σs hn u
    rw [e]
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun u hu => absurd rfl hu⟩
theorem jprod_symm (σs : List (ℝ → ℝ)) {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    (jprod σs).f n (fun i => u (π i)) = (jprod σs).f n u := by
  by_cases hn : n = σs.length
  · subst hn
    rw [jprod_f_self, jprod_f_self]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => ∏ i, σs.get i (u (ρ i)))
  · rw [jprod_f_ne σs hn, jprod_f_ne σs hn]
theorem jprod_rowLast (F : ℕ → ℝ → ℝ) (A : List ℕ) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (jprod (A.map F)).f (n + 1) u =
      ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init u) := by
  induction A generalizing n with
  | nil => simp [jprod_nil, Kern.one_f]
  | cons a A ih =>
    rw [List.map_cons, jprod_cons, jk_mul_f_succ, Fin.sum_univ_castSucc, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      List.map_cons, jprod_cons, Fin.succAbove_last]
    congr 1
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [jk_mul_f_zero, mul_zero]
    | succ m =>
      have h1 : ∀ b : Fin (m + 1), (jprod (A.map F)).f (m + 1) (fun k => u ((Fin.castSucc b).succAbove k)) =
          ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last (m + 1))) *
            (jprod ((A.eraseIdx j).map F)).f m (fun k => Fin.init u (b.succAbove k)) := by
        intro b
        rw [ih]
        have hl : (Fin.castSucc b).succAbove (Fin.last m) = Fin.last (m + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last b)), Fin.succ_last]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl]
        congr 2
        funext k
        simp [Fin.init, Fin.castSucc_succAbove_castSucc]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [jk_mul_f_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.init]
      ring
theorem kgood_last_init {m : ℕ} {σ : ℝ → ℝ} {G : (Fin m → ℝ) → ℝ} (hσ : Nice σ) (hG : KGood G) :
    KGood (fun u : Fin (m + 1) → ℝ => σ (u (Fin.last m)) * G (Fin.init u)) := by
  obtain ⟨B1, hB1⟩ := hσ.bdd
  obtain ⟨B2, hB2⟩ := hG.bdd
  refine ⟨(hσ.meas.comp (measurable_pi_apply _)).mul (hG.meas.comp (measurable_init m)),
    ⟨B1 * B2, fun u => ?_⟩, fun u hu i => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 (u (Fin.last m))))
  · have h1 : σ (u (Fin.last m)) ≠ 0 := left_ne_zero_of_mul hu
    have h2 : G (Fin.init u) ≠ 0 := right_ne_zero_of_mul hu
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact hσ.supp _ h1
    · exact hG.supp _ h2 k
theorem integrable_goodR {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : Measurable G1) (hb1 : ∃ C, ∀ u, |G1 u| ≤ C)
    (h2 : KGood G2) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨C2, hC2⟩ := h2.bdd
  refine integrableOn_prod_mul (h1.mul h2.meas) (C := C1 * C2) (R := 1) (fun u => ?_)
    (fun u hu => h2.supp u (right_ne_zero_of_mul hu))
  rw [abs_mul]
  exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) ((abs_nonneg _).trans (hC1 u))
theorem integrable_goodL {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : KGood G1) (h2 : Measurable G2)
    (hb2 : ∃ C, ∀ u, |G2 u| ≤ C) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  have := integrable_goodR h2 hb2 h1
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ici
  ring
theorem setIntegral_fin0 (G : (Fin 0 → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin 0 → ℝ), G u = G (fun i => i.elim0) := by
  have hs : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := by
    ext u
    simp only [Set.mem_Ici, Set.mem_univ, iff_true]
    exact fun i => i.elim0
  rw [hs, Measure.restrict_univ]
  have : (fun u : Fin 0 → ℝ => G u) = fun _ => G (fun i => i.elim0) :=
    funext fun u => congrArg G (Subsingleton.elim _ _)
  rw [this, integral_const]
  have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  simp [Measure.real, h1]
def rotTo {m : ℕ} (b : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).trans b.cycleRange.symm
theorem rotTo_last {m : ℕ} (b : Fin (m + 1)) : rotTo b (Fin.last m) = b := by
  simp [rotTo]
theorem rotTo_castSucc {m : ℕ} (b : Fin (m + 1)) (k : Fin m) : rotTo b k.castSucc = b.succAbove k := by
  simp [rotTo, Fin.coeSucc_eq_succ]
section Box
variable (F : ℕ → ℝ → ℝ)
def I2 (a c : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * (F a x * F c x)
def M2 (a : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * F a x
variable (hF : ∀ a, Nice (F a))
include hF
theorem good_map (A : List ℕ) (n : ℕ) : KGood ((jprod (A.map F)).f n) :=
  jprod_good _ (fun σ hσ => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hσ; exact hF a) n
theorem box_eq (A : List ℕ) : ∀ (C : List ℕ) (n : ℕ),
    (n.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin n → ℝ),
      (∏ i, u i) * ((jprod (A.map F)).f n u * (jprod (C.map F)).f n u) =
      if A.length = n then permL (I2 F) A C else 0 := by
  induction A with
  | nil =>
    intro C n
    cases n with
    | zero =>
      rw [setIntegral_fin0]
      simp only [List.map_nil, jprod_nil, Kern.one_f, if_true, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, Finset.univ_eq_empty, Finset.prod_empty, List.length_nil, permL_nil]
      cases C with
      | nil => simp [jprod_nil, Kern.one_f]
      | cons c C => simp [List.map_cons, jprod_cons, jk_mul_f_zero]
    | succ m =>
      have h0 : ∀ u : Fin (m + 1) → ℝ, (jprod (([] : List ℕ).map F)).f (m + 1) u = 0 := fun u => by
        simp [jprod_nil, Kern.one_f]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
  | cons a A ih =>
    intro C n
    cases n with
    | zero =>
      have h0 : ∀ u : Fin 0 → ℝ, (jprod ((a :: A).map F)).f 0 u = 0 := fun u => by
        rw [List.map_cons, jprod_cons, jk_mul_f_zero]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
    | succ m =>
      have hK : KGood ((jprod (A.map F)).f m) := good_map F hF A m
      have hC : KGood ((jprod (C.map F)).f (m + 1)) := good_map F hF C (m + 1)
      obtain ⟨Ba, hBa⟩ := (hF a).bdd
      obtain ⟨BK, hBK⟩ := hK.bdd
      have e1 : ∀ u : Fin (m + 1) → ℝ,
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
            ∑ b : Fin (m + 1), (∏ i, u i) * ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) *
              (jprod (C.map F)).f (m + 1) u) := by
        intro u
        rw [List.map_cons, jprod_cons, jk_mul_f_succ, Finset.sum_mul, Finset.mul_sum]
      have hT : ∀ b : Fin (m + 1), IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u))
          (Set.Ici 0) := fun b =>
        integrable_goodR ((((hF a).meas.comp (measurable_pi_apply b))).mul
          (hK.meas.comp (Measurable.of_eval fun k => measurable_pi_apply _)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u b)))⟩ hC
      have e3 : ∀ b : Fin (m + 1), ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u) =
          ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) := by
        intro b
        rw [← setIntegral_Ici_comp_perm (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u)) (rotTo b)]
        congr 1
        funext u
        have hp : ∏ i, u (rotTo b i) = ∏ i, u i := Equiv.prod_comp (rotTo b) u
        have hi : Fin.init (fun i => u (rotTo b i)) = fun k => u (b.succAbove k) := by
          funext k
          simp [Fin.init, rotTo_castSucc]
        simp only [rotTo_last]
        rw [hp, hi, jprod_symm]
      have e5 : ∀ u : Fin (m + 1) → ℝ, (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) =
          ∑ j ∈ Finset.range C.length, (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
              (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) := by
        intro u
        rw [jprod_rowLast, Finset.mul_sum, Finset.mul_sum]
      have hW : ∀ j, IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u)))) (Set.Ici 0) :=
        fun j => integrable_goodR (((hF a).meas.comp (measurable_pi_apply _)).mul
          (hK.meas.comp (measurable_init m)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u (Fin.last m))))⟩
          (kgood_last_init (hF _) (good_map F hF (C.eraseIdx j) m))
      have e6 : ∀ j, ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) =
          (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        intro j
        rw [I2, ← setIntegral_Ici_init_last]
        congr 1
        funext w
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.init]
        ring
      have hL : ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ),
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
          ((m : ℝ) + 1) * ∑ j ∈ Finset.range C.length, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        simp_rw [e1]
        rw [integral_finsetSum _ (fun b _ => hT b)]
        simp_rw [e3]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        congr 1
        simp_rw [e5]
        rw [integral_finsetSum _ (fun j _ => hW j)]
        simp_rw [e6]
      rw [hL]
      simp only [List.length_cons, permL_cons]
      by_cases hA : A.length = m
      · rw [if_pos (by omega), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := ih (C.eraseIdx j) m
        rw [if_pos hA] at h
        rw [← h, Nat.factorial_succ]
        push_cast
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg (by omega)]
        have h0 : ∀ j, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) = 0 := by
          intro j
          have h := ih (C.eraseIdx j) m
          rw [if_neg hA] at h
          have hf : ((m.factorial : ℝ))⁻¹ ≠ 0 := by positivity
          exact (mul_eq_zero.mp h).resolve_left hf
        simp [h0]
theorem box_succ (A C : List ℕ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ),
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, M2 F (A.getD j 0) *
        (if (A.eraseIdx j).length = n then permL (I2 F) (A.eraseIdx j) C else 0) := by
  have hC := good_map F hF C n
  obtain ⟨BC, hBC⟩ := hC.bdd
  have e1 : ∀ w : Fin (n + 1) → ℝ,
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) := by
    intro w
    rw [jprod_rowLast, Finset.sum_mul, Finset.mul_sum]
  have hW : ∀ j, IntegrableOn (fun w : Fin (n + 1) → ℝ => (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w))) (Set.Ici 0) :=
    fun j => integrable_goodL (kgood_last_init (hF _) (good_map F hF (A.eraseIdx j) n))
      (hC.meas.comp (measurable_init n)) ⟨BC, fun w => hBC _⟩
  have e2 : ∀ j, ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) =
      (∫ v in Set.Ici (0 : Fin n → ℝ), (∏ i, v i) *
        ((jprod ((A.eraseIdx j).map F)).f n v * (jprod (C.map F)).f n v)) * M2 F (A.getD j 0) := by
    intro j
    rw [M2, ← setIntegral_Ici_init_last]
    congr 1
    funext w
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun j _ => hW j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e2, ← box_eq F hF (A.eraseIdx j) C n]
  ring
theorem permL_I2_comm (A C : List ℕ) : permL (I2 F) A C = permL (I2 F) C A := by
  by_cases h : A.length = C.length
  · have h1 := box_eq F hF A C A.length
    have h2 := box_eq F hF C A A.length
    rw [if_pos rfl] at h1
    rw [if_pos h.symm] at h2
    rw [← h1, ← h2]
    congr 2
    funext u
    ring
  · rw [permL_len_ne _ _ _ h, permL_len_ne _ _ _ (Ne.symm h)]
end Box
theorem I1_eq_I2 : I1 = I2 jfun := rfl
theorem M1_eq_M2 : M1 = M2 jfun := rfl
theorem conc_map (a : List ℕ) : Conc (jprod (a.map jfun)) a.length := by
  have := conc_jprod (a.map jfun)
  rwa [List.length_map] at this
theorem pairing_J (a b : List ℕ) (ha : isJ a = true) (hb : isJ b = true) :
    pairing (wkern a) (wkern b) =
      if a.length = b.length then permL I1 a b
      else if a.length = b.length + 1 then
        -(∑ j ∈ Finset.range a.length, M1 (a.getD j 0) * permL I1 (a.eraseIdx j) b)
      else if b.length = a.length + 1 then
        -(∑ j ∈ Finset.range b.length, M1 (b.getD j 0) * permL I1 a (b.eraseIdx j))
      else 0 := by
  rw [wkern_J ha, wkern_J hb]
  have hcA := conc_map a
  have hcB := conc_map b
  split_ifs with h1 h2 h3
  · rw [pairing_conc_eq hcA (by rw [h1]; exact hcB)]
    have := box_eq jfun jfun_nice a b a.length
    rw [if_pos rfl] at this
    exact this
  · rw [pairing_conc_succ (a := b.length) (by rw [← h2]; exact hcA) hcB, box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega)]
    rfl
  · rw [pairing_comm, pairing_conc_succ (a := a.length) (by rw [← h3]; exact hcB) hcA,
      box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega),
      permL_I2_comm jfun jfun_nice]
    rfl
  · exact pairing_conc_far hcA hcB (by omega)
def validL (x : ℕ) : Prop := (x < 4 ∨ 8 ≤ x) ∧ x < 28
def Sc (a : List ℕ) : ℝ := (a.map fun x => (pfScale x : ℝ)).prod
def Dq : ℝ := 400 * 3099044504245996706400
theorem I1_num {x y : ℕ} (hx : validL x) (hy : validL y) :
    I1 x y = (pfScale x : ℝ) * pfScale y * tget Mom.tblI (pfIdx x) (pfIdx y) / Dq := by
  rw [I1_eq hx hy, tget, Dq, LCq]
  push_cast
  ring
theorem M1_num {x : ℕ} (hx : validL x) :
    M1 x = (pfScale x : ℝ) * ((Mom.tblJ.getD (pfIdx x) 0 : ℤ) : ℝ) / Dq := by
  rw [M1_eq hx, Dq, LCq]
  push_cast
  ring
theorem pfIdx_zero : pfIdx 0 = 0 := rfl
theorem permL_I1_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    permL I1 a b = Sc a * Sc b * (Mom.perm Mom.tblI (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ a.length := by
  rw [permL_scale I1 (fun x y => tget Mom.tblI (pfIdx x) (pfIdx y)) (fun x => (pfScale x : ℝ)) Dq a b
    (fun x hx y hy => I1_num (ha x hx) (hb y hy)), perm_eq, permL_map _ pfIdx pfIdx_zero]
  rfl
theorem isJ_of_valid {a : List ℕ} (ha : ∀ x ∈ a, validL x) : isJ a = true := by
  unfold isJ
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨h1, h2⟩ := ha x hx
  rw [Nat.mod_eq_of_lt h2]
  exact decide_eq_true h1
theorem Sc_eraseIdx (a : List ℕ) (j : ℕ) (hj : j < a.length) :
    Sc a = (pfScale (a.getD j 0) : ℝ) * Sc (a.eraseIdx j) :=
  prod_map_eraseIdx (fun x => (pfScale x : ℝ)) a j hj
theorem pairing_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    pairing (wkern a) (wkern b) =
      Sc a * Sc b * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ max a.length b.length := by
  rw [pairing_J a b (isJ_of_valid ha) (isJ_of_valid hb), pairN_eq]
  simp only [List.length_map]
  have hD : Dq ≠ 0 := by norm_num [Dq]
  split_ifs with h1 h2 h3
  · rw [permL_I1_num a b ha hb, h1, max_self]
  · rw [h2, max_eq_left (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < a.length := by have := Finset.mem_range.mp hj; omega
    have hv := ha _ (Distinct67.MarkedPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num (a.eraseIdx j) b (fun x hx => ha x (List.mem_of_mem_eraseIdx hx)) hb,
      List.length_eraseIdx_of_lt hj', getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx a j hj', h2]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  · rw [h3, max_eq_right (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < b.length := by have := Finset.mem_range.mp hj; omega
    have hv := hb _ (Distinct67.MarkedPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num a (b.eraseIdx j) ha (fun x hx => hb x (List.mem_of_mem_eraseIdx hx)),
      getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx b j hj']
    simp only [pow_succ]
    field_simp
  · simp
end MJ
end Distinct67.MarkedPF.Raw
end
end Src_Distinct67_MarkedPF_MomJSBox
section Src_Distinct67_MarkedPF_MomJSChk
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.Raw
open B16 Distinct67.MarkedPF.MJ
namespace MJ
def pfDen (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 20 else if x = 2 then 300 else if x = 3 then 8000
  else if x = 27 then 45622886400000000000000000000000000000000000 else 1
def validB (x : ℕ) : Bool := (Nat.blt x 4 || Nat.ble 8 x) && Nat.blt x 28
def denW (a : List ℕ) : ℕ := (a.map pfDen).prod
def DnN : ℕ := 400 * 3099044504245996706400
def chkPair (a b : List ℕ) (x : ℤ × ℕ) (D0 : ℕ) : Bool :=
  a.all validB && b.all validB &&
    Mom.ieq (x.1 * ((2 ^ x.2 * denW a * denW b * DnN ^ max a.length b.length : ℕ) : ℤ))
      ((D0 : ℤ) * Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx))
def chkRow (a : List ℕ) (Ws : List (List ℕ)) : List (ℤ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → Bool)
    (fun row => List.casesOn (motive := fun _ => Bool) row true (fun _ _ => false))
    (fun b _ ih row => List.casesOn (motive := fun _ => Bool) row false
      (fun x row' => (!(isJ a && isJ b) || chkPair a b x oDen) && ih row')) Ws
def chkO (Ws : List (List ℕ)) : List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool)
    (fun rows => List.casesOn (motive := fun _ => Bool) rows true (fun _ _ => false))
    (fun a Ws' ih rows => List.casesOn (motive := fun _ => Bool) rows false
      (fun row rows' => chkRow a (a :: Ws') row && ih rows')) Ws
def chkN (l : List (List ℕ × List ℕ × (ℤ × ℕ))) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => chkPair x.1 x.2.1 x.2.2 nDen && ih) l
theorem ieq_eq {a b : ℤ} (h : Mom.ieq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
    | negSucc n => exact absurd h (by simp [Mom.ieq])
  | negSucc m =>
    cases b with
    | ofNat n => exact absurd h (by simp [Mom.ieq])
    | negSucc n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
theorem pfDen_pos (x : ℕ) : 0 < pfDen x := by
  unfold pfDen; split_ifs <;> norm_num
theorem pfScale_eq (x : ℕ) : (pfScale x : ℝ) = 1 / (pfDen x : ℝ) := by
  unfold pfScale pfDen
  split_ifs <;> norm_num
theorem Sc_eq (a : List ℕ) : Sc a = 1 / (denW a : ℝ) := by
  induction a with
  | nil => simp [Sc, denW]
  | cons x a ih =>
    simp only [Sc, denW, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pfScale_eq]
    push_cast
    have h1 : (pfDen x : ℝ) ≠ 0 := by exact_mod_cast (pfDen_pos x).ne'
    have h2 : ((a.map pfDen).prod : ℝ) ≠ 0 := by
      have : 0 < (a.map pfDen).prod := List.prod_pos fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact pfDen_pos z
      exact_mod_cast this.ne'
    field_simp
theorem denW_pos (a : List ℕ) : 0 < denW a :=
  List.prod_pos fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact pfDen_pos z
theorem validB_valid {x : ℕ} (h : validB x = true) : validL x := by
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨h.1, h.2⟩
theorem chkPair_sound {a b : List ℕ} {x : ℤ × ℕ} {D0 : ℕ} (hD : 0 < D0) (h : chkPair a b x D0 = true) :
    ev x D0 = pairing (wkern a) (wkern b) := by
  unfold chkPair at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  have hval := ieq_eq he
  rw [pairing_num a b (fun x hx => validB_valid (ha x hx)) (fun y hy => validB_valid (hb y hy)), Sc_eq, Sc_eq]
  have hr : (x.1 : ℝ) * ((2 : ℝ) ^ x.2 * (denW a : ℝ) * (denW b : ℝ) * (DnN : ℝ) ^ max a.length b.length) =
      (D0 : ℝ) * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hval
    push_cast at this
    exact this
  have hDq : Dq = (DnN : ℝ) := by simp only [Dq, DnN]; push_cast; ring
  rw [hDq]
  have h1 : (D0 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (denW a : ℝ) ≠ 0 := by exact_mod_cast (denW_pos a).ne'
  have h3 : (denW b : ℝ) ≠ 0 := by exact_mod_cast (denW_pos b).ne'
  have h4 : (DnN : ℝ) ≠ 0 := by simp [DnN]
  unfold ev
  rw [div_eq_div_iff h1 (pow_ne_zero _ h4)]
  field_simp
  linear_combination hr
theorem chkRow_sound (a : List ℕ) : ∀ (Ws : List (List ℕ)) (row : List (ℤ × ℕ)), chkRow a Ws row = true →
    ∀ k, k < Ws.length → isJ a = true → isJ (Ws.getD k []) = true →
      ev (row.getD k (0, 0)) oDen = pairing (wkern a) (wkern (Ws.getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro row _ k hk; simp at hk
  | cons b Ws ih =>
    intro row h k hk hJa hJb
    cases row with
    | nil => exact absurd h (by simp [chkRow])
    | cons x row =>
      have h' : ((!(isJ a && isJ b) || chkPair a b x oDen) && chkRow a Ws row) = true := h
      rw [Bool.and_eq_true] at h'
      cases k with
      | zero =>
        simp only [List.getD_cons_zero] at hJb ⊢
        have := h'.1
        rw [hJa, hJb] at this
        exact chkPair_sound (by simp [oDen]) (by simpa using this)
      | succ k =>
        simp only [List.getD_cons_succ] at hJb ⊢
        exact ih row h'.2 k (by simp at hk; omega) hJa hJb
theorem chkO_sound : ∀ (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), chkO Ws rows = true →
    ∀ i, i < Ws.length → ∀ k, k < (Ws.drop i).length → isJ (Ws.getD i []) = true →
      isJ ((Ws.drop i).getD k []) = true →
      ev ((rows.getD i []).getD k (0, 0)) oDen = pairing (wkern (Ws.getD i [])) (wkern ((Ws.drop i).getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro rows _ i hi; simp at hi
  | cons a Ws ih =>
    intro rows h i hi k hk hJa hJb
    cases rows with
    | nil => exact absurd h (by simp [chkO])
    | cons row rows =>
      have h' : (chkRow a (a :: Ws) row && chkO Ws rows) = true := h
      rw [Bool.and_eq_true] at h'
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.drop_zero] at hJa hJb hk ⊢
        exact chkRow_sound a (a :: Ws) row h'.1 k hk hJa hJb
      | succ i =>
        simp only [List.getD_cons_succ, List.drop_succ_cons] at hJa hJb hk ⊢
        exact ih rows h'.2 i (by simp at hi; omega) k hk hJa hJb
theorem chkN_sound : ∀ (l : List (List ℕ × List ℕ × (ℤ × ℕ))), chkN l = true →
    ∀ x ∈ l, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1) := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    have h' : (chkPair y.1 y.2.1 y.2.2 nDen && chkN l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact chkPair_sound (by simp [nDen]) h'.1
    · exact ih h'.2 x hx
theorem getD_drop (l : List (List ℕ)) (i k : ℕ) : (l.drop i).getD k [] = l.getD (i + k) [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
end MJ
end Distinct67.MarkedPF.Raw
end
end Src_Distinct67_MarkedPF_MomJSChk
section Src_Distinct67_MarkedPF_MomJSKerN
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.Raw.MJ
set_option maxRecDepth 100000 in
theorem chkN_ok : chkN nTab = true := by decide +kernel
end Distinct67.MarkedPF.Raw.MJ
end Src_Distinct67_MarkedPF_MomJSKerN
section Src_Distinct67_MarkedPF_MomJSKerO
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.Raw.MJ
noncomputable def chkOSlice : ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | k + 1, a :: Ws', row :: rows' => chkRow a (a :: Ws') row && chkOSlice k Ws' rows'
theorem chkO_of_slice : ∀ (k : ℕ) (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))),
    chkOSlice k Ws rows = true → chkO (Ws.drop k) (rows.drop k) = true → chkO Ws rows = true
  | 0, Ws, rows, _, h2 => by simpa using h2
  | k + 1, [], _, h1, _ => by simp [chkOSlice] at h1
  | k + 1, _ :: _, [], h1, _ => by simp [chkOSlice] at h1
  | k + 1, a :: Ws', row :: rows', h1, h2 => by
    simp only [chkOSlice, Bool.and_eq_true] at h1
    simp only [chkO, Bool.and_eq_true]
    exact ⟨h1.1, chkO_of_slice k Ws' rows' h1.2 h2⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem chkO_s0 : chkOSlice 24 (rawW.drop 0) (oTab.drop 0) = true := by decide +kernel
private theorem chkO_s1 : chkOSlice 24 (rawW.drop 24) (oTab.drop 24) = true := by decide +kernel
private theorem chkO_s2 : chkOSlice 24 (rawW.drop 48) (oTab.drop 48) = true := by decide +kernel
private theorem chkO_s3 : chkOSlice 24 (rawW.drop 72) (oTab.drop 72) = true := by decide +kernel
private theorem chkO_s4 : chkOSlice 24 (rawW.drop 96) (oTab.drop 96) = true := by decide +kernel
private theorem chkO_s5 : chkOSlice 24 (rawW.drop 120) (oTab.drop 120) = true := by decide +kernel
private theorem chkO_s6 : chkOSlice 24 (rawW.drop 144) (oTab.drop 144) = true := by decide +kernel
private theorem chkO_s7 : chkO (rawW.drop 168) (oTab.drop 168) = true := by decide +kernel
theorem chkO_ok : chkO rawW oTab = true := by
  have h6 : chkO (rawW.drop 144) (oTab.drop 144) = true :=
    chkO_of_slice 24 _ _ chkO_s6 (by simpa [List.drop_drop] using chkO_s7)
  have h5 : chkO (rawW.drop 120) (oTab.drop 120) = true :=
    chkO_of_slice 24 _ _ chkO_s5 (by simpa [List.drop_drop] using h6)
  have h4 : chkO (rawW.drop 96) (oTab.drop 96) = true :=
    chkO_of_slice 24 _ _ chkO_s4 (by simpa [List.drop_drop] using h5)
  have h3 : chkO (rawW.drop 72) (oTab.drop 72) = true :=
    chkO_of_slice 24 _ _ chkO_s3 (by simpa [List.drop_drop] using h4)
  have h2 : chkO (rawW.drop 48) (oTab.drop 48) = true :=
    chkO_of_slice 24 _ _ chkO_s2 (by simpa [List.drop_drop] using h3)
  have h1 : chkO (rawW.drop 24) (oTab.drop 24) = true :=
    chkO_of_slice 24 _ _ chkO_s1 (by simpa [List.drop_drop] using h2)
  exact chkO_of_slice 24 _ _ chkO_s0 (by simpa [List.drop_drop] using h1)
end Distinct67.MarkedPF.Raw.MJ
end Src_Distinct67_MarkedPF_MomJSKerO
section Src_Distinct67_MarkedPF_MomJSound
namespace Distinct67.MarkedPF.Raw
theorem MJ.rawW_len : rawW.length = 191 := by decide +kernel
theorem jj_slice : PairSlice fun a b => isJ a = true ∧ isJ b = true := by
  intro i j hij hj hJ
  obtain ⟨hJa, hJb⟩ := hJ
  have hi : i < rawW.length := by rw [MJ.rawW_len]; omega
  have hk : j - i < (rawW.drop i).length := by rw [List.length_drop, MJ.rawW_len]; omega
  have hgd : (rawW.drop i).getD (j - i) [] = rawW.getD j [] := by
    rw [MJ.getD_drop]
    congr 1
    omega
  have h := MJ.chkO_sound rawW oTab MJ.chkO_ok i hi (j - i) hk hJa (by rw [hgd]; exact hJb)
  rw [hgd] at h
  exact h
theorem norm_ok : NormOK := MJ.chkN_sound nTab MJ.chkN_ok
end Distinct67.MarkedPF.Raw
end Src_Distinct67_MarkedPF_MomJSound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
