/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59i
section Src_Distinct67_WPF_MomA
namespace Distinct67.WPF.Mom
noncomputable def padd (a : List Int) : List Int → List Int :=
  List.rec (motive := fun _ => List Int → List Int) (fun b => b)
    (fun x _ ih b => List.casesOn (motive := fun _ => List Int) b (x :: ih []) (fun y b' => Int.add x y :: ih b')) a
noncomputable def scal (c : Int) (b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun y _ ih => Int.mul c y :: ih) b
noncomputable def pmul (a b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun c _ ih => padd (scal c b) (Int.ofNat 0 :: ih)) a
noncomputable def borel (p : List Int) : List Int :=
  (List.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun c _ ih n f => Int.mul c (Int.ofNat f) :: ih (Nat.succ n) (Nat.mul f (Nat.succ n))) p) 0 1
noncomputable def binpow (k n : Nat) : List Int :=
  Nat.rec (motive := fun _ => List Int) [Int.ofNat 1] (fun _ ih => pmul ih [Int.ofNat k, Int.ofNat 1]) n
noncomputable def lgetT (l : List (List (Nat × List Int))) : Nat → List (Nat × List Int) :=
  List.rec (motive := fun _ => Nat → List (Nat × List Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (Nat × List Int)) k a (fun k' => ih k')) l
noncomputable def lgetK (l : List (List (List Nat × Int))) : Nat → List (List Nat × Int) :=
  List.rec (motive := fun _ => Nat → List (List Nat × Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (List Nat × Int)) k a (fun k' => ih k')) l
noncomputable def factor (a : Nat) (g : List (Nat × List Int)) : List (Nat × List Int) :=
  List.rec (motive := fun _ => List (Nat × List Int)) []
    (fun x _ ih => (x.1, borel (pmul x.2 (binpow x.1 (Nat.succ a)))) :: ih) g
noncomputable def evalQ (R : Nat) (Q : List Int) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int) (fun _ _ => 0)
    (fun q _ ih pw fs => List.casesOn (motive := fun _ => Int) fs 0
      (fun w fs' => Int.add (Int.mul q (Int.mul (Int.ofNat pw) w)) (ih (Nat.mul pw R) fs'))) Q
noncomputable def dropN {α : Type} (n : Nat) (l : List α) : List α := Nat.rec (motive := fun _ => List α) l (fun _ ih => tl ih) n
noncomputable def blk (fw : List Int) (d : Nat) (fs : List (List (Nat × List Int))) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int)
    (fun C Q => let R := Nat.sub 10 C; evalQ R Q (Nat.pow R d) (dropN d fw))
    (fun f _ ih C Q => List.rec (motive := fun _ => Int) 0
      (fun t _ ih2 => let C' := Nat.add C t.1
        cond (Nat.blt C' 10) (Int.add (ih C' (pmul Q t.2)) ih2) ih2) f) fs
noncomputable def factors (tps : List (List (Nat × List Int))) (as : List Nat) : List Nat → List (List (Nat × List Int)) :=
  List.rec (motive := fun _ => List Nat → List (List (Nat × List Int))) (fun _ => [])
    (fun a _ ih G => List.casesOn (motive := fun _ => List (List (Nat × List Int))) G []
      (fun g G' => factor a (lgetT tps g) :: ih G')) as
noncomputable def BF (fw : List Int) (tps : List (List (Nat × List Int))) (K : List (List Nat × Int)) (G : List Nat) :
    Int :=
  let d := len G
  List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw d (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K
structure AData where
  fw : List Int
  tps : List (List (Nat × List Int))
  kers : List (List (List Nat × Int))
  TI : List (List Int)
  TJ : List Int
noncomputable def snocOne (C : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [24] (fun a _ ih => a :: ih) C
noncomputable def kdeg (K : List (List Nat × Int)) : Nat :=
  List.casesOn (motive := fun _ => Nat) K 0 (fun m _ => len m.1)
noncomputable def pairEq (D : AData) (K : List (List Nat × Int)) (fl C : List Nat) : Int :=
  List.casesOn (motive := fun _ => Int) fl (BF D.fw D.tps K C)
    (fun f _ => let row := lgetL D.TI f
      picks (fun c C' => Int.mul (BF D.fw D.tps K C') (lgetI row c)) C)
noncomputable def pairA (D : AData) (W : Nat × List Nat) (C : List Nat) : Int :=
  let K := lgetK D.kers W.1
  let r := Nat.add (kdeg K) (len W.2)
  let s := len C
  cond (Nat.beq r s) (pairEq D K W.2 C)
    (cond (Nat.beq r (Nat.succ s))
      (List.casesOn (motive := fun _ => Int) W.2 (Int.neg (BF D.fw D.tps K (snocOne C)))
        (fun f _ => let row := lgetL D.TI f
          Int.neg (Int.add (picks (fun c C' => Int.mul (BF D.fw D.tps K (snocOne C')) (lgetI row c)) C)
            (Int.mul (lgetI D.TJ f) (BF D.fw D.tps K C)))))
      (cond (Nat.beq s (Nat.succ r))
        (Int.neg (picks (fun c C' => Int.mul (lgetI D.TJ c) (pairEq D K W.2 C')) C)) 0))
noncomputable def rowRefOKA (D : AData) (W : Nat × List Nat) : List (List Nat × Int) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => ieq (pairA D W x.1) x.2 && ih)
noncomputable def rowsOKA (D : AData) : List ((Nat × List Nat) × List (List Nat × Int)) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => rowRefOKA D x.1 x.2 && ih)
end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomA
section Src_Distinct67_WPF_MomAData
namespace Distinct67.WPF.Mom
noncomputable def fw : List Int := [(Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 131565418466846765083609006080000000)), (Int.ofNat (nat_lit 43855139488948921694536335360000000)), (Int.ofNat (nat_lit 10963784872237230423634083840000000)), (Int.ofNat (nat_lit 2192756974447446084726816768000000)), (Int.ofNat (nat_lit 365459495741241014121136128000000)), (Int.ofNat (nat_lit 52208499391605859160162304000000)), (Int.ofNat (nat_lit 6526062423950732395020288000000)), (Int.ofNat (nat_lit 725118047105636932780032000000)), (Int.ofNat (nat_lit 72511804710563693278003200000)), (Int.ofNat (nat_lit 6591982246414881207091200000)), (Int.ofNat (nat_lit 549331853867906767257600000)), (Int.ofNat (nat_lit 42256296451377443635200000)), (Int.ofNat (nat_lit 3018306889384103116800000)), (Int.ofNat (nat_lit 201220459292273541120000)), (Int.ofNat (nat_lit 12576278705767096320000)), (Int.ofNat (nat_lit 739781100339240960000)), (Int.ofNat (nat_lit 41098950018846720000)), (Int.ofNat (nat_lit 2163102632570880000)), (Int.ofNat (nat_lit 108155131628544000)), (Int.ofNat (nat_lit 5150244363264000)), (Int.ofNat (nat_lit 234102016512000)), (Int.ofNat (nat_lit 10178348544000)), (Int.ofNat (nat_lit 424097856000)), (Int.ofNat (nat_lit 16963914240)), (Int.ofNat (nat_lit 652458240)), (Int.ofNat (nat_lit 24165120)), (Int.ofNat (nat_lit 863040)), (Int.ofNat (nat_lit 29760)), (Int.ofNat (nat_lit 992)), (Int.ofNat (nat_lit 32)), (Int.ofNat (nat_lit 1))]
noncomputable def tps : List (List (Nat × List Int)) := [[((nat_lit 0), [(Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 300)), (Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 9), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 9), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [], [], [], [], [], [], [], [], [], [((nat_lit 0), [(Int.ofNat (nat_lit 45965123703272439808000000000000000000000000)), (Int.negSucc (nat_lit 1728225887626248191999999999999999999999999)), (Int.ofNat (nat_lit 37639055696294707200000000000000000000000)), (Int.negSucc (nat_lit 129934660843205836799999999999999999999999)), (Int.ofNat (nat_lit 89071967095526338560000000000000000000000)), (Int.negSucc (nat_lit 35471862079235290275839999999999999999999)), (Int.ofNat (nat_lit 8777867802064657121280000000000000000000)), (Int.negSucc (nat_lit 1414632892125681626111999999999999999999)), (Int.ofNat (nat_lit 152456666322658553856000000000000000000)), (Int.negSucc (nat_lit 11078874055625868127999999999999999999)), (Int.ofNat (nat_lit 537075106008898609152000000000000000)), (Int.negSucc (nat_lit 16760707620517900166399999999999999)), (Int.ofNat (nat_lit 313247700380160000000000000000000)), (Int.negSucc (nat_lit 3060147393893217599999999999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1160088944549130960000000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2661068605690199249999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4901895453505050000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 6165350640155849999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4658890730130000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1590710978492))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1))])]]
noncomputable def kers : List (List (List Nat × Int)) := [[([(nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 0), (nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))]]
end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomAData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
