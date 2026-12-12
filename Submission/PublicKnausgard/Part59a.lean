/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part58
section Src_Distinct67_WPF_MomRaw
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.Raw
open B16
def letterOf (i : ℕ) : Letter := L16 ⟨i % 28, Nat.mod_lt _ (by norm_num)⟩
def wkern (w : List ℕ) : Kern := (w.map fun i => (letterOf i).kern).prod
def tap (t : ℕ) : Polynomial ℝ := Polynomial.X ^ (t + 1)
def ev (x : ℤ × ℕ) (D : ℕ) : ℝ := (x.1 : ℝ) * 2 ^ x.2 / D
def word (i : ℕ) : List ℕ := rawW.getD i []
def oVal (i j : ℕ) : ℝ := ev ((oTab.getD i []).getD (j - i) (0, 0)) oDen
def lVal (t i : ℕ) : ℝ := ev ((lTab.getD t []).getD i (0, 0)) lDen
def isJ (w : List ℕ) : Bool := w.all fun i => decide (i % 28 < 4 ∨ 8 ≤ i % 28)
def PairSlice (P : List ℕ → List ℕ → Prop) : Prop :=
  ∀ i j, i ≤ j → j < 259 → P (word i) (word j) → oVal i j = pairing (wkern (word i)) (wkern (word j))
def DetSlice (P : List ℕ → Prop) : Prop :=
  ∀ t, t < 6 → ∀ i, i < 259 → P (word i) → lVal t i = Delta (tap t) (1 / 2) 1 (wkern (word i))
def NormOK : Prop := ∀ x ∈ nTab, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1)
structure RawOK : Prop where
  pair : PairSlice fun _ _ => True
  det : DetSlice fun _ => True
  norm : NormOK
theorem RawOK.of_slices (hJJ : PairSlice fun a b => isJ a = true ∧ isJ b = true)
    (hAJ : PairSlice fun a b => isJ a ≠ isJ b) (hAA : PairSlice fun a b => isJ a = false ∧ isJ b = false)
    (hdJ : DetSlice fun a => isJ a = true) (hdA : DetSlice fun a => isJ a = false) (hn : NormOK) : RawOK where
  pair i j hij hj _ := by
    cases ha : isJ (word i) <;> cases hb : isJ (word j)
    · exact hAA i j hij hj ⟨ha, hb⟩
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hJJ i j hij hj ⟨ha, hb⟩
  det t ht i hi _ := by
    cases ha : isJ (word i)
    · exact hdA t ht i hi ha
    · exact hdJ t ht i hi ha
  norm := hn
theorem letterOf_regular (i : ℕ) : (letterOf i).Regular := L16_regular _
theorem wkern_regular (w : List ℕ) : (wkern w).Regular := by
  induction w with
  | nil => exact Kern.regular_one
  | cons i w ih =>
    simp only [wkern, List.map_cons, List.prod_cons] at ih ⊢
    exact (Letter.kern_regular (letterOf_regular i)).mul ih
theorem wkern_nil : wkern [] = 1 := rfl
theorem wkern_cons (i : ℕ) (w : List ℕ) : wkern (i :: w) = (letterOf i).kern * wkern w := rfl
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomRaw
section Src_Distinct67_WPF_MomJ
namespace Distinct67.WPF.Mom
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
end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
