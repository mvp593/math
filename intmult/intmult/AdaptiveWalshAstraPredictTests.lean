/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictDigits
import AdaptiveWalshAstraPredictRank
import AdaptiveWalshEndpointScan

/-! Physical tests for incidence, target ownership and rank pivots. A cut
is encoded as zero for equality, `i+1` for a first difference at bit `i`. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tests
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier Digits
open private walshCutTargetReference from AdaptiveWalshFreeRectangles
set_option maxHeartbeats 750000

abbrev Cell := Tally × Word
abbrev Pair := Cell × Word

def someBit (t : Tally) := Iter.small (([] : Tally),t)
@[local fun_prop] theorem someBit_poly : Poly someBit := (show Easy someBit by unfold someBit; fun_prop).poly

def both (p : Bool × Bool) : Bool := p.1 && p.2
@[local fun_prop] theorem both_poly : Poly both := (Easy.finite _).poly

@[local fun_prop] theorem neg_poly : Poly (fun b : Bool => !b) := Iter.negate.poly

@[local fun_prop] theorem equal_poly : Poly walshEqualLengthWordTest := walshEqualLengthWordTest_poly

def clear (x : Word) := !(Iter.small (([] : Word),x.filter id))
@[local fun_prop] theorem clear_poly : Poly clear :=
  (((Easy.const []).poly.pair (Poly.filter _ Poly.identity)).compose Iter.small_easy.poly).compose Iter.negate.poly

theorem clear_iff (x : Word) : clear x = true ↔ ∀ b ∈ x, b = false := by
  simp [clear,Iter.small]

def every (x : Word) := clear (x.map (!·))
@[local fun_prop] theorem every_poly : Poly every := (Poly.maps _ neg_poly).compose clear_poly

theorem every_ofFn {n : ℕ} (f : Fin n → Bool) : every (List.ofFn f) = true ↔ ∀ i, f i = true := by
  simp [every,clear_iff,List.mem_ofFn]

def predecessor (x : Tally) := (cutLists ([()],x)).2
def split (x : Cell) := cutLists (predecessor x.1,x.2)
@[local fun_prop] theorem split_poly : Poly split := by
  have h : Easy predecessor := (easy_cut ((Easy.const [()]).pair Easy.identity)).sndCompose
  exact (easy_cut ((Easy.fst.compose h).pair Easy.snd)).poly

def flag (s : Bool) (x : Bool × Bool) := if s then x.1 != x.2 else x.1 == x.2
@[local fun_prop] theorem flag_poly (s : Bool) : Poly (flag s) := (Easy.finite _).poly

def probe (s : Bool) (x : Pair) : Bool :=
  let l := split x.1
  let r := split (x.1.1,x.2)
  bif someBit x.1.1 then both (walshEqualLengthWordTest (l.1,r.1),flag s (l.2.headD false,r.2.headD false))
  else walshEqualLengthWordTest (x.1.2,x.2)

@[local fun_prop] theorem probe_poly (s : Bool) : Poly (probe s) := by
  have leader : Poly (fun w : Word => w.headD false) := (Iter.leader false).poly
  unfold probe; dsimp only
  have h : Poly (fun x : Pair => flag s ((split x.1).2.headD false,(split (x.1.1,x.2)).2.headD false)) :=
    (((Easy.fst.poly.compose split_poly).sndCompose.compose leader).pair
      (((show Poly (fun x : Pair => split (x.1.1,x.2)) by fun_prop).sndCompose).compose leader)).compose (flag_poly s)
  have e := ((Easy.fst.poly.compose split_poly).fstCompose.pair
    (show Poly (fun x : Pair => split (x.1.1,x.2)) by fun_prop).fstCompose).compose equal_poly
  exact Poly.choose (by fun_prop) ((e.pair h).compose both_poly) (by fun_prop)

def pivot (x : Pair) := both (probe false x,!(walshEqualLengthWordTest (x.1.2,x.2)))
@[local fun_prop] theorem pivot_poly : Poly pivot := by unfold pivot; fun_prop

def owner (x : Cell) := bif someBit x.1 then clear (cutLists x).2 else true
@[local fun_prop] theorem owner_poly : Poly owner :=
  Poly.choose (Easy.fst.poly.compose someBit_poly) ((easy_cut Easy.identity).sndCompose.poly.compose clear_poly)
    (Easy.const true).poly

variable {b : ℕ}

def cell (c : Option (Fin b)) (v : BitLetter b) : Cell := (cut c,List.ofFn v)

private def pre (v : BitLetter b) (i : Fin b) : Fin i.val → Bool := fun j => v (j.castLE i.isLt.le)

private theorem split_eq (i : Fin b) (v : BitLetter b) :
    (split (cell (some i) v)).1 = List.ofFn (pre v i) ∧
    (split (cell (some i) v)).2.headD false = v i := by
  have h : predecessor (cut (some i)) = tally i.val := by
    simp [predecessor,cut,cutLists]
  simp only [split,cell,h,cutLists,tally_length]
  constructor
  · apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]; rfl
  · simpa only [Iter.pick,tally_length] using Iter.entry v i false

private theorem full_eq (v w : BitLetter b) :
    walshEqualLengthWordTest (List.ofFn v,List.ofFn w) = true ↔ v = w :=
  (walshEqualLengthWordTest_correct _ (by simp)).trans List.ofFn_inj

private theorem marked_eq (s : Bool) (i : Fin b) (v w : BitLetter b) :
    probe s (cell (some i) v,List.ofFn w) = true ↔
      pre v i = pre w i ∧ flag s (v i,w i) = true := by
  have h : someBit (cut (some i)) = true := by simp [someBit,cut,Iter.small]
  have a := split_eq i v
  have z := split_eq i w
  change (bif someBit (cut (some i)) then both
    (walshEqualLengthWordTest ((split (cell (some i) v)).1,(split (cell (some i) w)).1),
      flag s ((split (cell (some i) v)).2.headD false,(split (cell (some i) w)).2.headD false))
      else walshEqualLengthWordTest (List.ofFn v,List.ofFn w)) = true ↔ _
  simp only [h,Bool.cond_true,a.1,z.1,a.2,z.2,both,Bool.and_eq_true,full_eq]

theorem source_iff (c : Option (Fin b)) (v w : BitLetter b) :
    probe true (cell c v,List.ofFn w) = true ↔ rightBitRecord c v = leftBitRecord c w := by
  cases c with
  | none => exact full_eq v w
  | some i =>
    rw [marked_eq]
    change _ ↔ (pre v i,!(v i)) = (pre w i,w i)
    rw [Prod.mk.injEq]
    cases e : v i <;> cases d : w i <;> simp [flag]

theorem target_iff (c : Option (Fin b)) (v w : BitLetter b) :
    probe false (cell c v,List.ofFn w) = true ↔ rightBitRecord c v = rightBitRecord c w := by
  cases c with
  | none => exact full_eq v w
  | some i =>
    rw [marked_eq]
    change _ ↔ (pre v i,!(v i)) = (pre w i,!(w i))
    rw [Prod.mk.injEq]; simp [flag]

theorem pivot_iff (c : Option (Fin b)) (v w : BitLetter b) :
    pivot (cell c v,List.ofFn w) = true ↔ Rank.allowed c v w := by
  change both (probe false (cell c v,List.ofFn w),!(walshEqualLengthWordTest (List.ofFn v,List.ofFn w))) = true ↔ _
  rw [both,Bool.and_eq_true,target_iff,Bool.not_eq_true',← Bool.not_eq_true,full_eq]
  exact and_congr eq_comm ne_comm

theorem owner_iff (c : Option (Fin b)) (v : BitLetter b) :
    owner (cell c v) = true ↔ walshCutTargetReference c (rightBitRecord c v) = v := by
  cases c with
  | none => exact iff_of_true rfl rfl
  | some i =>
    simp only [owner,cell,someBit,cut,finSuccEquiv_symm_some,Fin.val_succ,Iter.small,
      List.length_nil,tally_length,Nat.zero_lt_succ,decide_true,Bool.cond_true,cutLists,clear_iff]
    constructor
    · intro h
      funext j
      by_cases hj : j.val < i.val
      · simp [walshCutTargetReference,rightBitRecord,hj]
      by_cases e : j = i
      · subst j; simp [walshCutTargetReference,rightBitRecord]
      have a : v j = false := by
        apply h
        rw [List.mem_drop_iff_getElem]
        refine ⟨j.val - (i.val+1),by simp only [List.length_ofFn]; omega,?_⟩
        rw [List.getElem_ofFn]
        congr 1; ext; simp; omega
      simp [walshCutTargetReference,rightBitRecord,hj,e,a]
    · intro h y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hy
      rw [List.getElem_ofFn]
      let u : Fin b := ⟨i.val+1+j,by simp only [List.length_ofFn] at hj; omega⟩
      have hu : i.val < u.val := by dsimp [u]; omega
      change v u = _
      rw [← congrFun h u]
      simp [walshCutTargetReference,rightBitRecord,not_lt.mpr hu.le,show u ≠ i by omega]

#print axioms probe_poly
#print axioms source_iff
#print axioms target_iff
#print axioms pivot_iff
#print axioms owner_iff
end AdaptiveTape.SharedExecution.AstraPredict.Tests
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
