/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotStable
import OAI.Computability.NearSquareRoot.InterchangeStageFamily

/-! # One-hot Hamming endpoint charts over arbitrary binary address rings

No division by two.  The only unit required is the odd prime p.  The
position labels are those of the very same rectangle partition that is
used in the low-rank label matrix. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 1500000
abbrev Axis (p k : ℕ) := Fin (2*p-1) × Word p (2^k)
abbrev Lbl (p k : ℕ) := Label p (2^k)
abbrev Outer (p k : ℕ) (R : Type) := Axis p k → R
abbrev Main (R : Type) := R × R
variable {p k : ℕ} {R : Type} [CommRing R]

def mark (v : Lbl p k) : Outer p k R := fun z => if z.2 = v z.1 then 1 else 0

def weight (v : Lbl p k) : Outer p k R →ₗ[R] R where
  toFun x := ∑ i, ∑ u, if hammingDist (v i) u = p then x (i,u) else 0
  map_add' x y := by simp [ite_add_ite,← Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_ite]

theorem weight_mark (v w : Lbl p k) :
    weight v (mark w : Outer p k R) =
      ((Finset.univ.filter fun i => hammingDist (v i) (w i) = p).card : R) := by
  change (∑ i, ∑ u, if hammingDist (v i) u = p then mark w (i,u) else (0 : R)) = _
  have inner (i : Fin (2*p-1)) :
      (∑ u, if hammingDist (v i) u = p then mark w (i,u) else (0 : R)) =
        if hammingDist (v i) (w i) = p then 1 else 0 := by
    rw [Finset.sum_eq_single (w i)]
    · simp [mark]
    · intro u _ hu; simp [mark,hu]
    · simp
  simp_rw [inner]
  rw [← Finset.sum_filter]; simp

theorem self_weight (hp : 0 < p) (v : Lbl p k) : weight v (mark v : Outer p k R) = 0 := by
  simp [weight_mark,hp.ne]

def turn (b : Bool) (m : Main R) : Main R := bif b then m.swap else m

theorem turn_add (b : Bool) (m n : Main R) : turn b (m+n) = turn b m + turn b n := by
  cases b <;> rfl

@[simp] theorem turn_twice (b : Bool) (m : Main R) : turn b (turn b m) = m := by cases b <;> rfl

@[simp] theorem turn_zero (b : Bool) : turn b (0 : Main R) = 0 := by cases b <;> rfl

def inject (v : Lbl p k) : Main R →ₗ[R] Outer p k R where
  toFun m := (m.1 - m.2) • mark v
  map_add' x y := by simp [show x.1+y.1-(x.2+y.2)=x.1-x.2+(y.1-y.2) by abel,add_smul]
  map_smul' c x := by simp [mul_sub,smul_smul]

def readOut (c : R) (v : Lbl p k) : Outer p k R →ₗ[R] Main R where
  toFun x := (c * weight v x,-(c * weight v x))
  map_add' x y := by simp [mul_add,Prod.mk_add_mk,add_comm]
  map_smul' d x := by simp [mul_left_comm]

theorem readOut_inject (c : R) (v w : Lbl p k) (m : Main R) :
    readOut c v (inject w m) =
      let a := c * ((m.1-m.2) * weight v (mark w : Outer p k R)); (a,-a) := by
  change (c * weight v ((m.1-m.2) • mark w),-(c * weight v ((m.1-m.2) • mark w))) = _
  rw [map_smul]; rfl

@[simp] theorem readOut_self (hp : 0 < p) (c : R) (v : Lbl p k) (m : Main R) :
    readOut c v (inject v m) = 0 := by simp [readOut_inject,self_weight hp]

def into (c : R) (b : Bool) (v : Lbl p k) (x : Outer p k R × Main R) :=
  (x.1 + inject v (turn b x.2),turn b x.2 + readOut c v x.1)

def out (c : R) (b : Bool) (v : Lbl p k) (x : Outer p k R × Main R) :=
  let m := x.2 - readOut c v x.1
  (x.1 - inject v m,turn b m)

/-- The same label chart at both orientations, changing only the pair. -/
def chart (hp : 0 < p) (c : R) (b : Bool) (v : Lbl p k) :
    (Outer p k R × Main R) ≃+ (Outer p k R × Main R) where
  toFun := into c b v
  invFun := out c b v
  map_add' x y := by simp only [into,Prod.fst_add,Prod.snd_add,map_add,turn_add]; ext <;> simp <;> abel
  left_inv x := by simp [into,out,readOut_self hp]
  right_inv x := by simp [into,out,readOut_self hp]

theorem chart_pair (hp : 0 < p) (c : R) (v : Lbl p k) (x : Outer p k R × Main R) :
    (chart hp c false v).symm (chart hp c true v x) = (x.1,x.2.swap) := by
  rw [show chart hp c true v x = chart hp c false v (x.1,x.2.swap) from rfl]
  exact AddEquiv.symm_apply_apply _ _

abbrev Key (k : ℕ) (hp : 0 < p) := HammingRectangleKey p k hp
abbrev Pt {hp : 0 < p} (r : Key k hp) := RectanglePoint (hammingRectangle r)
namespace Pt
variable {hp : 0 < p} {r : Key k hp}

abbrev side (i : Pt r) := i.val.1
abbrev lab (i : Pt r) := i.val.2

theorem inner (i j : Pt r) :
    weight i.lab (mark j.lab : Outer p k R) = if i.side = j.side then 0 else p := by
  rw [weight_mark]
  rcases i with ⟨⟨si,u⟩,hi⟩; rcases j with ⟨⟨sj,v⟩,hj⟩
  cases si <;> cases sj
  · rw [count_hammingRectangle_same (side := false) (r := r) hi hj]; simp [side]
  · rw [count_hammingRectangle_cross (r := r) hi hj]; simp [side]
  · simp only [lab,hammingDist_comm (u _) (v _)]
    rw [count_hammingRectangle_cross (r := r) hj hi]; simp [side]
  · rw [count_hammingRectangle_same (side := true) (r := r) hi hj]; simp [side]

def relative (c : R) (ref i : Pt r) :=
  (chart hp c i.side i.lab).trans (chart hp c ref.side ref.lab).symm

theorem pair_eq (c : R) (hc : c * p = 1) (ref i : Pt r) (m : Main R) :
    (relative c ref i (0,m)).2 = m := by
  change turn ref.side ((turn i.side m + readOut c i.lab 0) -
    readOut c ref.lab (0 + inject i.lab (turn i.side m))) = m
  rw [map_zero,add_zero,zero_add,readOut_inject,inner]
  have hh (x : R) : c * (x * p) = x := by rw [mul_comm x,← mul_assoc,hc,one_mul]
  cases hr : ref.side <;> cases hi : i.side <;>
    simp [turn,hh] <;> ext <;> simp <;> ring

theorem pair_fst (c : R) (hc : c * p = 1) (ref i : Pt r) (m : Main R) :
    (relative c ref i (0,m)).1 = inject i.lab (turn i.side m) - inject ref.lab (turn ref.side m) := by
  have he := pair_eq c hc ref i m
  let y := chart hp c i.side i.lab (0,m)
  change turn ref.side (y.2 - readOut c ref.lab y.1) = m at he
  have hm : y.2 - readOut c ref.lab y.1 = turn ref.side m := by rw [← he,turn_twice]
  change y.1 - inject ref.lab (y.2 - readOut c ref.lab y.1) = _
  rw [hm]; exact congrArg (· - _) (zero_add _)
end Pt
end
#print axioms chart_pair
#print axioms Pt.inner
#print axioms Pt.pair_fst
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
