/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTap
import AdaptiveNativeStrokeFirst
import AdaptiveNativeStrokeSecond

namespace AdaptiveTape.NativeSite.AstraMint.StrokePullScan
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot.Interchange
open AstraTri AstraPivot StrokeTap StrokeFirst StrokeSecond
noncomputable section
set_option maxHeartbeats 420000
variable {A I : Type} [Codec A] (d : Dose A) (j : Fin d.m) (b : Bool)

def left := if b then preCountSecond d.p d.k d.f d.m d.G j else prePull d.p d.k d.f j
def right := if b then postCountSecond d.p d.k d.f d.m d.S j else postPull d.p d.k d.f d.m d.G d.S j
def skip := if b then strideSecond (f := d.f) (G := d.G) j d.axis else stridePull (f := d.f) j d.axis
def gate := if b then gateGatherSecond j d.axis d.coeff else gatePull j d.axis d.coeff

theorem dim : left d j b * 2 ^ d.f * right d j b = d.N := by
  have e : (2^d.f)^j.val * 2^d.f * (2^d.f)^(d.m-1-j.val) = (2^d.f)^d.m := by
    rw [← pow_succ,← pow_add,show j.val+1+(d.m-1-j.val)=d.m by omega]
  refine Eq.trans ?_ d.h
  cases b <;> simp only [left,right,Bool.false_eq_true,↓reduceIte,preCountSecond,postCountSecond,
    prePull,postPull,radix,Capacity,NativeAstraChart.count]
  · calc _ = (2^d.f)^hammingReserve d.p d.k * ((2^d.f)^j.val * 2^d.f * (2^d.f)^(d.m-1-j.val)) *
        d.G * (2^d.f)^d.m * ((2^d.f)^hammingReserve d.p d.k * d.S) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl
  · calc _ = (2^d.f)^hammingReserve d.p d.k * (2^d.f)^d.m * d.G *
        ((2^d.f)^j.val * 2^d.f * (2^d.f)^(d.m-1-j.val)) * ((2^d.f)^hammingReserve d.p d.k * d.S) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl

theorem positive : 0 < d.G := by
  have h := d.live.trans_eq d.h.symm
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h))

theorem small (hm : 2 ≤ d.m) : (2^d.f)^4 ≤ d.N := by
  have h := d.live.trans_eq d.h.symm
  have h₁ := Nat.pos_of_mul_pos_right h
  have h₂ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h))
  have h₃ := Nat.pos_of_mul_pos_left h₂
  have hn : 0 < (2^d.f)^d.m := by positivity
  refine le_trans ?_ d.h.le
  calc (2^d.f)^4 ≤ (2^d.f)^d.m * (2^d.f)^d.m := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by positivity) (by omega)
    _ ≤ _ := (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ h₃).trans
      (Nat.le_mul_of_pos_left _ (positive d)))).trans (Nat.le_mul_of_pos_left _ h₁)

theorem factor : 0 < skip d j b ∧ ∃ a, 0 < a ∧ a * 2^d.f * skip d j b = left d j b := by
  cases b
  · obtain ⟨u,v,w⟩ := stridePull_head (f := d.f) j d.axis
    exact ⟨u,_,v,w⟩
  · obtain ⟨u,v,w⟩ := strideSecond_head (f := d.f) (positive d) j d.axis
    exact ⟨u,_,v,w⟩

theorem effect : applyShift (dim d j b) d.x (readAt (skip d j b) d.coeff) =
    List.ofFn (d.x ∘ pullback d.h (gate d j b)) := by
  apply exact_list d.h _ _ _ ((bank_length _).trans (dim d j b))
  intro g s z
  cases b
  · obtain ⟨u,y,v,ha,hb⟩ := pullScalarPieces d.h j d.axis d.coeff g s z
    exact applyShift_read (dim d j false) d.x (readAt (skip d j false) d.coeff) _ _ u y v ha hb
  · obtain ⟨u,y,v,ha,hb⟩ := pullSecondGatherPieces d.h j d.axis d.coeff g s z
    exact applyShift_read (dim d j true) d.x (readAt (skip d j true) d.coeff) _ _ u y v ha hb

def fields := control (left d j b) (2^d.f) (right d j b) (skip d j b) d.coeff.val

theorem run (d : I → Dose A) (hm : ∀ i, 2 ≤ (d i).m) (j : ∀ i, Fin (d i).m) (b : I → Bool) :
    Fast (Dose.R ∘ d) (Dose.N ∘ d) (fun i => (fields (d i) (j i) (b i), List.ofFn (d i).x))
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (gate (d i) (j i) (b i)))) := by
  haveI : ∀ i, NeZero (2 ^ (d i).f) := fun i => ⟨by positivity⟩
  exact (scan (fun i => dim (d i) (j i) (b i)) (fun i => (d i).live)
    (fun i => skip (d i) (j i) (b i)) (fun i => (d i).coeff)
    (fun i => (factor (d i) (j i) (b i)).1) (fun i => (factor (d i) (j i) (b i)).2)
    (fun i => small (d i) (hm i)) (fun i => (d i).x) (fun i => (d i).size_le)).eq
    (fun i => effect (d i) (j i) (b i))

#print axioms effect
#print axioms run
end
end AdaptiveTape.NativeSite.AstraMint.StrokePullScan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
