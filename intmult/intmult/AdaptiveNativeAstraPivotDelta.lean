/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotGram

/-! # Integer splitting for all endpoints of each true Hamming key

The equations used to choose the projector are independent of f.  They
need only the differences of the unnormalised label reads. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p k n : ℕ} {hp : 0 < p} {r : Key k hp}

theorem reduced_weight (n : ℕ) (x : Outer p k ℤ) (v : Lbl p k) :
    weight v (reduce n x) = ((weight v x : ℤ) : ZMod n) := by
  simp [weight,reduce,apply_ite]

namespace Pt
variable (ref i : Pt r)

def signed (i : Pt r) : Outer p k ℤ := bif i.side then -mark i.lab else mark i.lab

def equations (ref : Pt r) : Outer p k ℤ →ₗ[ℤ] (Pt r → ℤ) :=
  LinearMap.pi fun j => weight j.lab - weight ref.lab

theorem vanish (j : Pt r) :
    weight j.lab (i.signed - ref.signed) = weight ref.lab (i.signed - ref.signed) := by
  unfold signed
  cases hi : i.side <;> cases hr : ref.side <;> cases hj : j.side <;>
    simp [inner,hi,hr,hj]

theorem eq_zero : ref.equations (i.signed - ref.signed) = 0 := by
  funext j; exact sub_eq_zero.mpr (vanish ref i j)


def projector (n : ℕ) (ref : Pt r) := changeRing n (split ref.equations).P

theorem projector_idem [NeZero n] (x : Outer p k (ZMod n)) :
    ref.projector n (ref.projector n x) = ref.projector n x :=
  idempotent (split ref.equations) x

theorem projector_fixes (n : ℕ) :
    ref.projector n (reduce n (i.signed - ref.signed)) = reduce n (i.signed - ref.signed) := by
  rw [projector,changeRing_reduce,(split ref.equations).fixed _ (eq_zero ref i)]

theorem projector_read [NeZero n] (x : Outer p k (ZMod n)) :
    weight i.lab (ref.projector n x) = weight ref.lab (ref.projector n x) := by
  obtain ⟨u,rfl⟩ := reduce_surj n x
  rw [projector,changeRing_reduce,reduced_weight,reduced_weight]
  let y := (split ref.equations).P u
  have he : weight i.lab y - weight ref.lab y = 0 :=
    congrFun ((split ref.equations).kills u) i
  exact congrArg Int.cast (sub_eq_zero.mp he)

theorem inject_signed (m : Main (ZMod n)) :
    inject i.lab (turn i.side m) = (m.1-m.2) • reduce n i.signed := by
  funext z
  unfold signed
  cases i.side <;> by_cases hz : z.2 = i.lab z.1 <;> simp [turn,inject,reduce,mark,hz]

theorem relative_split [NeZero n] (c : ZMod n) (hc : c * p = 1) :
    Relative (ref.projector n) (relative c ref i) where
  idem := projector_idem ref
  pair := pair_eq c hc ref i
  undo := pair_eq c hc i ref
  gP m := by
    have hs : reduce n (i.signed - ref.signed) = reduce n i.signed - reduce n ref.signed := by
      funext j; simp [reduce]
    rw [pair_fst c hc ref i m,inject_signed,inject_signed,← smul_sub,← hs,map_smul,
      projector_fixes]
  Pg x := by
    let y := ref.projector n x
    have he : readOut c i.lab y = readOut c ref.lab y := by
      simp only [readOut,LinearMap.coe_mk,AddHom.coe_mk,y,projector_read ref i]
    change turn i.side ((turn ref.side 0 + readOut c ref.lab y) -
      readOut c i.lab (y + inject ref.lab (turn ref.side 0))) = 0
    rw [turn_zero,map_zero,zero_add,add_zero,he,sub_self,turn_zero]
end Pt
end
#print axioms Pt.eq_zero
#print axioms Pt.projector_read
#print axioms Pt.relative_split
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
