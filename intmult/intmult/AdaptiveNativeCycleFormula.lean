/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleSum
import AdaptiveNativeCycleDim
import AdaptiveNativeCycleCoord
import AdaptiveNativeBasisConj
import AdaptiveNativeBasisOrder
import AdaptiveNativeSiteProd
import AdaptiveNativeGateQuery

namespace AdaptiveTape.NativeCycle
open NativeLarge NativePairLoop.Path NativeSite
open scoped TensorProduct
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000

variable {p : ℕ} [Fact p.Prime]

abbrev Vec (p n : ℕ) := Fin n → ZMod p

/-- The list at a fixed joint frequency, indexed by the exact physical
number of axes, with the full scalar cycle invariant. -/
structure Pencil (p n s : ℕ) [Fact p.Prime] (a : ZMod p) where
  ops : List (Module.End (ZMod p) (Vec p n))
  len : ops.length = s
  scalar : Cycles ops a

namespace Pencil
variable {n m s t b : ℕ} {a c : ZMod p}

def leaf (a : ZMod p) : Pencil p 1 1 a where
  ops := [a • 1]
  len := rfl
  scalar := Cycles.singleton a

def prod (l : Pencil p m s a) (r : Pencil p n t c) : Pencil p (m*n) (s+t) (a*c) := by
  let B := ((Pi.basisFun (ZMod p) (Fin m)).tensorProduct
    (Pi.basisFun (ZMod p) (Fin n))).reindex finProdFinEquiv
  exact ⟨_, by rw [List.length_map,length_siteList,l.len,r.len],
    Cycles.basisConj B (cycles_siteList l.scalar r.scalar)⟩

def sum (hb : 0 < b) (hs : s ≤ b) (ht : t ≤ b)
    (l : Pencil p m s a) (r : Pencil p n t c) :
    Pencil p (b*b*phaseRadixAt p b*m*n) b (a+c) := by
  letI : NeZero b := ⟨hb.ne'⟩
  let B := (clockTensorBasis (b := b) (cyclotomicBasis (strippedRadix p b) p)
    (Pi.basisFun (ZMod p) (Fin m)) (Pi.basisFun (ZMod p) (Fin n))).reindex
      (clockIndexEquiv b (phaseRadixAt p b) m n)
  let L := leftTensorEnd (R := ZMod p) (M := Vec p m) (N := Vec p n)
  let V := rightTensorEnd (R := ZMod p) (M := Vec p m) (N := Vec p n)
  have hc := cycles_sumList hb (Cycles.map L l.scalar) (Cycles.map V r.scalar)
    (by rw [List.length_map,l.len]; exact hs) (by rw [List.length_map,r.len]; exact ht)
    (by
      intro x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact left_right_commute u v)
  exact ⟨_, by simp only [List.length_map,sumList,clockList,List.length_replicate],
    Cycles.basisConj B hc⟩

end Pencil

def realize (x : ℕ → ZMod p) (f : Formula) (hf : f.valid) :
    Pencil p (largeRadixProd (phaseRadixAt p) f) f.stageLen (f.eval x) := by
  induction f with
  | leaf cs => exact Pencil.leaf ((Formula.leaf cs).eval x)
  | prod u v hu hv => exact (hu hf.1).prod (hv hf.2)
  | sum id b u v hu hv =>
    obtain ⟨h₁,h₂,he⟩ := hf
    exact Pencil.sum (sum_radix_pos_le_grade (id := id) h₁ h₂ he).1
      ((le_max_left _ _).trans he.ge) ((le_max_right _ _).trans he.ge) (hu h₁) (hv h₂)

#print axioms Pencil.prod
#print axioms Pencil.sum
#print axioms realize
end
end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
